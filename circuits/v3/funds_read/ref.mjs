// Reference for circuits/v3/funds_read/funds_read.circom (kind 31; Z1 freeze §3.9, §6.6).
// The relation itself is ../ref/funds-bind.mjs `fundsRead`; this file builds witnesses for it.

import { DOM, R, commitmentOf, feeBundle } from "../../../scripts/v3/spikes/crypto.mjs";
import { ZERO_LEAF } from "../joinsplit/ref.mjs";
import { fundsBind, sealListingBind } from "../ref/funds-bind.mjs";

export const KIND = 31;
export const LEVELS = 20;
export const PUBLIC_ORDER = ["root", "fee_commit", "bindLo", "bindHi"];
export const FEE_FIELDS = ["fee_bps", "fee_min", "fee_max", "fee_pk", "tX", "tY", "fee_salt", "cfg_version"];

/** A pool tree of `leaves` from index 0, empty slots ZERO_LEAF as in the pool (joinsplit/ref.mjs). */
export function treeOf(C, leaves) {
  const layers = [leaves];
  const zeros = [ZERO_LEAF];
  for (let k = 0; k < LEVELS; k++) {
    const layer = [...layers[k]];
    if (layer.length % 2) layer.push(zeros[k]);
    const next = [];
    for (let i = 0; i < layer.length; i += 2) next.push(C.H([layer[i], layer[i + 1]]));
    layers.push(next);
    zeros.push(C.H([zeros[k], zeros[k]]));
  }
  const pathOf = (idx) => layers.slice(0, LEVELS).map((layer, k) => layer[(idx >> k) ^ 1] ?? zeros[k]);
  return { root: layers[LEVELS][0], pathOf };
}

/** The opening the policy's fee commit binds: a flat config (bps 1, min F, max F) unless overridden. */
export function feeOpening(C, { F = 100_000n, bps = 1n, feeMin = F, feeMax = F, cfg = 2n } = {}) {
  const fee = feeBundle(C, { base: 0n, bps, feeMin, feeMax, cfg });
  return Object.fromEntries(
    FEE_FIELDS.map((k) => [k, fee.inputs[k]]).concat([["fee_commit", fee.fee_commit]]),
  );
}

export const fundsCommit = (C, o) =>
  C.H([DOM.FEE, o.fee_bps, o.fee_min, o.fee_max, o.fee_pk, o.tX, o.tY, o.fee_salt, o.cfg_version]);

const DEFAULTS = {
  amount: 1_000_000n,
  sk: 77n,
  blinding: 78n,
  index: 5,
  filler: [11n, 12n, 13n, 14n, 15n, 16n, 17n],
  room: `0x${"ab".repeat(32)}`,
  viewer: `0x${"0c".repeat(32)}`,
  nonce: 9n,
};

export function fundsReadCase(C, over = {}) {
  const v = { ...DEFAULTS, ...over };
  const opening = v.opening ?? feeOpening(C, v.fee);
  const note = commitmentOf(C, v.amount, v.sk, v.blinding);
  const leaves = [...v.filler];
  leaves.splice(v.index, 0, note);
  const tree = treeOf(C, leaves);
  const bind = v.bind ?? fundsBind(sealListingBind(v.room, v.viewer), v.nonce);
  const input = {
    root: tree.root,
    fee_commit: opening.fee_commit,
    bindLo: bind.bindLo,
    bindHi: bind.bindHi,
    amount: v.amount,
    sk: v.sk,
    blinding: v.blinding,
    pathIndices: BigInt(v.index),
    pathElements: tree.pathOf(v.index),
    ...Object.fromEntries(FEE_FIELDS.map((k) => [k, opening[k]])),
  };
  return { input, note, opening, publics: PUBLIC_ORDER.map((k) => input[k]) };
}

const F = 100_000n;
export const CASES = {
  funds_exact_floor: { amount: 10n * F, fee: { F } },
  funds_rate0_one: { amount: 1n, fee: { bps: 0n, feeMin: 0n, feeMax: 0n } },
  funds_u64_max: { amount: (1n << 64n) - 1n, index: 7, nonce: 10n, fee: { F, cfg: 3n } },
};

export function fundsReadCases(C) {
  const cases = {};
  for (const [name, over] of Object.entries(CASES)) {
    const c = fundsReadCase(C, over);
    cases[name] = { input: c.input, publics: c.publics };
  }
  return cases;
}

/** Every circuit rule a witness breaks; empty when it satisfies them all. The floor is read mod r, as the circuit does. */
export function fundsReadRefusals(C, input) {
  const broken = [];
  if (input.amount < 0n || input.amount >= 1n << 64n) broken.push("amount is not a u64");
  if (input.fee_min < 0n || input.fee_min >= 1n << 64n) broken.push("fee_min is not a u64");
  const index = input.pathIndices % (1n << BigInt(LEVELS));
  if (input.pathIndices !== index) broken.push("path index over 20 bits");
  if (input.amount === 0n) broken.push("a zero note proves nothing");
  if ((10n * input.fee_min) % R > input.amount) broken.push("the note is under the floor");
  if (fundsCommit(C, input) !== input.fee_commit) broken.push("the opening is not the fee commit");
  let node = commitmentOf(C, input.amount, input.sk, input.blinding);
  input.pathElements.forEach((sib, i) => {
    node = (index >> BigInt(i)) & 1n ? C.H([sib, node]) : C.H([node, sib]);
  });
  if (node !== input.root) broken.push("the note is not under the root");
  return broken;
}
