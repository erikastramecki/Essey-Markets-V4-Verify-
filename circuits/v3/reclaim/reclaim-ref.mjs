// Reference for circuits/v3/reclaim/reclaim.circom (Z1 freeze §3.6). Poseidon and Baby Jubjub are circomlibjs
// through crypto.mjs. reclaimModel mirrors every constraint but EcdhBlind's point checks (FeeLane's own tests).

import { keccak_256 } from "@noble/hashes/sha3.js";
import { DOM, R, feeBundle, pkOf } from "../../../scripts/v3/spikes/crypto.mjs";
import { ZERO_LEAF } from "../joinsplit/ref.mjs";
import { reclaimFee } from "../ref/offer-payload.mjs";

export const VERSION = 4n;
export const LEVELS = 20;
export const U64_MAX = (1n << 64n) - 1n;
export const NOW_S = 1_796_079_105n;

export const ARRAYS = ["lockPath"];
export const SCALARS = [
  "field",
  "amount",
  "ownerSk",
  "ns",
  "b",
  "unlock_s",
  "lockIndex",
  "root",
  "now_s",
  "outAmt",
  "outPk",
  "outB",
  "padPk0",
  "padBlind0",
  "padPk1",
  "padBlind1",
  "dummySeed",
  "relayerField",
  "relayer_fee",
  "encHash",
  "base",
  "fee_bps",
  "fee_min",
  "fee_max",
  "fee_pk",
  "tX",
  "tY",
  "fee_salt",
  "cfg_version",
  "eph",
  "q",
  "r",
  "fee_commit",
];
export const PUBLICS = ["rootOut", "N", "nDummy", "hCtx", "hOut"];

const fill = (byte) => new Uint8Array(128).fill(byte);
/** The four ciphertexts every room_apply entry inserts in the fixtures, in leaf order. */
export const ENCS = [fill(0x11), fill(0x22), fill(0x33), fill(0x44)];

function uleb(n) {
  const out = [];
  for (; n >= 0x80; n >>>= 7) out.push((n & 0x7f) | 0x80);
  return [...out, n];
}

// rows::enc_hash in Move: the keccak256 digest of bcs(vector<vector<u8>>), read big-endian, mod r.
export function encDigest(encs) {
  const bcs = [...uleb(encs.length), ...encs.flatMap((e) => [...uleb(e.length), ...e])];
  return BigInt(`0x${Buffer.from(keccak_256(Uint8Array.from(bcs))).toString("hex")}`);
}

export function encHash(encs) {
  return encDigest(encs) % R;
}

export function loanLockField(C, loanKey, round) {
  return C.H([DOM.ROUND, loanKey, round]);
}

export function lock5(C, { field, ownerPk, ns, amount, b, unlockS }) {
  const lockPk = C.H([DOM.LOCK, field, ownerPk, C.H([ns]), unlockS]);
  const lock = C.H([amount, lockPk, b]);
  return { lockPk, lock, N: C.H([DOM.LNULL, ns, lock]) };
}

/** The pool tree after inserting `leaves` from index 0, padded with merkle_tree.move's zero leaf. */
export function poolTree(C, leaves, levels = LEVELS) {
  const layers = [];
  let layer = leaves.length ? [...leaves] : [ZERO_LEAF];
  let zero = ZERO_LEAF;
  for (let k = 0; k < levels; k++) {
    if (layer.length % 2) layer.push(zero);
    layers.push(layer);
    const up = [];
    for (let i = 0; i < layer.length; i += 2) up.push(C.H([layer[i], layer[i + 1]]));
    layer = up;
    zero = C.H([zero, zero]);
  }
  return { root: layer[0], pathOf: (index) => layers.map((l, k) => l[(index >> k) ^ 1]) };
}

export function merkleRoot(C, leaf, index, path) {
  return path.reduce(
    (node, sib, i) => ((index >> BigInt(i)) & 1n ? C.H([sib, node]) : C.H([node, sib])),
    leaf,
  );
}

/** `leaf` at `index` among `others`, the rest zero leaves: the tree, path and root a prover hands in. */
export function treeWith(C, leaf, index = 0, others = []) {
  const leaves = Array.from({ length: Math.max(others.length, index + 1) }, (_, i) =>
    i === index ? leaf : (others[i] ?? ZERO_LEAF),
  );
  const tree = poolTree(C, leaves);
  return { leaves, root: tree.root, lockIndex: BigInt(index), lockPath: tree.pathOf(index) };
}

/** FeeFlat's fee lines (fee_flat.circom) on feeBundle's test config: fee = on && bps != 0 ? fee_min : 0. */
export function flatBundle(C, { on = 1n, base, bps = 0n, feeMin = 0n, feeMax = 0n, eph = 4n, cfg = 1n }) {
  const fee = on === 1n && bps !== 0n ? feeMin : 0n;
  const zero = feeBundle(C, { base: 0n, bps, feeMin, feeMax, eph, cfg });
  return {
    ...zero,
    fee,
    fee_note: C.H([fee, zero.feePk, C.H([DOM.FBLIND, zero.Sx])]),
    fee_ct: C.add(fee, C.H([DOM.FBLIND, zero.Sx, 1n])),
    inputs: { ...zero.inputs, base, q: 0n, r: 0n },
  };
}

/** fee_note, ephX, ephY and fee_ct from the witness's own config and eph. */
export function laneOf(C, x, fee) {
  const S = C.mul([C.baby.F.e(x.tX), C.baby.F.e(x.tY)], x.eph);
  const E = C.mul(C.Base8, x.eph);
  return {
    fee_note: C.H([fee, x.fee_pk, C.H([DOM.FBLIND, S[0]])]),
    fee_ct: C.add(fee, C.H([DOM.FBLIND, S[0], 1n])),
    ephX: E[0],
    ephY: E[1],
  };
}

export const isU64 = (v) => typeof v === "bigint" && v >= 0n && v <= U64_MAX;

export function feeCommitOf(C, x) {
  return C.H([DOM.FEE, x.fee_bps, x.fee_min, x.fee_max, x.fee_pk, x.tX, x.tY, x.fee_salt, x.cfg_version]);
}

export function padLeaf(C, pk, blinding) {
  return C.H([0n, pk, blinding]);
}

export function dummyNull(C, seed) {
  return C.H([DOM.DUMMY, seed]);
}

export function reclaimInput(C, o = {}) {
  const field = o.field ?? 0x5a1e0001n;
  const ownerSk = o.ownerSk ?? 70n;
  const ns = o.ns ?? 71n;
  const amount = o.amount ?? 1_000_000n;
  const b = o.b ?? 72n;
  const nowS = o.nowS ?? NOW_S;
  const unlockS = o.unlockS ?? nowS;
  const relayerFee = o.relayerFee ?? 0n;
  const lock = lock5(C, { field, ownerPk: pkOf(C, ownerSk), ns, amount, b, unlockS });
  const tree = treeWith(C, lock.lock, o.index, o.others);
  const on = nowS < unlockS ? 1n : 0n;
  const fee = flatBundle(C, { on, base: amount, bps: o.bps, feeMin: o.feeMin, feeMax: o.feeMax, eph: o.eph });
  return {
    field,
    amount,
    ownerSk,
    ns,
    b,
    unlock_s: unlockS,
    lockIndex: tree.lockIndex,
    lockPath: tree.lockPath,
    root: tree.root,
    now_s: nowS,
    outAmt: amount - fee.fee - relayerFee,
    outPk: o.outPk ?? 74n,
    outB: o.outB ?? 75n,
    padPk0: o.padPk0 ?? 81n,
    padBlind0: o.padBlind0 ?? 82n,
    padPk1: o.padPk1 ?? 83n,
    padBlind1: o.padBlind1 ?? 84n,
    dummySeed: o.dummySeed ?? 85n,
    relayerField: o.relayerField ?? 76n,
    relayer_fee: relayerFee,
    encHash: o.encHash ?? 77n,
    ...fee.inputs,
  };
}

const refuse = (error) => ({ ok: false, error });

export function reclaimModel(C, x) {
  for (const k of ["amount", "unlock_s", "now_s", "relayer_fee", "outAmt", "base", "fee_min", "fee_max"])
    if (!isU64(x[k])) return refuse(`${k} is not a u64`);
  if (x.lockIndex < 0n || x.lockIndex >= 1n << BigInt(LEVELS)) return refuse("lockIndex is over the depth");
  const ownerPk = pkOf(C, x.ownerSk);
  const lock = lock5(C, { field: x.field, ownerPk, ns: x.ns, amount: x.amount, b: x.b, unlockS: x.unlock_s });
  if (merkleRoot(C, lock.lock, x.lockIndex, x.lockPath) !== x.root)
    return refuse("the lock is not under root");
  if (x.base !== x.amount) return refuse("base is not the lock amount");
  if (x.q !== 0n || x.r !== 0n) return refuse("q and r are not 0");
  const opening = { feeBps: x.fee_bps, feeMin: x.fee_min, feeMax: x.fee_max };
  const fee = reclaimFee({ nowS: x.now_s, unlockS: x.unlock_s, amount: x.base, opening });
  if (!fee.ok) return refuse(fee.error);
  if (feeCommitOf(C, x) !== x.fee_commit) return refuse("fee_commit does not open");
  if (x.amount !== x.outAmt + fee.fee + x.relayer_fee) return refuse("the refund does not balance");
  const lane = laneOf(C, x, fee.fee);
  const refund = C.H([x.outAmt, x.outPk, x.outB]);
  const leaves = [
    refund,
    lane.fee_note,
    padLeaf(C, x.padPk0, x.padBlind0),
    padLeaf(C, x.padPk1, x.padBlind1),
  ];
  const nDummy = dummyNull(C, x.dummySeed);
  const row = {
    rootOut: x.root,
    N: lock.N,
    nDummy,
    hCtx: C.H([VERSION, x.fee_commit, x.relayerField, x.relayer_fee, x.now_s, x.encHash]),
    hOut: C.H([...leaves, lane.ephX, lane.ephY, lane.fee_ct]),
  };
  return { ok: true, fee: fee.fee, row, leaves, nulls: [lock.N, nDummy], lane };
}

export function reclaimRow(C, input) {
  const m = reclaimModel(C, input);
  if (!m.ok) throw new Error(`no witness: ${m.error}`);
  return m.row;
}
