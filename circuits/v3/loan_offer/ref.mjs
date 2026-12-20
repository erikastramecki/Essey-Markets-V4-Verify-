// Reference for circuits/v3/loan_offer/loan_offer.circom (A §6.3, E-2, E-22, burst-night ruling 2).

import { DOM, feeBundle, joinSplit, lock4, pkOf, point } from "../../../scripts/v3/spikes/crypto.mjs";

export const LEVELS = 20;
export const VERIFIER_KIND = 12;
export const OUTPUTS = ["lock", "change", "fee_note", "hCtx"];
export const PUBLIC_ORDER = [...OUTPUTS, "root", "n0", "n1"];
export const PAIRS = ["inAmount", "inPrivateKey", "inBlinding", "inPathIndices"];
export const SCALARS = [
  "root",
  "n0",
  "n1",
  "principal",
  "max_rate_bps",
  "term_ms",
  "borrowerPk",
  "collNote0",
  "salt_req",
  "loanKey",
  "round",
  "rate_bps",
  "salt",
  "lenderPk",
  "encX",
  "encY",
  "ns",
  "b",
  "cAmt",
  "cPk",
  "cBlind",
  "relayer_fee",
  "extHash",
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

// The request, the offer, the change and the context: every scalar between the nullifiers and the fee lane.
const OPENING = SCALARS.slice(SCALARS.indexOf("principal"), SCALARS.indexOf("base"));

const DEFAULTS = {
  in0: 700n,
  sk0: 15n,
  blind0: 16n,
  in1: 300n,
  sk1: 17n,
  blind1: 18n,
  principal: 600n,
  max_rate_bps: 1000n,
  term_ms: 86_400_000n,
  borrowerSk: 40n,
  collNote0: 41n,
  salt_req: 42n,
  loanKey: 43n,
  round: 0n,
  rate_bps: 500n,
  salt: 47n,
  lenderSk: 44n,
  encSk: 6n,
  ns: 45n,
  b: 46n,
  cAmt: 400n,
  cPk: 48n,
  cBlind: 49n,
  relayer_fee: 0n,
  extHash: 50n,
  base: 0n,
  bps: 0n,
  feeMin: 0n,
  feeMax: 0n,
  eph: 4n,
};

export function reqCommit(C, v) {
  return C.H([v.principal, v.max_rate_bps, v.term_ms, v.borrowerPk, v.collNote0, v.salt_req]);
}

export function loanLockField(C, loanKey, round) {
  return C.H([DOM.ROUND, loanKey, round]);
}

export function offerCommit(C, v) {
  return C.H([DOM.OFFER, v.rate_bps, v.salt, v.lenderPk, C.H([v.encX, v.encY])]);
}

// The rows a kind-12 Move entry folds. `paidFee` is the relayer fee it pays out.
export function loanOfferCtx(C, m, paidFee) {
  return C.H([
    DOM.A1,
    m.req_commit,
    m.lock_field,
    m.offer_commit,
    m.fee_commit,
    m.eph_x,
    m.eph_y,
    m.fee_ct,
    m.ext_hash,
    paidFee,
  ]);
}

function opened(C, over) {
  const v = { ...DEFAULTS, ...over };
  const enc = point(C, v.encSk);
  return {
    borrowerPk: pkOf(C, v.borrowerSk),
    lenderPk: pkOf(C, v.lenderSk),
    encX: enc[0],
    encY: enc[1],
    ...v,
  };
}

export function loanOfferCase(C, over = {}) {
  const v = opened(C, over);
  const js = joinSplit(C, LEVELS, v.in0, v.sk0, v.blind0, v.in1, v.sk1, v.blind1);
  const fee = feeBundle(C, {
    base: v.base,
    bps: v.bps,
    feeMin: v.feeMin,
    feeMax: v.feeMax,
    eph: v.eph,
  });
  const input = { ...js, ...fee.inputs };
  for (const k of OPENING) input[k] = v[k];
  const lockField = loanLockField(C, v.loanKey, v.round);
  const locked = lock4(C, lockField, v.lenderPk, v.ns, v.principal, v.b);
  const move = {
    req_commit: reqCommit(C, v),
    lock_field: lockField,
    offer_commit: offerCommit(C, v),
    fee_commit: fee.fee_commit,
    eph_x: fee.ephX,
    eph_y: fee.ephY,
    fee_ct: fee.fee_ct,
    ext_hash: v.extHash,
    relayer_fee: v.relayer_fee,
  };
  const row = {
    lock: locked.lock,
    change: C.H([v.cAmt, v.cPk, v.cBlind]),
    fee_note: fee.fee_note,
    hCtx: loanOfferCtx(C, move, v.relayer_fee),
  };
  return {
    input,
    row,
    move,
    fee,
    v,
    publics: [row.lock, row.change, row.fee_note, row.hCtx, js.root, js.n0, js.n1],
  };
}

export const FIXTURE_CASES = {
  offer_below_max: {},
  a1_rate_eq_max_ok: { rate_bps: 1000n },
  rate_zero_max_zero: { rate_bps: 0n, max_rate_bps: 0n },
  rate_max_14_bits: { rate_bps: 16_383n, max_rate_bps: 16_383n },
  refi_round_1: { round: 1n },
  zero_change: { principal: 1000n, cAmt: 0n },
  single_note: { in0: 1000n, in1: 0n },
  relayer_fee_7: { cAmt: 393n, relayer_fee: 7n },
  fee_cfg_at_cap_bps: { bps: 1000n, feeMin: 5n, feeMax: 50n },
  u64_max_principal: { in0: (1n << 64n) - 1n, in1: 0n, principal: (1n << 64n) - 1n, cAmt: 0n },
};

export function loanOfferFixtures(C) {
  const cases = {};
  for (const [name, over] of Object.entries(FIXTURE_CASES)) {
    const c = loanOfferCase(C, over);
    cases[name] = { input: c.input, publics: c.publics, move: c.move };
  }
  return cases;
}
