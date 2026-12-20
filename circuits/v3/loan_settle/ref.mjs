// Reference for circuits/v3/loan_settle/loan_settle.circom (Z1-INTERFACE-FREEZE.md §3.1).

import { DOM, R, collLock, interest, pkOf, point, valueAt } from "../../../scripts/v3/spikes/crypto.mjs";
import { LEVELS, NO_ADDRESS, ZERO_LEAF, extHash } from "../joinsplit/ref.mjs";
import { MAX_FEE_BPS, feeFlat } from "../ref/fee-flat.mjs";
import { DOM as Z1 } from "../ref/z1-domains.mjs";

export const KIND = 13n;
export const OUTPUTS = ["rootOut", "nLock", "nDummy", "hCtx", "hOut", "hDel"];
export const U64_MAX = (1n << 64n) - 1n;
const TERM_MAX_MS = 7_776_000_000n;
const DEC_MAX = 18n;

const DEFAULTS = {
  loanKey: 102n,
  principal: 1_000_000n,
  maxRate: 1000n,
  termMs: 86_400_000n,
  borrowerSk: 103n,
  collAmt: 5_000_000n,
  collBlind: 101n,
  saltReq: 110n,
  pkB: 106n,
  blindB: 107n,
  e: 5n,
  now: 1_700_000_000n,
  relayer: NO_ADDRESS,
  relayerFee: 0n,
  bps: 0n,
  feeMin: 0n,
  feeMax: 0n,
  eph: 4n,
  cfg: 1n,
  treasurySk: 9n,
  feeSk: 3n,
  feeSalt: 11n,
  offer: {},
  before: 2,
  pClaim: 1n,
  expo: 0n,
  cDec: 0n,
  lDec: 0n,
  ltv: 8000n,
  padPk0: 120n,
  padBlind0: 121n,
  padPk1: 122n,
  padBlind1: 123n,
  dummySeed: 124n,
};

const mod = (x) => ((x % R) + R) % R;

export function settleExt(v) {
  return {
    relayerFee: v.relayerFee,
    recipient: NO_ADDRESS,
    relayer: v.relayer,
    nonceOrRound: 0n,
    kind: KIND,
  };
}

export function lockField(C, loanKey, round = 0n) {
  return C.H([DOM.ROUND, loanKey, round]);
}

/** `lib/lock.circom` Lock5; `ref/lock5.mjs` is the frozen async model it is tested against. */
export function lock5(C, { field, ownerPk, ns, amount, b, unlockS }) {
  const lockPk = C.H([DOM.LOCK, field, ownerPk, C.H([ns]), unlockS]);
  const lock = C.H([amount, lockPk, b]);
  return { lockPk, lock, N: C.H([DOM.LNULL, ns, lock]) };
}

/** `lib/terms2.circom` Terms2; `ref/terms2.mjs` is the frozen async model. */
export function terms2(C, t) {
  const hRest = C.H([Z1.TREST, t.principal, t.rateBps, C.H([t.encX, t.encY]), t.saltT]);
  return { hRest, terms: C.H([Z1.TERMS, t.owed, t.maturityS, t.borrowerPk, t.lenderPk, hRest]) };
}

export const padLeaf = (C, pk, blinding) => C.H([0n, pk, blinding]);
export const dummyNull = (C, seed) => C.H([DOM.DUMMY, seed]);

/** The pool tree as `pool.move` builds it: depth 20, empty leaf ZERO_LEAF (`joinsplit/ref.mjs`). */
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

/** The root a depth-20 path opens to, the walk of `lib/merkle.circom`. */
export function rootOf(C, leaf, index, path) {
  let node = leaf;
  for (let k = 0; k < LEVELS; k++)
    node = (index >> BigInt(k)) & 1n ? C.H([path[k], node]) : C.H([node, path[k]]);
  return node;
}

/** `ref/lock5.mjs` offerBlind (ruling R5): the enc point is inside the lock leaf. */
export const offerBlind = (C, ns, encX, encY) => C.H([Z1.LOCKB, ns, C.H([encX, encY])]);

/** One offer as the lender's SDK builds it (freeze §6.4). */
export function offerOf(C, field, amount, o = {}) {
  const s = { lenderSk: 300n, encScalar: 400n, ns: 500n, unlockS: 1_700_090_000n, ...o };
  const lenderPk = pkOf(C, s.lenderSk);
  const enc = s.enc ?? point(C, s.encScalar);
  const b = s.b ?? offerBlind(C, s.ns, enc[0], enc[1]);
  const l = lock5(C, {
    field,
    ownerPk: lenderPk,
    ns: s.ns,
    amount: s.amount ?? amount,
    b,
    unlockS: s.unlockS,
  });
  return { ...s, lenderPk, enc, b, ...l };
}

/** The tree the offer lands in: `before` other leaves, the lock, then the rest of its js4 transfer. */
export function offerTree(C, lock, before, salt) {
  const other = (i) => C.H([salt, BigInt(i)]);
  const leaves = [
    ...Array.from({ length: before }, (_, i) => other(i)),
    lock,
    other(100),
    other(101),
    other(102),
  ];
  const tree = treeOf(C, leaves);
  return { leaves, index: BigInt(before), root: tree.root, path: tree.pathOf(before) };
}

export function feeInputs(C, v, base) {
  const T = point(C, v.treasurySk);
  const feePk = C.H([v.feeSk]);
  return {
    base,
    fee_bps: v.bps,
    fee_min: v.feeMin,
    fee_max: v.feeMax,
    fee_pk: feePk,
    tX: T[0],
    tY: T[1],
    fee_salt: v.feeSalt,
    cfg_version: v.cfg,
    eph: v.eph,
    q: v.q ?? 0n,
    r: v.r ?? 0n,
    fee_commit: C.H([DOM.FEE, v.bps, v.feeMin, v.feeMax, feePk, T[0], T[1], v.feeSalt, v.cfg]),
  };
}

export function sharedX(C, x, y, scalar) {
  return C.mul([C.baby.F.e(x), C.baby.F.e(y)], scalar)[0];
}

/** FeeFlat with on = 1. An input FeeFlat refuses still gets a fee here, so a refused case has parts. */
export function flatFee(input, on = 1n) {
  const fallback = input.fee_bps === 0n ? 0n : input.fee_min;
  try {
    const f = feeFlat({
      on,
      base: input.base,
      feeBps: input.fee_bps,
      feeMin: input.fee_min,
      feeMax: input.fee_max,
    });
    return f.ok ? f : { ...f, fee: fallback };
  } catch (err) {
    return { ok: false, error: err instanceof Error ? err.message : "fee", fee: fallback };
  }
}

export function feeOut(C, input, fee) {
  const feeS = sharedX(C, input.tX, input.tY, input.eph);
  return {
    fee,
    feeE: point(C, input.eph),
    feeNote: C.H([fee, input.fee_pk, C.H([DOM.FBLIND, feeS])]),
    feeCt: C.add(fee, C.H([DOM.FBLIND, feeS, 1n])),
  };
}

export const priceDigestOf = (C, input) =>
  C.H([DOM.PRICE, input.pClaim, input.expo, input.c_dec, input.l_dec, input.ltv_bps]);

export function delivery(C, input) {
  const S = sharedX(C, input.encX, input.encY, input.e);
  return {
    E: point(C, input.e),
    ct1: C.add(input.collAmt, C.H([S, 1n])),
    ct2: C.add(input.collBlind, C.H([S, 2n])),
  };
}

/** What the lender does with its enc secret and the delivered (Ex, Ey, ct1, ct2). */
export function openDelivery(C, encScalar, Ex, Ey, ct1, ct2) {
  const S = sharedX(C, Ex, Ey, encScalar);
  return { collAmt: mod(ct1 - C.H([S, 1n])), collBlind: mod(ct2 - C.H([S, 2n])) };
}

export function requestCommit(C, input) {
  const collNote = collLock(C, input.collAmt, input.loanKey, input.borrowerPk, input.collBlind).note;
  const reqCommit = C.H([
    input.principal,
    input.max_rate_bps,
    input.term_ms,
    input.borrowerPk,
    collNote,
    input.salt_req,
  ]);
  return { collNote, reqCommit };
}

/** New terms at the posted rate, the Interest and Terms2 blocks shared by settle and refinance. */
export function newTerms(C, input, field) {
  const term = interest(input.principal, input.max_rate_bps, input.term_ms);
  const maturity = input.now_s + term.term_s;
  const t = terms2(C, {
    owed: term.owed,
    maturityS: maturity,
    borrowerPk: input.borrowerPk,
    lenderPk: input.lenderPk,
    principal: input.principal,
    rateBps: input.max_rate_bps,
    encX: input.encX,
    encY: input.encY,
    saltT: C.H([DOM.TSALT, field, input.ns]),
  });
  return { owed: term.owed, maturity, hRest: t.hRest, termsCommit: t.terms };
}

export function loanSettleParts(C, input) {
  const field = lockField(C, input.loanKey);
  const lock = lock5(C, {
    field,
    ownerPk: input.lenderPk,
    ns: input.ns,
    amount: input.principal,
    b: input.b,
    unlockS: input.unlock_s,
  });
  const { fee } = flatFee(input);
  const value = valueAt(input.collAmt, input.pClaim, input.c_dec, input.l_dec, input.expo).v;
  const terms = newTerms(C, input, field);
  return {
    field,
    lock: lock.lock,
    nLock: lock.N,
    ...requestCommit(C, input),
    ...terms,
    ...feeOut(C, input, fee),
    principalNote: C.H([mod(input.principal - fee), input.pkB, input.blindB]),
    priceDigest: priceDigestOf(C, input),
    value,
    ltvHolds: terms.owed * 10_000n <= value * input.ltv_bps,
    pad0: padLeaf(C, input.padPk0, input.padBlind0),
    pad1: padLeaf(C, input.padPk1, input.padBlind1),
    nDummy: dummyNull(C, input.dummySeed),
    ...delivery(C, input),
  };
}

export const ctxDigest = (p, input) => [
  DOM.A2,
  p.reqCommit,
  p.field,
  input.now_s,
  input.fee_commit,
  input.cfg_version,
  input.extHash,
  input.relayer_fee,
  p.priceDigest,
];
export const outDigest = (p) => [DOM.A2O, p.termsCommit, p.principalNote, p.feeNote, p.pad0, p.pad1];
export const delDigest = (p) => [DOM.A2D, p.E[0], p.E[1], p.ct1, p.ct2, p.feeE[0], p.feeE[1], p.feeCt];

export function loanSettleRow(C, input) {
  const p = loanSettleParts(C, input);
  return {
    rootOut: input.root,
    nLock: p.nLock,
    nDummy: p.nDummy,
    hCtx: C.H(ctxDigest(p, input)),
    hOut: C.H(outDigest(p)),
    hDel: C.H(delDigest(p)),
  };
}

const isU = (x, bits) => typeof x === "bigint" && x >= 0n && x < 1n << BigInt(bits);

/** Interest's ranges and hints (`lib/interest.circom`) at the posted rate. */
export function interestRefusal(input) {
  if (!isU(input.principal, 64)) return "principal is not a u64";
  if (input.max_rate_bps > 10_000n) return "rate over 10000 bps";
  if (!isU(input.term_ms, 64) || input.term_ms > TERM_MAX_MS) return "term over the cap";
  const t = interest(input.principal, input.max_rate_bps, input.term_ms);
  if (input.q_term !== t.q_term || input.r_term !== t.r_term) return "term hint";
  if (input.q_intr !== t.q_intr || input.r_intr !== t.r_intr) return "interest hint";
  if (!isU(t.owed, 64)) return "owed is not a u64";
  if (!isU(input.now_s, 64) || !isU(input.now_s + t.term_s, 64)) return "now or maturity is not a u64";
  return null;
}

/** ValueAt and OverLine (`lib/value.circom`): the new debt under the line at the claimed price. */
export function ltvRefusal(input, owed) {
  if (input.c_dec > DEC_MAX || input.l_dec > DEC_MAX || input.expo > DEC_MAX) return "decimals over 18";
  if (!isU(input.collAmt, 64) || !isU(input.pClaim, 64)) return "collateral or price is not a u64";
  const vat = valueAt(input.collAmt, input.pClaim, input.c_dec, input.l_dec, input.expo);
  if (input.q_v !== vat.q || input.r_v !== vat.r) return "value hint";
  if (input.ltv_bps > 10_000n) return "ltv over 10000 bps";
  if (owed * 10_000n > vat.v * input.ltv_bps) return "over the LTV line";
  return null;
}

/** FeeFlat on = 1 plus the commit opening (`lib/fee_flat.circom`). */
export function feeRefusal(C, input) {
  if (input.base !== input.principal) return "base is not the principal";
  if (input.q !== 0n || input.r !== 0n) return "q or r is not 0";
  if (input.fee_bps > MAX_FEE_BPS) return "fee_bps over the cap";
  const opening = [input.fee_bps, input.fee_min, input.fee_max, input.fee_pk, input.tX, input.tY];
  if (C.H([DOM.FEE, ...opening, input.fee_salt, input.cfg_version]) !== input.fee_commit)
    return "fee commit does not open";
  const f = flatFee(input);
  return f.ok ? null : f.error;
}

/** Why the circuit has no witness for `input`, or null. Mirrors the constraints the checks exercise. */
export function loanSettleRefusal(C, input) {
  if (input.relayer_fee !== 0n) return "relayer_fee is not 0";
  if (!isU(input.unlock_s, 64)) return "unlock_s is not a u64";
  if (input.b !== offerBlind(C, input.ns, input.encX, input.encY))
    return "the lock blind does not bind the enc point";
  const p = loanSettleParts(C, input);
  if (rootOf(C, p.lock, input.lockIndex, input.lockPath) !== input.root) return "the lock is not in the tree";
  return (
    interestRefusal(input) ??
    feeRefusal(C, input) ??
    (isU(input.principal - p.fee, 64) ? null : "net is not a u64") ??
    ltvRefusal(input, p.owed)
  );
}

export function loanSettleCase(C, over = {}) {
  const v = { ...DEFAULTS, ...over };
  const field = lockField(C, v.loanKey);
  const offer = offerOf(C, field, v.principal, v.offer);
  const tree = offerTree(C, offer.lock, v.before, v.loanKey);
  const term = interest(v.principal, v.maxRate, v.termMs);
  const vat = valueAt(v.collAmt, v.pClaim, v.cDec, v.lDec, v.expo);
  const input = {
    principal: v.principal,
    max_rate_bps: v.maxRate,
    term_ms: v.termMs,
    borrowerPk: pkOf(C, v.borrowerSk),
    collAmt: v.collAmt,
    collBlind: v.collBlind,
    salt_req: v.saltReq,
    loanKey: v.loanKey,
    lenderPk: offer.lenderPk,
    ns: offer.ns,
    b: offer.b,
    unlock_s: offer.unlockS,
    encX: offer.enc[0],
    encY: offer.enc[1],
    lockIndex: tree.index,
    lockPath: tree.path,
    root: tree.root,
    pkB: v.pkB,
    blindB: v.blindB,
    e: v.e,
    q_term: term.q_term,
    r_term: term.r_term,
    q_intr: term.q_intr,
    r_intr: term.r_intr,
    now_s: v.now,
    pClaim: v.pClaim,
    expo: v.expo,
    c_dec: v.cDec,
    l_dec: v.lDec,
    ltv_bps: v.ltv,
    q_v: vat.q,
    r_v: vat.r,
    padPk0: v.padPk0,
    padBlind0: v.padBlind0,
    padPk1: v.padPk1,
    padBlind1: v.padBlind1,
    dummySeed: v.dummySeed,
    extHash: v.extHash ?? extHash(settleExt(v)),
    relayer_fee: v.relayerFee,
    ...feeInputs(C, v, v.base ?? v.principal),
  };
  const row = loanSettleRow(C, input);
  return {
    v,
    offer,
    tree,
    input,
    row,
    parts: loanSettleParts(C, input),
    publics: OUTPUTS.map((k) => row[k]),
  };
}

export const F = 50_000n;
export const FLAT = { bps: 1n, feeMin: F, feeMax: F };
export const SUI_USDC = {
  cDec: 9n,
  lDec: 6n,
  expo: 8n,
  pClaim: 200_000_000n,
  collAmt: 5_000_000_000n,
  ltv: 5000n,
};

export function loanSettleCases(C) {
  const cases = {
    rate_zero_fee0: {},
    flat_fee: { ...FLAT },
    flat_fee_at_ten_f: { ...FLAT, principal: 10n * F },
    deep_leaf_decimals: { ...FLAT, ...SUI_USDC, before: 1_000, offer: { ns: 777n, unlockS: 1_700_100_005n } },
  };
  return Object.fromEntries(
    Object.entries(cases).map(([name, over]) => {
      const c = loanSettleCase(C, over);
      const move = { relayer: c.v.relayer, relayer_fee: c.v.relayerFee, round: 0n, kind: KIND };
      return [name, { input: c.input, move, fee: c.parts.fee, publics: c.publics }];
    }),
  );
}
