// Reference for circuits/v3/loan_refi/loan_refi.circom (Z1-INTERFACE-FREEZE.md §3.2).

import { DOM, R, interest, pkOf, point, valueAt } from "../../../scripts/v3/spikes/crypto.mjs";
import { NO_ADDRESS, extHash } from "../joinsplit/ref.mjs";
import {
  F,
  FLAT,
  SUI_USDC,
  delivery,
  dummyNull,
  feeInputs,
  feeOut,
  feeRefusal,
  flatFee,
  interestRefusal,
  lock5,
  lockField,
  ltvRefusal,
  newTerms,
  offerBlind,
  offerOf,
  offerTree,
  padLeaf,
  priceDigestOf,
  requestCommit,
  rootOf,
  sharedX,
  terms2,
} from "../loan_settle/ref.mjs";

export const KIND = 15n;
export const OUTPUTS = ["rootOut", "nLock", "nDummy", "hCtx", "hOut", "hDel", "hOld"];

const DEFAULTS = {
  loanKey: 202n,
  round: 1n,
  principal: 1_000_000n,
  maxRate: 1000n,
  termMs: 86_400_000n,
  borrowerSk: 203n,
  collAmt: 5_000_000n,
  collBlind: 201n,
  saltReq: 210n,
  pkB: 206n,
  blindB: 207n,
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
  principalOld: 800_000n,
  rateOld: 400n,
  owedOld: 600_000n,
  maturityOld: 1_699_000_000n,
  lenderSkOld: 212n,
  encScalarOld: 8n,
  saltOld: 213n,
  eP: 7n,
  pClaim: 1n,
  expo: 0n,
  cDec: 0n,
  lDec: 0n,
  ltv: 8000n,
  padPk: 214n,
  padBlind: 215n,
  dummySeed: 216n,
};

const mod = (x) => ((x % R) + R) % R;

export function refiExt(v) {
  return {
    relayerFee: v.relayerFee,
    recipient: NO_ADDRESS,
    relayer: v.relayer,
    nonceOrRound: v.round,
    kind: KIND,
  };
}

export function termsOldOf(C, input) {
  return terms2(C, {
    owed: input.owedOld,
    maturityS: input.maturityOld,
    borrowerPk: input.borrowerPk,
    lenderPk: input.lenderPkOld,
    principal: input.principalOld,
    rateBps: input.rateOld,
    encX: input.encXOld,
    encY: input.encYOld,
    saltT: input.saltOld,
  }).terms;
}

export function payoffNoteOf(C, owed, lenderPk, sharedSecretX) {
  return C.H([owed, lenderPk, C.H([DOM.LBLIND, sharedSecretX])]);
}

/** What the old lender does with its enc secret and the stored (ePx, ePy). */
export function payoffNoteFor(C, encScalarOld, ePx, ePy, owed, lenderPk) {
  return payoffNoteOf(C, owed, lenderPk, sharedX(C, ePx, ePy, encScalarOld));
}

export function loanRefiParts(C, input) {
  const field = lockField(C, input.loanKey, input.round);
  const lock = lock5(C, {
    field,
    ownerPk: input.lenderPk,
    ns: input.ns,
    amount: input.principal,
    b: input.b,
    unlockS: input.unlock_s,
  });
  const { fee } = flatFee(input);
  const rest = input.principal - input.owedOld - fee;
  const value = valueAt(input.collAmt, input.pClaim, input.c_dec, input.l_dec, input.expo).v;
  const terms = newTerms(C, input, field);
  const payoffS = sharedX(C, input.encXOld, input.encYOld, input.eP);
  return {
    field,
    lock: lock.lock,
    nLock: lock.N,
    ...requestCommit(C, input),
    ...terms,
    termsOld: termsOldOf(C, input),
    ...feeOut(C, input, fee),
    rest,
    borrowerNote: C.H([mod(rest), input.pkB, input.blindB]),
    payoffE: point(C, input.eP),
    payoffNote: payoffNoteOf(C, input.owedOld, input.lenderPkOld, payoffS),
    pad: padLeaf(C, input.padPk, input.padBlind),
    nDummy: dummyNull(C, input.dummySeed),
    priceDigest: priceDigestOf(C, input),
    value,
    ltvHolds: terms.owed * 10_000n <= value * input.ltv_bps,
    ...delivery(C, input),
  };
}

export const ctxDigest = (p, input) => [
  DOM.A6,
  p.reqCommit,
  p.field,
  input.now_s,
  input.fee_commit,
  input.cfg_version,
  input.extHash,
  input.relayer_fee,
];
export const outDigest = (p) => [DOM.A6O, p.termsCommit, p.borrowerNote, p.feeNote, p.payoffNote, p.pad];
export const delDigest = (p) => [
  DOM.A6D,
  p.E[0],
  p.E[1],
  p.ct1,
  p.ct2,
  p.feeE[0],
  p.feeE[1],
  p.feeCt,
  p.payoffE[0],
  p.payoffE[1],
];
export const oldDigest = (p) => [DOM.A6P, p.termsOld, p.collNote, p.priceDigest];

export function loanRefiRow(C, input) {
  const p = loanRefiParts(C, input);
  return {
    rootOut: input.root,
    nLock: p.nLock,
    nDummy: p.nDummy,
    hCtx: C.H(ctxDigest(p, input)),
    hOut: C.H(outDigest(p)),
    hDel: C.H(delDigest(p)),
    hOld: C.H(oldDigest(p)),
  };
}

const isU64 = (x) => x >= 0n && x < 1n << 64n;

/** Why the circuit has no witness for `input`, or null. Mirrors the constraints the checks exercise. */
export function loanRefiRefusal(C, input) {
  if (input.round === 0n) return "round 0 is not a refinance";
  if (input.relayer_fee !== 0n) return "relayer_fee is not 0";
  if (!isU64(input.unlock_s)) return "unlock_s is not a u64";
  if (input.b !== offerBlind(C, input.ns, input.encX, input.encY))
    return "the lock blind does not bind the enc point";
  if (!isU64(input.owedOld)) return "owedOld is not a u64";
  const p = loanRefiParts(C, input);
  if (rootOf(C, p.lock, input.lockIndex, input.lockPath) !== input.root) return "the lock is not in the tree";
  return (
    interestRefusal(input) ??
    feeRefusal(C, input) ??
    (p.rest >= 0n ? null : "the payoff and the fee exceed the principal") ??
    ltvRefusal(input, p.owed)
  );
}

export function loanRefiCase(C, over = {}) {
  const v = { ...DEFAULTS, ...over };
  const field = lockField(C, v.loanKey, v.round);
  const offer = offerOf(C, field, v.principal, v.offer);
  const tree = offerTree(C, offer.lock, v.before, v.loanKey);
  const term = interest(v.principal, v.maxRate, v.termMs);
  const encOld = v.encOld ?? point(C, v.encScalarOld);
  const vat = valueAt(v.collAmt, v.pClaim, v.cDec, v.lDec, v.expo);
  const input = {
    round: v.round,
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
    now_s: v.now,
    q_term: term.q_term,
    r_term: term.r_term,
    q_intr: term.q_intr,
    r_intr: term.r_intr,
    extHash: v.extHash ?? extHash(refiExt(v)),
    relayer_fee: v.relayerFee,
    principalOld: v.principalOld,
    rateOld: v.rateOld,
    owedOld: v.owedOld,
    maturityOld: v.maturityOld,
    lenderPkOld: pkOf(C, v.lenderSkOld),
    encXOld: encOld[0],
    encYOld: encOld[1],
    saltOld: v.saltOld,
    eP: v.eP,
    pClaim: v.pClaim,
    expo: v.expo,
    c_dec: v.cDec,
    l_dec: v.lDec,
    ltv_bps: v.ltv,
    q_v: vat.q,
    r_v: vat.r,
    padPk: v.padPk,
    padBlind: v.padBlind,
    dummySeed: v.dummySeed,
    ...feeInputs(C, v, v.base ?? v.principal),
  };
  const row = loanRefiRow(C, input);
  return { v, offer, tree, input, row, parts: loanRefiParts(C, input), publics: OUTPUTS.map((k) => row[k]) };
}

export function loanRefiCases(C) {
  const cases = {
    rate_zero_fee0: {},
    flat_fee: { ...FLAT },
    round2_decimals_deep_leaf: { ...FLAT, ...SUI_USDC, round: 2n, before: 1_000, offer: { ns: 778n } },
    flat_fee_at_ten_f: { ...FLAT, principal: 10n * F, owedOld: 300_000n },
    payoff_takes_all_but_the_fee: { ...FLAT, owedOld: 950_000n },
  };
  return Object.fromEntries(
    Object.entries(cases).map(([name, over]) => {
      const c = loanRefiCase(C, over);
      const move = { relayer: c.v.relayer, relayer_fee: c.v.relayerFee, round: c.v.round, kind: KIND };
      return [name, { input: c.input, move, fee: c.parts.fee, publics: c.publics }];
    }),
  );
}
