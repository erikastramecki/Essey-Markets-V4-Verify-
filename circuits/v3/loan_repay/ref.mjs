// Reference for circuits/v3/loan_repay/loan_repay.circom (A §6.6, kind 14).

import { DOM, feeBundle, joinSplit, pkOf, point } from "../../../scripts/v3/spikes/crypto.mjs";
import { feeFlat } from "../ref/fee-flat.mjs";
import { DOM as Z1 } from "../ref/z1-domains.mjs";

export const LEVELS = 20;
export const KIND = 14;
export const OUTPUTS = ["lender_note", "change", "fee_note", "pad", "hCtx"];
export const PUBLIC_ORDER = [...OUTPUTS, "root", "n0", "n1"];

const DEFAULTS = {
  in0: 400n,
  sk0: 19n,
  blind0: 20n,
  in1: 200n,
  sk1: 21n,
  blind1: 22n,
  principal: 1000n,
  rate: 500n,
  owed: 500n,
  maturity_s: 1_700_000_000n,
  borrowerSk: 60n,
  lenderSk: 61n,
  encSk: 6n,
  salt_t: 62n,
  eL: 5n,
  cPk: 63n,
  cBlind: 64n,
  padPk: 65n,
  padBlind: 66n,
  relayer_fee: 0n,
  extHash: 67n,
  bps: 0n,
  feeMin: 0n,
  feeMax: 0n,
  eph: 4n,
};

export function termsCommit(C, t) {
  const hRest = C.H([Z1.TREST, t.principal, t.rate, C.H([t.encX, t.encY]), t.salt_t]);
  return C.H([Z1.TERMS, t.owed, t.maturity_s, t.borrowerPk, t.lenderPk, hRest]);
}

// FeeFlat with on = 1: fee <== live * fee_min (lib/fee_flat.circom:61), q and r fixed to 0. Whether the
// config has a witness at this base is feeFlat's answer (ref/fee-flat.mjs); a refused case keeps the fee a
// cheating prover would claim. The ECDH, note and ciphertext lines are FeeLane's, so feeBundle's keys are reused.
export function flatLane(C, { base, bps, feeMin, feeMax, eph }) {
  const lane = feeBundle(C, { base, bps, feeMin, feeMax, eph });
  const fee = bps === 0n ? 0n : feeMin;
  return {
    ...lane,
    fee,
    q: 0n,
    r: 0n,
    fee_note: C.H([fee, lane.feePk, C.H([DOM.FBLIND, lane.Sx])]),
    fee_ct: C.add(fee, C.H([DOM.FBLIND, lane.Sx, 1n])),
    inputs: { ...lane.inputs, q: 0n, r: 0n },
  };
}

export const flatHasWitness = ({ base, bps, feeMin, feeMax }) =>
  feeFlat({ on: 1n, base, feeBps: bps, feeMin, feeMax }).ok;

export function lenderDelivery(C, enc, eL) {
  const E = point(C, eL);
  const S = C.mul(enc.point, eL);
  return { eLx: E[0], eLy: E[1], blind: C.H([DOM.LBLIND, S[0]]) };
}

// The lender's side: encSk and the stored repay_eph give the same blind (A §6.6 lender delivery).
export function lenderRecover(C, encSk, eLx, eLy) {
  const E = [C.baby.F.e(eLx), C.baby.F.e(eLy)];
  return C.H([DOM.LBLIND, C.mul(E, encSk)[0]]);
}

export function repayCtx(C, m) {
  const lane = [m.fee_commit, m.eLx, m.eLy, m.ephX, m.ephY, m.fee_ct];
  return C.H([DOM.A3, m.terms_commit, ...lane, m.extHash, m.relayer_fee]);
}

export function loanRepayCase(C, over = {}) {
  const v = { ...DEFAULTS, ...over };
  const enc = point(C, v.encSk);
  const terms = {
    principal: v.principal,
    rate: v.rate,
    owed: v.owed,
    maturity_s: v.maturity_s,
    borrowerPk: pkOf(C, v.borrowerSk),
    lenderPk: pkOf(C, v.lenderSk),
    encX: enc[0],
    encY: enc[1],
    salt_t: v.salt_t,
  };
  const fee = flatLane(C, {
    base: v.base ?? v.owed,
    bps: v.bps,
    feeMin: v.feeMin,
    feeMax: v.feeMax,
    eph: v.eph,
  });
  const cAmt = v.cAmt ?? v.in0 + v.in1 - v.owed - fee.fee - v.relayer_fee;
  const js = joinSplit(C, LEVELS, v.in0, v.sk0, v.blind0, v.in1, v.sk1, v.blind1);
  const lender = lenderDelivery(C, enc, v.eL);
  const move = {
    terms_commit: termsCommit(C, terms),
    fee_commit: fee.fee_commit,
    eLx: lender.eLx,
    eLy: lender.eLy,
    ephX: fee.ephX,
    ephY: fee.ephY,
    fee_ct: fee.fee_ct,
    extHash: v.extHash,
    relayer_fee: v.paidRelayerFee ?? v.relayer_fee,
  };
  const input = {
    ...js,
    ...terms,
    eL: v.eL,
    cAmt,
    cPk: v.cPk,
    cBlind: v.cBlind,
    padPk: v.padPk,
    padBlind: v.padBlind,
    relayer_fee: v.relayer_fee,
    extHash: v.extHash,
    ...fee.inputs,
  };
  const row = {
    lender_note: C.H([v.owed, terms.lenderPk, lender.blind]),
    change: C.H([cAmt, v.cPk, v.cBlind]),
    fee_note: fee.fee_note,
    pad: C.H([0n, v.padPk, v.padBlind]),
    hCtx: repayCtx(C, { ...move, relayer_fee: v.relayer_fee }),
  };
  const publics = [...OUTPUTS.map((k) => row[k]), js.root, js.n0, js.n1];
  return { input, row, fee, v, terms, lender, move, publics };
}

export const FLAT_F = 100_000n;

// Owed 1_000_000 = 10 FLAT_F sits on the 10% rule's edge (lib/fee_flat.circom:69-72).
export function loanRepayCases(C) {
  const funded = { in0: 700_000n, in1: 450_000n, owed: 1_000_000n, principal: 950_000n };
  const flat = { bps: 1n, feeMin: FLAT_F, feeMax: FLAT_F };
  const specs = {
    repay_fee0: funded,
    repay_fee_flat: { ...funded, ...flat },
    repay_fee_flat_bps1000: { ...funded, ...flat, bps: 1000n },
    repay_relayer_fee7: { ...funded, ...flat, relayer_fee: 7n },
    repay_exact_no_change: { ...funded, in0: 1_000_000n, in1: 0n },
  };
  const cases = {};
  for (const [name, spec] of Object.entries(specs)) {
    const c = loanRepayCase(C, spec);
    cases[name] = { input: c.input, publics: c.publics, move: c.move };
  }
  return cases;
}
