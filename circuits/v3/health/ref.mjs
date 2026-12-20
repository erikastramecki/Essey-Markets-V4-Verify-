import { DOM, collLock, feeBundle, pkOf, point, valueAt } from "../../../scripts/v3/spikes/crypto.mjs";
import { DOM as Z1 } from "../ref/z1-domains.mjs";

export const MODE = {
  OPEN: 1n,
  HEARTBEAT: 2n,
  TOPUP: 3n,
  LIQUIDATE: 4n,
  DEFAULT: 5n,
  RELEASE: 6n,
  FAULT: 7n,
};
export const GRACE_S = 300n;
export const HEALTH_VERSION = 2n;
const BPS = 10_000n;
const ZERO_OUT = { amount: 0n, pk: 0n, blind: 0n };

// 1 BTC (8 decimals) at 60_000 USDC (6 decimals), price exponent 8.
export const BASE = {
  loanKey: 300n,
  collAmt: 100_000_000n,
  collBlind: 301n,
  borrowerSk: 302n,
  principal: 30_000_000_000n,
  rate_bps: 800n,
  owed: 31_000_000_000n,
  maturity_s: 1_800_000_000n,
  lenderSk: 303n,
  lenderEncSk: 6n,
  salt_t: 304n,
  max_rate_bps: 1_000n,
  term_ms: 86_400_000n,
  salt_req: 308n,
  addAmt: 0n,
  addBlind: 309n,
  c_dec: 8n,
  l_dec: 6n,
  expo: 8n,
  ltv_bps: 7_000n,
  liq_bps: 8_500n,
  bonus_bps: 500n,
  keeper_bps: 100n,
  p_spot: 6_000_000_000_000n,
  p_ema: 6_000_000_000_000n,
  time_s: 1_700_000_000n,
  nonce: 7n,
  keeperSk: 305n,
  keeperBlind: 306n,
  padSk1: 310n,
  padBlind1: 311n,
  dummySeed0: 312n,
  dummySeed1: 313n,
  extHash: 307n,
  eL: 5n,
  eph: 4n,
  feeBps: 50n,
  feeMin: 0n,
  feeMax: 2n ** 63n,
};

const min = (a, b) => (a < b ? a : b);

// lib CollFor divides after cancelling the common power of ten, so its remainder is
// the reduced one. scripts/v3/spikes/crypto.mjs collFor returns the unreduced remainder.
export function collFor(value, price, cDec, lDec, expo) {
  const shift = cDec + expo - lDec;
  const num = shift >= 0n ? value * 10n ** shift : value;
  const den = shift >= 0n ? price : price * 10n ** -shift;
  return { q: num / den, r: num % den };
}

export const hRestOf = (C, t) => C.H([Z1.TREST, t.principal, t.rate_bps, C.H([t.encX, t.encY]), t.salt_t]);

export const termsOf = (C, t) => C.H([Z1.TERMS, t.owed, t.maturity_s, t.borrowerPk, t.lenderPk, t.hRest]);

function outputsFor(p, v) {
  const { fee, kf, seize, avail, lockPk, bD0, bD1 } = v;
  const mode = p.mode;
  const pads = [
    { amount: 0n, pk: v.padPk1, blind: p.padBlind1 },
    { amount: 0n, pk: v.keeperPk, blind: p.keeperBlind },
  ];
  if (mode === MODE.OPEN) return [ZERO_OUT, ...pads];
  if (mode === MODE.HEARTBEAT || mode === MODE.TOPUP) {
    return [{ amount: avail - fee, pk: lockPk, blind: bD0 }, ...pads];
  }
  if (mode === MODE.RELEASE) {
    return [{ amount: avail - fee, pk: v.borrowerPk, blind: bD0 }, ...pads];
  }
  return [
    { amount: seize - fee - kf, pk: v.lenderPk, blind: bD0 },
    { amount: avail - seize, pk: v.borrowerPk, blind: bD1 },
    { amount: kf, pk: v.keeperPk, blind: p.keeperBlind },
  ];
}

export function healthCase(C, mode, over = {}) {
  const p = { ...BASE, ...over, mode: BigInt(mode) };
  const priced = p.mode === MODE.LIQUIDATE || p.mode === MODE.DEFAULT;
  const borrowerPk = pkOf(C, p.borrowerSk);
  const lenderPk = pkOf(C, p.lenderSk);
  const keeperPk = pkOf(C, p.keeperSk);
  const padPk1 = pkOf(C, p.padSk1);
  const enc = point(C, p.lenderEncSk);
  const lock = collLock(C, p.collAmt, p.loanKey, borrowerPk, p.collBlind);

  const hRest = p.hRest ?? hRestOf(C, { ...p, encX: enc[0], encY: enc[1] });
  const termsH = termsOf(C, { ...p, borrowerPk, lenderPk, hRest });
  const reqH = C.H([p.principal, p.max_rate_bps, p.term_ms, borrowerPk, lock.note, p.salt_req]);
  const commitIn = p.mode === MODE.OPEN ? reqH : termsH;

  const spot = valueAt(p.collAmt, p.p_spot, p.c_dec, p.l_dec, p.expo);
  const ema = valueAt(p.collAmt, p.p_ema, p.c_dec, p.l_dec, p.expo);
  const prodT = (priced ? p.owed : 0n) * (BPS + p.bonus_bps);
  const target = prodT / BPS;
  const seizeR = collFor(target, priced ? p.p_spot : 1n, p.c_dec, p.l_dec, p.expo);
  const avail = p.collAmt + (p.mode === MODE.TOPUP ? p.addAmt : 0n);
  let seize = 0n;
  if (priced) seize = min(seizeR.q, p.collAmt);
  if (p.mode === MODE.FAULT) seize = p.collAmt;

  const lane = feeBundle(C, {
    base: 0n,
    bps: p.feeBps,
    feeMin: p.feeMin,
    feeMax: p.feeMax,
    eph: p.eph,
    cfg: p.cfg,
  });
  const prodK = seize * p.keeper_bps;
  const kf = prodK / BPS;
  const bD0 = C.H([DOM.BLIND, p.collBlind, 0n, p.nonce]);
  const bD1 = C.H([DOM.BLIND, p.collBlind, 1n, p.nonce]);
  const outs = outputsFor(p, {
    fee: lane.fee,
    kf,
    seize,
    avail,
    lockPk: lock.lockPk,
    bD0,
    bD1,
    borrowerPk,
    lenderPk,
    keeperPk,
    padPk1,
  });
  const outNotes = outs.map((o) => C.H([o.amount, o.pk, o.blind]));

  const addNote = C.H([p.addAmt, lock.lockPk, p.addBlind]);
  const addCommit = over.addCommit ?? (p.mode === MODE.TOPUP ? addNote : 0n);

  let delivery = { lEx: 0n, lEy: 1n, lCt: 0n };
  if (p.mode === MODE.TOPUP) {
    const E = C.mul(C.Base8, p.eL);
    const S = C.mul(enc.point, p.eL);
    delivery = { lEx: E[0], lEy: E[1], lCt: C.add(outs[0].amount, C.H([S[0], 2n])) };
  }

  const hP = C.H([p.c_dec, p.l_dec, p.ltv_bps, p.liq_bps, p.bonus_bps, p.keeper_bps, p.time_s, p.nonce]);
  const hS = C.H([
    p.mode,
    p.loanKey,
    lock.note,
    commitIn,
    addCommit,
    lane.fee_commit,
    lane.cfg,
    p.extHash,
    hP,
  ]);
  const hA = C.H([p.p_spot, p.p_ema, p.expo, ...outNotes, lane.fee_note, HEALTH_VERSION]);
  const dummies = [C.H([DOM.DUMMY, p.dummySeed0]), C.H([DOM.DUMMY, p.dummySeed1])];
  const hD = C.H([lane.ephX, lane.ephY, lane.fee_ct, delivery.lEx, delivery.lEy, delivery.lCt, ...dummies]);

  const { base: _base, ...laneInputs } = lane.inputs;
  const input = {
    mode: p.mode,
    loanKey: p.loanKey,
    collAmt: p.collAmt,
    collBlind: p.collBlind,
    borrowerPk,
    principal: p.principal,
    rate_bps: p.rate_bps,
    owed: p.owed,
    maturity_s: p.maturity_s,
    lenderPk,
    lenderEncX: enc[0],
    lenderEncY: enc[1],
    salt_t: p.salt_t,
    hRest,
    max_rate_bps: p.max_rate_bps,
    term_ms: p.term_ms,
    salt_req: p.salt_req,
    addAmt: p.addAmt,
    addBlind: p.addBlind,
    addCommit,
    c_dec: p.c_dec,
    l_dec: p.l_dec,
    expo: p.expo,
    ltv_bps: p.ltv_bps,
    liq_bps: p.liq_bps,
    bonus_bps: p.bonus_bps,
    keeper_bps: p.keeper_bps,
    p_spot: p.p_spot,
    p_ema: p.p_ema,
    time_s: p.time_s,
    nonce: p.nonce,
    keeperPk,
    keeperBlind: p.keeperBlind,
    padPk1,
    padBlind1: p.padBlind1,
    dummySeed0: p.dummySeed0,
    dummySeed1: p.dummySeed1,
    extHash: p.extHash,
    eL: p.eL,
    q_spot: spot.q,
    r_spot: spot.r,
    q_ema: ema.q,
    r_ema: ema.r,
    q_target: target,
    r_target: prodT % BPS,
    q_seize: seizeR.q,
    r_seize: seizeR.r,
    q_kf: kf,
    r_kf: prodK % BPS,
    ...laneInputs,
  };
  return {
    input,
    hS,
    hA,
    hD,
    commitIn,
    reqH,
    termsH,
    hRest,
    hP,
    dummies,
    outs,
    outNotes,
    delivery,
    seize,
    kf,
    avail,
    fee: lane.fee,
    lane,
    lock,
    spot: spot.q,
    ema: ema.q,
    seizeR: seizeR.q,
  };
}
