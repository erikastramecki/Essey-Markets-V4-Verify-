import { loanRefiCase } from "../../../circuits/v3/loan_refi/ref.mjs";
import { loanSettleCase } from "../../../circuits/v3/loan_settle/ref.mjs";
import { reclaimInput } from "../../../circuits/v3/reclaim/reclaim-ref.mjs";
import { saleInput } from "../../../circuits/v3/sale_settle/ref.mjs";
import { collFor, feeBundle, joinSplit, pkOf, point, valueAt } from "./crypto.mjs";

const LEVELS = 20;

export function inputsFor(name, C) {
  if (name === "item_claim") return itemClaim(C);
  if (name === "fee_lane") return feeLaneInput(C);
  if (name === "deposit") return deposit(C);
  if (name === "js4") return js4(C);
  if (name === "coll_lock") return collLockIn(C);
  if (name === "loan_offer") return loanOffer(C);
  if (name === "loan_repay") return loanRepay(C);
  if (name === "reclaim") return reclaimInput(C);
  if (name === "lock_bid") return lockBid(C);
  if (name === "sale_settle") return saleInput(C);
  if (name === "loan_settle") return loanSettleCase(C).input;
  if (name === "loan_refi") return loanRefiCase(C).input;
  if (name === "health_liq") return healthLiq(C);
  throw new Error(`no witness builder for ${name}`);
}

function feeLaneInputs(C, spec) {
  return feeBundle(C, spec).inputs;
}

function itemClaim() {
  return {
    claimSk: 7n,
    claimSalt: 8n,
    roomField: 9n,
    recipientField: 10n,
    relayerField: 11n,
  };
}

function deposit(C) {
  const value = 10000n;
  const fee = feeBundle(C, { base: value, bps: 100n, feeMin: 0n, feeMax: 1000000n });
  return { value, pk: pkOf(C, 5n), blind: 6n, ...fee.inputs };
}

function js4(C) {
  const js = joinSplit(C, LEVELS, 100n, 2n, 3n, 50n, 4n, 5n);
  const fee = feeBundle(C, { base: 0n });
  return {
    ...js,
    publicAmount: 0n,
    extHash: 14n,
    withdraw: 0n,
    wd: 0n,
    outAmount0: 80n,
    outPk0: 21n,
    outBlind0: 22n,
    outAmount1: 70n,
    outPk1: 23n,
    outBlind1: 24n,
    padPk: 12n,
    padBlind: 13n,
    relayer_fee: 0n,
    ...fee.inputs,
  };
}

function collLockIn(C) {
  const js = joinSplit(C, LEVELS, 300n, 8n, 9n, 200n, 10n, 11n);
  const fee = feeBundle(C, { base: 0n });
  return {
    ...js,
    amt: 400n,
    loanKey: 32n,
    lockPk: 4242n,
    b: 31n,
    cAmt: 100n,
    cPk: 33n,
    cBlind: 34n,
    relayer_fee: 0n,
    extHash: 35n,
    padPk0: 51n,
    padBlind0: 52n,
    padPk1: 53n,
    padBlind1: 54n,
    ...fee.inputs,
  };
}

function loanOffer(C) {
  const js = joinSplit(C, LEVELS, 700n, 15n, 16n, 300n, 17n, 18n);
  const fee = feeBundle(C, { base: 0n });
  const enc = point(C, 6n);
  return {
    ...js,
    principal: 600n,
    max_rate_bps: 1000n,
    term_ms: 86400000n,
    borrowerPk: pkOf(C, 40n),
    collNote0: 41n,
    salt_req: 42n,
    loanKey: 43n,
    round: 0n,
    rate_bps: 500n,
    salt: 47n,
    lenderPk: pkOf(C, 44n),
    encX: enc[0],
    encY: enc[1],
    ns: 45n,
    b: 46n,
    cAmt: 400n,
    cPk: 48n,
    cBlind: 49n,
    relayer_fee: 0n,
    extHash: 50n,
    ...fee.inputs,
  };
}

function loanRepay(C) {
  const js = joinSplit(C, LEVELS, 400n, 19n, 20n, 200n, 21n, 22n);
  const fee = feeBundle(C, { base: 500n });
  const enc = point(C, 6n);
  return {
    ...js,
    principal: 1000n,
    rate: 500n,
    owed: 500n,
    maturity_s: 1700000000n,
    borrowerPk: pkOf(C, 60n),
    lenderPk: pkOf(C, 61n),
    encX: enc[0],
    encY: enc[1],
    salt_t: 62n,
    eL: 5n,
    cAmt: 100n,
    cPk: 63n,
    cBlind: 64n,
    padPk: 65n,
    padBlind: 66n,
    relayer_fee: 0n,
    extHash: 67n,
    ...fee.inputs,
  };
}

function lockBid(C) {
  const js = joinSplit(C, LEVELS, 120n, 25n, 26n, 80n, 27n, 28n);
  const fee = feeBundle(C, { base: 0n });
  return {
    root: js.root,
    publicAmount: 0n,
    extHash: 87n,
    n0: js.n0,
    n1: js.n1,
    inAmount: js.inAmount,
    inPrivateKey: js.inPrivateKey,
    inBlinding: js.inBlinding,
    inPathIndices: js.inPathIndices,
    inPathElements: js.inPathElements,
    amount: 150n,
    ownerPk: pkOf(C, 80n),
    ns: 81n,
    b: 82n,
    roomField: 83n,
    v: 100n,
    s: 84n,
    chg: 50n,
    pkC: 85n,
    bC: 86n,
    relayer_fee: 0n,
    ...fee.inputs,
  };
}

function healthLiq(C) {
  const collAmt = 1000n;
  const owed = 1800n;
  const bonus = 500n;
  const targetProd = owed * (10000n + bonus);
  const qTarget = targetProd / 10000n;
  const rTarget = targetProd % 10000n;
  const seized = collFor(qTarget, 2n, 0n, 0n, 0n);
  const fee = feeBundle(C, { base: seized.out });
  const prodK = seized.out * 50n;
  const spot = valueAt(collAmt, 2n, 0n, 0n, 0n);
  const ema = valueAt(collAmt, 2n, 0n, 0n, 0n);
  const enc = point(C, 6n);
  return {
    mode: 4n,
    loanKey: 300n,
    collAmt,
    collBlind: 301n,
    borrowerPk: pkOf(C, 302n),
    principal: 1500n,
    rate_bps: 400n,
    owed,
    maturity_s: 1800000000n,
    lenderPk: pkOf(C, 303n),
    lenderEncX: enc[0],
    lenderEncY: enc[1],
    salt_t: 304n,
    c_dec: 0n,
    l_dec: 0n,
    expo: 0n,
    ltv_bps: 8000n,
    liq_bps: 8000n,
    bonus_bps: bonus,
    keeper_bps: 50n,
    p_spot: 2n,
    p_ema: 2n,
    time_s: 1700000000n,
    nonce: 7n,
    keeperPk: pkOf(C, 305n),
    keeperBlind: 306n,
    extHash: 307n,
    eL: 5n,
    q_spot: spot.q,
    r_spot: spot.r,
    q_ema: ema.q,
    r_ema: ema.r,
    q_target: qTarget,
    r_target: rTarget,
    q_seize: seized.q,
    r_seize: seized.r,
    q_kf: prodK / 10000n,
    r_kf: prodK % 10000n,
    ...fee.inputs,
  };
}

export function feeLaneInput(C) {
  return feeLaneInputs(C, { base: 10000n, bps: 100n, feeMin: 1n, feeMax: 50n });
}

export { feeLaneInputs };
