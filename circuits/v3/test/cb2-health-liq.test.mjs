import { readFileSync } from "node:fs";
import { join } from "node:path";
import { before, describe, test } from "node:test";
import assert from "node:assert/strict";
import { DOM, loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { BUILD, CIR, compile, expectWitnessFail, witness } from "./kit.mjs";

const SOURCE = join(CIR, "health/health_liq.circom");
const COLL = 1_000_000_000n;
const OWED = 900_000_000n;
const SEIZED = 945_000_000n;

function bpsOf(amount, bps) {
  return { q: (amount * bps) / 10_000n, r: (amount * bps) % 10_000n };
}

function honestInput(C) {
  const treasury = C.mul(C.Base8, 123_456_789n);
  const lenderEnc = C.mul(C.Base8, 987_654_321n);
  const fee = {
    fee_bps: 100n,
    fee_min: 0n,
    fee_max: 1n << 63n,
    fee_pk: 777n,
    fee_salt: 4242n,
    cfg_version: 1n,
  };
  const feeDiv = bpsOf(SEIZED, fee.fee_bps);
  const keeperDiv = bpsOf(SEIZED, 100n);
  return {
    mode: 4n,
    loanKey: 11n,
    collAmt: COLL,
    collBlind: 22n,
    borrowerPk: 33n,
    principal: 850_000_000n,
    rate_bps: 500n,
    owed: OWED,
    maturity_s: 1000n,
    lenderPk: 44n,
    lenderEncX: lenderEnc[0],
    lenderEncY: lenderEnc[1],
    salt_t: 55n,
    c_dec: 6n,
    l_dec: 6n,
    expo: 0n,
    ltv_bps: 7000n,
    liq_bps: 8000n,
    bonus_bps: 500n,
    keeper_bps: 100n,
    p_spot: 1n,
    p_ema: 1n,
    time_s: 2000n,
    nonce: 7n,
    keeperPk: 66n,
    keeperBlind: 77n,
    extHash: 0n,
    eL: 31_337n,
    q_spot: COLL,
    r_spot: 0n,
    q_ema: COLL,
    r_ema: 0n,
    q_target: SEIZED,
    r_target: 0n,
    q_seize: SEIZED,
    r_seize: 0n,
    q_kf: keeperDiv.q,
    r_kf: keeperDiv.r,
    base: SEIZED,
    ...fee,
    tX: treasury[0],
    tY: treasury[1],
    eph: 1_234_567n,
    q: feeDiv.q,
    r: feeDiv.r,
    fee_commit: C.H([
      DOM.FEE,
      fee.fee_bps,
      fee.fee_min,
      fee.fee_max,
      fee.fee_pk,
      treasury[0],
      treasury[1],
      fee.fee_salt,
      fee.cfg_version,
    ]),
  };
}

function withKeeper(input, keeperBps) {
  const div = bpsOf(SEIZED, keeperBps);
  return { ...input, keeper_bps: keeperBps, q_kf: div.q, r_kf: div.r };
}

function withFeeBase(input, base) {
  const div = bpsOf(base, input.fee_bps);
  return { ...input, base, q: div.q, r: div.r };
}

function lineOf(constraint) {
  const hits = readFileSync(SOURCE, "utf8")
    .split("\n")
    .flatMap((text, i) => (text.trim() === constraint ? [i + 1] : []));
  assert.equal(hits.length, 1, `${constraint} occurs ${hits.length} times in health_liq.circom`);
  return hits[0];
}

describe("CB-2 health liquidation must-reject", { timeout: 900_000 }, () => {
  let liq;
  let honest;

  // A reject only counts when the named constraint is the one that fired: a bad
  // witness that trips an unrelated range check would pass on every mutant.
  async function rejectedBy(input, constraint) {
    const message = await expectWitnessFail(liq, input);
    // The kit reuses one calculator per wasm and its error buffer keeps earlier
    // failures, so only the last reported line belongs to this witness.
    const fired = [...message.matchAll(/Error in template (\w+?)_\d+ line: (\d+)/g)].at(-1);
    assert.ok(fired, message.slice(-400));
    assert.deepEqual([fired[1], Number(fired[2])], ["HealthLiq", lineOf(constraint)], message.slice(-400));
  }

  before(async () => {
    liq = compile(SOURCE, join(BUILD, "cb2-health-liq"));
    honest = honestInput(await loadCrypto());
  });

  test("health liquidation accepts the honest split", async () => {
    assert.equal(honest.base - honest.q - honest.q_kf, 926_100_000n);
    await witness(liq, honest);
  });

  test("health liquidation rejects a zero fee base that skips the protocol fee", async () => {
    const noFee = withFeeBase(honest, 0n);
    assert.equal(noFee.q, 0n);
    await rejectedBy(noFee, "base === seized.out;");
  });

  test("health liquidation rejects a fee base above the seized amount", async () => {
    const wholeCollateral = withFeeBase(honest, COLL);
    assert.equal(wholeCollateral.q, 10_000_000n);
    await rejectedBy(wholeCollateral, "base === seized.out;");
  });

  test("health liquidation rejects fee plus keeper one bps above the bonus", async () => {
    const atBonus = withKeeper(honest, 400n);
    assert.equal(atBonus.fee_bps + atBonus.keeper_bps, atBonus.bonus_bps);
    await witness(liq, atBonus);
    await rejectedBy(withKeeper(honest, 401n), "leSum.out === 1;");
  });

  test("health liquidation rejects a keeper share that takes the lender's share", async () => {
    const lenderShare = withKeeper(honest, 9000n);
    assert.equal(lenderShare.q_kf, 850_500_000n);
    await rejectedBy(lenderShare, "leSum.out === 1;");
  });

  test("health liquidation rejects a loan that is healthy at spot", async () => {
    const seizedAtSpot = SEIZED / 2n;
    const healthyAtSpot = {
      ...withFeeBase(honest, seizedAtSpot),
      p_spot: 2n,
      q_spot: COLL * 2n,
      r_spot: 0n,
      q_seize: seizedAtSpot,
      r_seize: 0n,
      q_kf: bpsOf(seizedAtSpot, honest.keeper_bps).q,
      r_kf: bpsOf(seizedAtSpot, honest.keeper_bps).r,
    };
    assert.ok(healthyAtSpot.q_spot * healthyAtSpot.liq_bps >= OWED * 10_000n);
    await rejectedBy(healthyAtSpot, "overS.over === 1;");
  });

  test("health liquidation rejects a loan that is healthy at ema", async () => {
    const healthyAtEma = { ...honest, p_ema: 2n, q_ema: COLL * 2n, r_ema: 0n };
    assert.ok(healthyAtEma.q_ema * healthyAtEma.liq_bps >= OWED * 10_000n);
    await rejectedBy(healthyAtEma, "overE.over === 1;");
  });
});
