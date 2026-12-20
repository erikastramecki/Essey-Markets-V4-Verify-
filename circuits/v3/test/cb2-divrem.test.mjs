import assert from "node:assert/strict";
import { join } from "node:path";
import { before, describe, test } from "node:test";
import { buildBabyjub, buildPoseidon } from "circomlibjs";
import { DENOM, interestInput } from "../ref/interest.mjs";
import { BUILD, CIR, compile, expectWitnessFail, signal, witness } from "./kit.mjs";

const P = 21888242871839275222246405745257275088548364400416034343698204186575808495617n;
const mod = (x) => ((x % P) + P) % P;
const tag = (s) => BigInt(`0x${Buffer.from(s).toString("hex")}`);

const HONEST = { num: 12_345n, den: 10_000n, q: 1n, r: 2_345n };
const ROUNDED_UP = [
  { ...HONEST, q: 2n, r: P - 7_655n },
  { ...HONEST, q: 10n ** 12n, r: P - (10n ** 16n - 12_345n) },
];
const R_EQUALS_DEN = { num: 6n, den: 3n, q: 1n, r: 3n };

const COLL = 1_000_000_000n;
const OWED = 900_000_000n;
const BONUS_BPS = 500n;
const KEEPER_BPS = 100n;
const FEE_BPS = 100n;

async function liquidation(qTarget) {
  const poseidon = await buildPoseidon();
  const bj = await buildBabyjub();
  const pt = (k) => bj.mulPointEscalar(bj.Base8, k).map((c) => bj.F.toObject(c));
  const [tX, tY] = pt(123_456_789n);
  const [lenderEncX, lenderEncY] = pt(987_654_321n);
  const fee = {
    fee_bps: FEE_BPS,
    fee_min: 0n,
    fee_max: 1n << 63n,
    fee_pk: 777n,
    fee_salt: 4_242n,
    cfg_version: 1n,
  };
  const fee_commit = poseidon.F.toObject(
    poseidon([
      tag("ess3/fee"),
      fee.fee_bps,
      fee.fee_min,
      fee.fee_max,
      fee.fee_pk,
      tX,
      tY,
      fee.fee_salt,
      fee.cfg_version,
    ]),
  );
  const seized = qTarget < COLL ? qTarget : COLL;
  const feeQ = (seized * FEE_BPS) / 10_000n;
  const keeperQ = (seized * KEEPER_BPS) / 10_000n;
  return {
    mode: 4n,
    loanKey: 11n,
    collAmt: COLL,
    collBlind: 22n,
    borrowerPk: 33n,
    principal: 850_000_000n,
    rate_bps: 500n,
    owed: OWED,
    maturity_s: 1_000n,
    lenderPk: 44n,
    lenderEncX,
    lenderEncY,
    salt_t: 55n,
    c_dec: 6n,
    l_dec: 6n,
    expo: 0n,
    ltv_bps: 7_000n,
    liq_bps: 8_000n,
    bonus_bps: BONUS_BPS,
    keeper_bps: KEEPER_BPS,
    p_spot: 1n,
    p_ema: 1n,
    time_s: 2_000n,
    nonce: 7n,
    keeperPk: 66n,
    keeperBlind: 77n,
    extHash: 0n,
    eL: 31_337n,
    q_spot: COLL,
    r_spot: 0n,
    q_ema: COLL,
    r_ema: 0n,
    ...fee,
    tX,
    tY,
    eph: 1_234_567n,
    fee_commit,
    q_target: qTarget,
    r_target: mod(OWED * (10_000n + BONUS_BPS) - qTarget * 10_000n),
    q_seize: qTarget,
    r_seize: 0n,
    base: seized,
    q: feeQ,
    r: seized * FEE_BPS - feeQ * 10_000n,
    q_kf: keeperQ,
    r_kf: seized * KEEPER_BPS - keeperQ * 10_000n,
  };
}

describe("CB-2 divrem must-reject", { timeout: 900_000 }, () => {
  let d64;
  let d80;
  let d96;
  let interest;
  let liq;

  before(() => {
    d64 = compile(join(CIR, "lib/test/divrem64_main.circom"), join(BUILD, "cb2-divrem64"));
    d80 = compile(join(CIR, "lib/test/cb2_divrem80_main.circom"), join(BUILD, "cb2-divrem80"));
    d96 = compile(join(CIR, "lib/test/divrem96_main.circom"), join(BUILD, "cb2-divrem96"));
    interest = compile(join(CIR, "lib/test/interest_main.circom"), join(BUILD, "cb2-interest"));
    liq = compile(join(CIR, "health/health_liq.circom"), join(BUILD, "cb2-health-liq"));
  });

  test("every main accepts its honest control", async () => {
    for (const built of [d64, d80, d96]) {
      const w = await witness(built, HONEST);
      assert.equal(signal(built, w, "ok"), 1n);
    }
    const { input, row } = interestInput(31_536_000n, 10_000n, 1_000n);
    assert.deepEqual([row.q_intr, row.r_intr], [1n, DENOM - 1n]);
    assert.equal(signal(interest, await witness(interest, input), "owed"), 31_536_001n);
    const honest = await liquidation(945_000_000n);
    assert.equal(honest.r_target, 0n);
    assert.equal(COLL - honest.base, 55_000_000n);
    await witness(liq, honest);
  });

  test("DivRem(64) rejects an in-range remainder that breaks num = q*den + r", async () => {
    await expectWitnessFail(d64, { ...HONEST, r: 2_344n });
    await expectWitnessFail(d64, { ...HONEST, q: 2n });
  });

  test("DivRem(64) rejects a quotient at 2^64", async () => {
    const big = 1n << 64n;
    await expectWitnessFail(d64, { num: big, den: 1n, q: big, r: 0n });
  });

  test("DivRem(64) rejects a remainder equal to the denominator", async () => {
    await expectWitnessFail(d64, R_EQUALS_DEN);
  });

  test("DivRem(64) rejects a denominator at 2^64 and at 2^65 - 1", async () => {
    const big = 1n << 64n;
    await expectWitnessFail(d64, { num: big, den: big, q: 1n, r: 0n });
    const den = (1n << 65n) - 1n;
    await expectWitnessFail(d64, { num: den + big - 1n, den, q: 1n, r: big - 1n });
  });

  test("DivRem(96) rejects a rounded-up quotient", async () => {
    for (const bad of ROUNDED_UP) await expectWitnessFail(d96, bad);
  });

  test("DivRem(96) rejects a remainder equal to the denominator", async () => {
    await expectWitnessFail(d96, R_EQUALS_DEN);
  });

  test("DivRem(96) rejects a quotient at 2^96", async () => {
    const big = 1n << 96n;
    await expectWitnessFail(d96, { num: big, den: 1n, q: big, r: 0n });
  });

  test("DivRem(96) rejects a denominator at 2^96 and at 2^97 - 1", async () => {
    const big = 1n << 96n;
    await expectWitnessFail(d96, { num: big, den: big, q: 1n, r: 0n });
    const den = (1n << 97n) - 1n;
    await expectWitnessFail(d96, { num: den + big - 1n, den, q: 1n, r: big - 1n });
  });

  test("Interest rejects a rounded-down interest quotient", async () => {
    const { input } = interestInput(31_536_000n, 10_000n, 1_000n);
    await expectWitnessFail(interest, { ...input, q_intr: 0n, r_intr: 2n * DENOM - 1n });
  });

  test("DivRem(80) rejects a rounded-up quotient", async () => {
    for (const bad of ROUNDED_UP) await expectWitnessFail(d80, bad);
  });

  test("DivRem(80) rejects a quotient at 2^80", async () => {
    const big = 1n << 80n;
    await expectWitnessFail(d80, { num: big, den: 1n, q: big, r: 0n });
  });

  test("DivRem(80) rejects a remainder equal to the denominator", async () => {
    await expectWitnessFail(d80, R_EQUALS_DEN);
  });

  test("DivRem(80) rejects a denominator at 2^80 and at 2^81 - 1", async () => {
    const big = 1n << 80n;
    await expectWitnessFail(d80, { num: big, den: big, q: 1n, r: 0n });
    const den = (1n << 81n) - 1n;
    await expectWitnessFail(d80, { num: den + big - 1n, den, q: 1n, r: big - 1n });
  });

  test("health liquidation rejects an inflated seize target", async () => {
    const over = await liquidation(2_000_000_000n);
    assert.equal(over.r_target, P - 10_550_000_000_000n);
    assert.equal(COLL - over.base, 0n);
    await expectWitnessFail(liq, over);
  });
});
