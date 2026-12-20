import { join } from "node:path";
import { before, describe, test } from "node:test";
import assert from "node:assert/strict";
import { loadCrypto, valueAt } from "../../../scripts/v3/spikes/crypto.mjs";
import { BASE, GRACE_S, MODE, healthCase } from "../health/ref.mjs";
import { BUILD, CIR, compile, expectWitnessFail, witness } from "./kit.mjs";

const HEALTH = join(CIR, "health/health.circom");
const CRASH = 3_500_000_000_000n;
const DEEPER = 3_400_000_000_000n;
const DUE = BASE.maturity_s + GRACE_S;
const TOPUP = { addAmt: 20_000_000n };

describe("TB10 Health audit round 2 gaps", { timeout: 900_000 }, () => {
  let built;
  let C;

  async function accepts(mode, over) {
    const c = healthCase(C, mode, over);
    const w = await witness(built, c.input);
    assert.equal(BigInt(w[1]), c.hS, "hS");
    assert.equal(BigInt(w[2]), c.hA, "hA");
    assert.equal(BigInt(w[3]), c.hD, "hD");
    return c;
  }

  // Every hint follows p_ema; only p_spot and its ValueAt hints are the real spot.
  function seizedAtEma(mode, over) {
    const c = healthCase(C, mode, { ...over, p_spot: over.p_ema });
    const spot = valueAt(BASE.collAmt, over.p_spot, BASE.c_dec, BASE.l_dec, BASE.expo);
    return { ...c.input, p_spot: over.p_spot, q_spot: spot.q, r_spot: spot.r };
  }

  before(async () => {
    C = await loadCrypto();
    built = compile(HEALTH, join(BUILD, "tb10-health"));
  });

  test("LIQUIDATE accepts spot and EMA both under the line and seizes at the spot price", async () => {
    const low = await accepts(MODE.LIQUIDATE, { p_spot: CRASH, p_ema: DEEPER });
    assert.equal(low.seize, 93_000_000n);
    assert.deepEqual(
      low.outs.map((o) => o.amount),
      [92_070_000n, 7_000_000n, 930_000n],
    );
    const high = await accepts(MODE.LIQUIDATE, { p_spot: DEEPER, p_ema: CRASH });
    assert.equal(high.seize, 95_735_294n);
    assert.equal(high.outs[1].amount, BASE.collAmt - 95_735_294n);
  });

  test("DEFAULT accepts a spot price away from the EMA and seizes at the spot price", async () => {
    const over = { time_s: DUE, p_spot: 5_000_000_000_000n, p_ema: 7_000_000_000_000n };
    const c = await accepts(MODE.DEFAULT, over);
    assert.equal(c.seize, 65_100_000n);
    assert.equal(c.outs[1].amount, BASE.collAmt - 65_100_000n);
    const flipped = await accepts(MODE.DEFAULT, { ...over, p_spot: over.p_ema, p_ema: over.p_spot });
    assert.equal(flipped.seize, 46_500_000n);
  });

  test("LIQUIDATE refuses a seize priced at the EMA", async () => {
    const input = seizedAtEma(MODE.LIQUIDATE, { p_spot: CRASH, p_ema: DEEPER });
    assert.equal(input.q_seize, 95_735_294n);
    await expectWitnessFail(built, input);
  });

  test("DEFAULT refuses a seize priced at the EMA", async () => {
    const over = { time_s: DUE, p_spot: 5_000_000_000_000n, p_ema: 7_000_000_000_000n };
    const input = seizedAtEma(MODE.DEFAULT, over);
    assert.equal(input.q_seize, 46_500_000n);
    await expectWitnessFail(built, input);
  });

  test("TOPUP accepts a loan under the liquidation line", async () => {
    const c = await accepts(MODE.TOPUP, { ...TOPUP, p_spot: CRASH, p_ema: CRASH });
    assert.equal(c.outs[0].amount, 120_000_000n);
    assert.equal(c.outs[0].pk, c.lock.lockPk);
    await accepts(MODE.TOPUP, { ...TOPUP, p_spot: CRASH });
  });

  test("TOPUP accepts a loan past maturity plus grace", async () => {
    const c = await accepts(MODE.TOPUP, { ...TOPUP, time_s: DUE + 1n });
    assert.equal(c.outs[0].amount, 120_000_000n);
    assert.equal(c.outs[0].pk, c.lock.lockPk);
  });
});
