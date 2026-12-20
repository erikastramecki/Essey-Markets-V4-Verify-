import { readFileSync } from "node:fs";
import { join } from "node:path";
import { before, describe, test } from "node:test";
import assert from "node:assert/strict";
import { DOM, loadCrypto, point } from "../../../scripts/v3/spikes/crypto.mjs";
import { BASE, GRACE_S, MODE, healthCase, hRestOf } from "../health/ref.mjs";
import { BUILD, CIR, compile, expectWitnessFail, signal, witness } from "./kit.mjs";

const HEALTH = join(CIR, "health/health.circom");
const U64 = 2n ** 64n;
const CRASH = 3_500_000_000_000n;
const UNDERWATER = { p_spot: CRASH, p_ema: CRASH };
const DUE = BASE.maturity_s + GRACE_S;
const SEIZING = [MODE.LIQUIDATE, MODE.DEFAULT, MODE.FAULT];
const KEEPING = [MODE.OPEN, MODE.HEARTBEAT, MODE.TOPUP, MODE.RELEASE];
const FLAT = { feeBps: 1n, feeMin: 100_000n, feeMax: 100_000n };
const maxOwed = (bonus) => (U64 * 10_000n - 1n) / (10_000n + bonus);

const REQ_ONLY = ["max_rate_bps", "term_ms", "salt_req"];
const TERMS_ONLY = [
  "rate_bps",
  "owed",
  "maturity_s",
  "lenderPk",
  "lenderEncX",
  "lenderEncY",
  "salt_t",
  "hRest",
];
// Z1 D18: only TOPUP opens hRest, so elsewhere the four fields under it and the enc point bind nothing.
const HIDDEN = ["principal", "rate_bps", "lenderEncX", "lenderEncY", "salt_t"];
const UNUSED_ADD = ["addAmt", "addBlind", "eL"];
const FREE = {
  1: [...TERMS_ONLY, ...UNUSED_ADD],
  2: [...REQ_ONLY, ...HIDDEN, ...UNUSED_ADD],
  3: [...REQ_ONLY],
  4: [...REQ_ONLY, ...HIDDEN, "padPk1", "padBlind1", ...UNUSED_ADD],
  5: [...REQ_ONLY, ...HIDDEN, "padPk1", "padBlind1", ...UNUSED_ADD],
  6: [...REQ_ONLY, ...HIDDEN, ...UNUSED_ADD],
  7: [...REQ_ONLY, ...HIDDEN, "padPk1", "padBlind1", ...UNUSED_ADD],
};

function overFor(mode) {
  if (mode === MODE.LIQUIDATE) return UNDERWATER;
  if (mode === MODE.DEFAULT) return { time_s: DUE };
  if (mode === MODE.TOPUP) return { addAmt: 20_000_000n };
  return {};
}

describe("B10 Health", { timeout: 900_000 }, () => {
  let built;
  let C;

  const build = (mode, over = {}) => healthCase(C, mode, { ...overFor(mode), ...over });
  const rehide = (i) => {
    i.hRest = hRestOf(C, { ...i, encX: i.lenderEncX, encY: i.lenderEncY });
  };

  async function digests(input) {
    const w = await witness(built, input);
    return { hS: BigInt(w[1]), hA: BigInt(w[2]), hD: BigInt(w[3]), w };
  }

  async function accepts(mode, over = {}, mutate = () => {}) {
    const c = build(mode, over);
    mutate(c.input);
    const got = await digests(c.input);
    assert.equal(got.hS, c.hS, "hS");
    assert.equal(got.hA, c.hA, "hA");
    assert.equal(got.hD, c.hD, "hD");
    return { ...c, ...got };
  }

  async function rejects(mode, over = {}, mutate = () => {}) {
    const c = build(mode, over);
    mutate(c.input);
    await expectWitnessFail(built, c.input);
  }

  before(async () => {
    C = await loadCrypto();
    built = compile(HEALTH, join(BUILD, "health"));
  });

  test("three public outputs, under 2^17 constraints, Poseidon arity at most 16", async () => {
    const src = readFileSync(HEALTH, "utf8");
    const arities = [...src.matchAll(/Poseidon\((\d+)\)/g)].map((m) => Number(m[1]));
    assert.ok(
      arities.every((n) => n <= 16),
      `arities ${arities}`,
    );
    assert.equal(built.counts.publicInputs, 0);
    assert.equal(built.counts.publicOutputs, 3);
    assert.ok(built.counts.nPublic <= 8);
    assert.ok(built.counts.total < 2 ** 17, `constraints ${built.counts.total}`);
    console.log("B10 constraints", built.counts);
    const c = build(MODE.LIQUIDATE);
    const got = await digests(c.input);
    assert.equal(signal(built, got.w, "hS"), got.hS);
    assert.equal(signal(built, got.w, "hA"), got.hA);
    assert.equal(signal(built, got.w, "hD"), got.hD);
  });

  test("OPEN accepts up to the LTV line and writes no output", async () => {
    const c = await accepts(MODE.OPEN);
    assert.deepEqual(
      c.outs.map((o) => o.amount),
      [0n, 0n, 0n],
    );
    assert.equal(c.outNotes[0], C.H([0n, 0n, 0n]));
    assert.equal(c.fee, 0n);
    await accepts(MODE.OPEN, { principal: 42_000_000_000n });
    await rejects(MODE.OPEN, { principal: 42_000_000_001n });
    await rejects(MODE.OPEN, { principal: 0n });
    await accepts(MODE.HEARTBEAT, { principal: 0n });
  });

  test("OPEN opens the request commit, and every other mode the terms commit", async () => {
    const open = build(MODE.OPEN);
    assert.equal(open.commitIn, open.reqH);
    assert.equal(signal(built, (await digests(open.input)).w, "commitIn"), open.reqH);
    for (const mode of Object.values(MODE).filter((m) => m !== MODE.OPEN)) {
      const c = build(mode);
      assert.equal(signal(built, (await digests(c.input)).w, "commitIn"), c.termsH, `mode ${mode}`);
    }
  });

  test("HEARTBEAT re-locks the full amount while healthy and before maturity plus grace", async () => {
    const c = await accepts(MODE.HEARTBEAT);
    assert.equal(c.outs[0].amount, BASE.collAmt);
    assert.equal(c.outs[0].pk, c.lock.lockPk);
    assert.equal(c.fee, 0n);
    assert.deepEqual([c.delivery.lEx, c.delivery.lEy, c.delivery.lCt], [0n, 1n, 0n]);
    await rejects(MODE.HEARTBEAT, { p_spot: CRASH });
    await accepts(MODE.HEARTBEAT, { p_ema: CRASH });
    const edge = { owed: 34_000_000_000n, p_spot: 4_000_000_000_000n };
    await accepts(MODE.HEARTBEAT, edge);
    await rejects(MODE.HEARTBEAT, { ...edge, p_spot: edge.p_spot - 1n });
    await accepts(MODE.HEARTBEAT, { time_s: DUE });
    await rejects(MODE.HEARTBEAT, { time_s: DUE + 1n });
  });

  test("TOPUP adds a note under the same lock and delivers the new amount to the lender", async () => {
    const c = await accepts(MODE.TOPUP);
    assert.equal(c.outs[0].amount, 120_000_000n);
    assert.equal(c.outs[0].pk, c.lock.lockPk);
    assert.notEqual(c.delivery.lEx, 0n);
    const S = C.mul(point(C, BASE.lenderEncSk).point, BASE.eL);
    assert.equal(C.add(c.outs[0].amount, C.H([S[0], 2n])), c.delivery.lCt);
    await rejects(MODE.TOPUP, {}, (i) => {
      i.addCommit += 1n;
    });
    await rejects(MODE.TOPUP, {}, (i) => {
      i.addAmt += 1n;
    });
    const foreign = C.H([DOM.LOCK_COLL, BASE.loanKey + 1n, c.input.borrowerPk, 0n]);
    await rejects(MODE.TOPUP, {}, (i) => {
      i.addCommit = C.H([i.addAmt, foreign, i.addBlind]);
    });
    await rejects(MODE.TOPUP, { collAmt: U64 - 1n, addAmt: 10n });
    await rejects(MODE.TOPUP, {}, (i) => {
      i.eL = 0n;
    });
    const other = await accepts(MODE.HEARTBEAT, { addCommit: 99n });
    assert.notEqual(other.hS, build(MODE.HEARTBEAT).hS);
  });

  test("LIQUIDATE needs the loan under the line at spot and at EMA", async () => {
    const c = await accepts(MODE.LIQUIDATE);
    assert.equal(c.seize, 93_000_000n);
    assert.deepEqual(
      c.outs.map((o) => o.amount),
      [92_070_000n, 7_000_000n, 930_000n],
    );
    assert.equal(c.fee, 0n);
    assert.equal(c.outs[0].amount + c.outs[1].amount + c.outs[2].amount, BASE.collAmt);
    assert.deepEqual(
      c.outs.map((o) => o.pk),
      [c.input.lenderPk, c.input.borrowerPk, c.input.keeperPk],
    );
    assert.deepEqual([c.delivery.lEx, c.delivery.lEy, c.delivery.lCt], [0n, 1n, 0n]);
    await rejects(MODE.LIQUIDATE, { p_spot: BASE.p_spot, p_ema: BASE.p_ema });
    await rejects(MODE.LIQUIDATE, { p_spot: CRASH, p_ema: BASE.p_ema });
    await rejects(MODE.LIQUIDATE, { p_spot: BASE.p_spot, p_ema: CRASH });
    const edge = { owed: 34_000_000_000n, p_spot: 4_000_000_000_000n, p_ema: 4_000_000_000_000n };
    await rejects(MODE.LIQUIDATE, edge);
    await accepts(MODE.LIQUIDATE, { ...edge, p_spot: edge.p_spot - 1n, p_ema: edge.p_ema - 1n });
  });

  test("the seize is capped at the collateral, and no hint can move it", async () => {
    const deep = await accepts(MODE.LIQUIDATE, { p_spot: 1_000_000_000_000n, p_ema: 1_000_000_000_000n });
    assert.ok(deep.seizeR > BASE.collAmt);
    assert.equal(deep.seize, BASE.collAmt);
    assert.equal(deep.outs[1].amount, 0n);
    for (const hint of [
      "q_seize",
      "q_target",
      "q_kf",
      "q_spot",
      "q_ema",
      "q",
      "r_seize",
      "r_target",
      "r_kf",
      "r_spot",
      "r_ema",
      "r",
    ]) {
      await rejects(MODE.LIQUIDATE, {}, (i) => {
        i[hint] += 1n;
      });
    }
    await rejects(MODE.LIQUIDATE, {}, (i) => {
      i.q_seize += 1n;
      i.r_seize -= i.p_spot;
    });
    await rejects(MODE.LIQUIDATE, {}, (i) => {
      i.q_kf += 1n;
      i.r_kf -= 10_000n;
    });
    await rejects(MODE.LIQUIDATE, {}, (i) => {
      i.q_target -= 1n;
      i.r_target += 10_000n;
    });
  });

  test("DEFAULT opens at maturity plus grace with no price condition", async () => {
    const c = await accepts(MODE.DEFAULT);
    assert.equal(c.seize, 54_250_000n);
    assert.equal(c.outs[1].amount, BASE.collAmt - c.seize);
    await rejects(MODE.DEFAULT, { time_s: DUE - 1n });
    await accepts(MODE.DEFAULT, { time_s: DUE + 1n });
    await accepts(MODE.LIQUIDATE, { time_s: 0n });
  });

  test("RELEASE returns everything to the borrower and binds no live price", async () => {
    const c = await accepts(MODE.RELEASE, { p_spot: 0n, p_ema: 0n });
    assert.equal(c.outs[0].amount, BASE.collAmt);
    assert.equal(c.outs[0].pk, c.input.borrowerPk);
    assert.equal(c.fee, 0n);
    await accepts(MODE.RELEASE, { time_s: 0n });
  });

  test("FAULT seizes all available collateral with no price check", async () => {
    const c = await accepts(MODE.FAULT);
    assert.equal(c.seize, BASE.collAmt);
    assert.deepEqual(
      c.outs.map((o) => o.amount),
      [99_000_000n, 0n, 1_000_000n],
    );
    assert.equal(c.fee, 0n);
    await accepts(MODE.FAULT, { p_spot: 0n, p_ema: 0n });
  });

  test("Z1 D7: every mode pays fee 0 under any config, and fee plus keeper still fits the bonus", async () => {
    for (const mode of SEIZING) {
      const flat = await accepts(mode, FLAT);
      assert.equal(flat.fee, 0n);
      assert.ok(flat.seize > 10n * FLAT.feeMin, `mode ${mode}: a seize-based lane would charge`);
      const off = await accepts(mode, { feeBps: 0n });
      assert.deepEqual(flat.outNotes, off.outNotes);
      assert.equal(flat.outs[2].amount, (flat.seize * flat.input.keeper_bps) / 10_000n);
      await accepts(mode, { feeBps: 1_000n, bonus_bps: 1_100n, feeMin: 77_777n, feeMax: 77_777n });
      await rejects(mode, { feeBps: 1_001n, bonus_bps: 1_101n });
      await accepts(mode, { feeBps: 400n });
      await rejects(mode, { feeBps: 401n });
    }
    await accepts(MODE.FAULT, { feeBps: 1n, feeMin: 77_777n, collAmt: 777_769n });
    await accepts(MODE.HEARTBEAT, { feeBps: 401n });
    for (const mode of KEEPING) {
      const c = await accepts(mode, { feeBps: 1_000n, feeMin: 5n });
      assert.equal(c.fee, 0n);
    }
  });

  test("Z1 D7: a seize-based fee witness has no witness, and q and r are 0", async () => {
    for (const mode of SEIZING) {
      const c = build(mode, FLAT);
      const lane = (c.seize * FLAT.feeBps) / 10_000n;
      await rejects(mode, FLAT, (i) => {
        i.q = lane;
        i.r = (c.seize * FLAT.feeBps) % 10_000n;
      });
    }
  });

  test("Z1 D18: outside TOPUP the hidden terms fields take garbage; TOPUP opens hRest", async () => {
    const garbage = { principal: 1n, rate_bps: 9_999n, lenderEncSk: 77n, salt_t: 5n };
    for (const mode of [MODE.HEARTBEAT, MODE.LIQUIDATE, MODE.DEFAULT, MODE.RELEASE, MODE.FAULT]) {
      const honest = build(mode);
      const blind = await accepts(mode, { ...garbage, hRest: honest.input.hRest });
      assert.deepEqual([blind.hS, blind.hA, blind.hD], [honest.hS, honest.hA, honest.hD], `mode ${mode}`);
    }
    await accepts(MODE.TOPUP);
    for (const field of ["principal", "rate_bps", "salt_t", "lenderEncY"]) {
      await rejects(MODE.TOPUP, {}, (i) => {
        i[field] += 1n;
      });
    }
    await rejects(MODE.TOPUP, {}, (i) => {
      i.hRest += 1n;
    });
    const moved = build(MODE.TOPUP, { principal: BASE.principal + 1n });
    assert.notEqual(moved.input.hRest, build(MODE.TOPUP).input.hRest);
    assert.notEqual(moved.hS, build(MODE.TOPUP).hS);
  });

  test("Z1 UNIFORM-SHAPE: outside a seizure out1 and out2 are zero notes under the prover's pad keys", async () => {
    const zero = C.H([0n, 0n, 0n]);
    for (const mode of KEEPING) {
      const c = await accepts(mode);
      assert.equal(c.outNotes[1], C.H([0n, c.input.padPk1, c.input.padBlind1]), `mode ${mode}`);
      assert.equal(c.outNotes[2], C.H([0n, c.input.keeperPk, c.input.keeperBlind]), `mode ${mode}`);
      assert.equal(c.outNotes.slice(1).includes(zero), false, `mode ${mode}`);
      const other = await accepts(mode, { padSk1: 900n, padBlind1: 901n, keeperSk: 902n, keeperBlind: 903n });
      assert.notEqual(other.hA, c.hA, `mode ${mode}`);
      assert.notEqual(other.outNotes[1], c.outNotes[1]);
      assert.notEqual(other.outNotes[2], c.outNotes[2]);
    }
    for (const mode of SEIZING) {
      const c = await accepts(mode);
      assert.deepEqual(
        c.outs.map((o) => o.pk),
        [c.input.lenderPk, c.input.borrowerPk, c.input.keeperPk],
      );
      assert.equal(c.outNotes.includes(zero), false, `mode ${mode}`);
    }
  });

  test("Z1 UNIFORM-SHAPE: two dummy nullifiers fold into hD and move with their seeds", async () => {
    for (const mode of Object.values(MODE)) {
      const c = await accepts(mode);
      assert.deepEqual(c.dummies, [C.H([DOM.DUMMY, BASE.dummySeed0]), C.H([DOM.DUMMY, BASE.dummySeed1])]);
      for (const seed of ["dummySeed0", "dummySeed1"]) {
        const other = await accepts(mode, { [seed]: BASE[seed] + 1n });
        assert.notEqual(other.hD, c.hD, `${seed} mode ${mode}`);
        assert.deepEqual([other.hS, other.hA], [c.hS, c.hA]);
      }
    }
  });

  test("the mode is one of 1..7", async () => {
    await rejects(MODE.HEARTBEAT, {}, (i) => {
      i.mode = 0n;
    });
    await rejects(MODE.HEARTBEAT, {}, (i) => {
      i.mode = 8n;
    });
  });

  test("rates above 10000, decimals above 18 and amounts of 2^64 or more are refused", async () => {
    for (const rate of ["ltv_bps", "liq_bps", "bonus_bps", "keeper_bps"]) {
      await accepts(MODE.RELEASE, { [rate]: 10_000n });
      await rejects(MODE.RELEASE, { [rate]: 10_001n });
    }
    for (const amount of [
      "principal",
      "owed",
      "nonce",
      "time_s",
      "maturity_s",
      "addAmt",
      "p_spot",
      "p_ema",
      "collAmt",
    ]) {
      await accepts(MODE.RELEASE, { [amount]: U64 - 1n });
      await rejects(MODE.RELEASE, { [amount]: U64 });
    }
    for (const dec of ["c_dec", "l_dec", "expo"]) {
      await accepts(MODE.RELEASE, { [dec]: 18n });
      await rejects(MODE.RELEASE, { [dec]: 19n });
    }
  });

  test("the lender point is on the curve in TOPUP and free in every other mode", async () => {
    await rejects(MODE.TOPUP, {}, (i) => {
      i.lenderEncX += 1n;
      rehide(i);
    });
    for (const mode of [MODE.OPEN, MODE.HEARTBEAT, MODE.RELEASE, MODE.LIQUIDATE]) {
      await accepts(mode, {}, (i) => {
        i.lenderEncX += 1n;
      });
    }
  });

  test("bound fuzz: 18 decimals, exponent 18, u64 amounts and prices", async () => {
    const max = U64 - 1n;
    const wide = { c_dec: 18n, l_dec: 18n, expo: 18n, collAmt: max, p_spot: max, p_ema: max };
    await accepts(MODE.HEARTBEAT, { ...wide, owed: 1n });
    await accepts(MODE.RELEASE, wide);
    await accepts(MODE.FAULT, wide);
    await accepts(MODE.LIQUIDATE, {
      c_dec: 18n,
      l_dec: 0n,
      expo: 18n,
      collAmt: max,
      p_spot: 1n,
      p_ema: 1n,
      owed: 2n ** 62n,
    });
    await accepts(MODE.LIQUIDATE, {
      c_dec: 0n,
      l_dec: 18n,
      expo: 0n,
      collAmt: 1n,
      p_spot: 1n,
      p_ema: 1n,
      owed: 2n ** 62n,
    });
    await accepts(MODE.OPEN, {
      c_dec: 0n,
      l_dec: 18n,
      expo: 0n,
      collAmt: max,
      p_spot: max,
      p_ema: max,
      principal: max,
      ltv_bps: 10_000n,
    });
  });

  test("a priced seize target fits 64 bits: owed at the bound is accepted, one above has no witness", async () => {
    assert.equal(maxOwed(500n), 17_568_327_689_247_192_015n);
    assert.equal(maxOwed(1_500n), 16_040_647_020_617_001_405n);
    for (const bonus_bps of [500n, 1_500n]) {
      const owed = maxOwed(bonus_bps);
      for (const mode of [MODE.DEFAULT, MODE.LIQUIDATE]) {
        const top = await accepts(mode, { bonus_bps, owed });
        assert.equal(top.input.q_target, U64 - 1n, `mode ${mode} bonus ${bonus_bps}`);
        const over = build(mode, { bonus_bps, owed: owed + 1n });
        assert.equal(over.input.q_target, U64, `mode ${mode} bonus ${bonus_bps}`);
        // lib/value.circom:195-196 range-checks CollFor's value to 64 bits (wired at health.circom:312).
        const refusal = await expectWitnessFail(built, over.input);
        assert.match(refusal, /CollFor_\d+ line: 196\b/, `mode ${mode} bonus ${bonus_bps}`);
      }
    }
    const flat = await accepts(MODE.DEFAULT, { bonus_bps: 0n, keeper_bps: 0n, feeBps: 0n, owed: U64 - 1n });
    assert.equal(flat.input.q_target, U64 - 1n);
  });

  test("every input is bound to a digest or a constraint, except the listed don't-cares", async () => {
    for (const mode of Object.values(MODE)) {
      const base = build(mode);
      const free = [];
      for (const key of Object.keys(base.input)) {
        const input = { ...base.input, [key]: base.input[key] + 1n };
        let got = null;
        try {
          got = await digests(input);
        } catch (err) {
          assert.match(String(err?.message ?? err), /assert failed/i, `${key} mode ${mode}`);
        }
        if (got && got.hS === base.hS && got.hA === base.hA && got.hD === base.hD) free.push(key);
      }
      assert.deepEqual(free.sort(), [...FREE[mode]].sort(), `mode ${mode}`);
    }
  });
});
