import assert from "node:assert/strict";
import { join } from "node:path";
import { before, describe, test } from "node:test";
import { R, loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { BASE, GRACE_S, MODE, collFor, healthCase } from "../health/ref.mjs";
import { BUILD, CIR, compile, expectWitnessFail, witness } from "./kit.mjs";

const DEN = 10_000n;
const CRASH = 3_500_000_000_000n;
const OVER = {
  LIQUIDATE: { p_spot: CRASH, p_ema: CRASH },
  DEFAULT: { time_s: BASE.maturity_s + GRACE_S },
  TOPUP: { addAmt: 20_000_000n },
};
const ALL = Object.keys(MODE);
const PRICED = ["LIQUIDATE", "DEFAULT"];
const SEIZING = [...PRICED, "FAULT"];
const PAYING = ALL.filter((m) => m !== "OPEN");

const mod = (x) => ((x % R) + R) % R;
const min = (a, b) => (a < b ? a : b);
const isPriced = (i) => i.mode === MODE.LIQUIDATE || i.mode === MODE.DEFAULT;

// The seize and keeper hints follow the moved target, so the division at
// health.circom:314 is the only constraint the witness breaks. The fee lane's base is 0 (Z1 D7).
function retarget(honest, by) {
  const i = { ...honest, q_target: honest.q_target + by, r_target: mod(honest.r_target - by * DEN) };
  const s = collFor(i.q_target, isPriced(i) ? i.p_spot : 1n, i.c_dec, i.l_dec, i.expo);
  i.q_seize = s.q;
  i.r_seize = s.r;
  if (!isPriced(i)) return i;
  const kept = min(s.q, i.collAmt) * i.keeper_bps;
  return { ...i, q_kf: kept / DEN, r_kf: kept % DEN };
}

const refee = (honest, by) => ({ ...honest, q: honest.q + by, r: mod(honest.r - by * DEN) });
const rekeeper = (honest, by) => ({ ...honest, q_kf: honest.q_kf + by, r_kf: mod(honest.r_kf - by * DEN) });

// A mode is listed only where the bad witness exists: a quotient of 0 cannot be
// lowered, and OPEN pays out0 = -q_kf, which the note's u64 range refuses (health.circom:378-380).
// The fee quotient is 0 in every mode, so it is only raised.
const DIVISIONS = [
  {
    name: "seize target DivRem(80), health.circom:314",
    move: retarget,
    hint: "r_target",
    bits: 80n,
    step: (i) => (isPriced(i) ? 1_000_000_000n : 1n),
    up: ALL,
    down: PRICED,
  },
  {
    name: "fee lane DivRem(64), fee_lane.circom:64",
    move: refee,
    hint: "r",
    bits: 64n,
    step: () => 1n,
    up: ALL,
    down: [],
  },
  {
    name: "keeper fee DivRem(64), health.circom:351",
    move: rekeeper,
    hint: "r_kf",
    bits: 64n,
    step: () => 1n,
    up: PAYING,
    down: SEIZING,
  },
];

describe("Health holds its own division remainders", { timeout: 900_000 }, () => {
  let built;
  let C;

  const honest = (mode) => healthCase(C, MODE[mode], OVER[mode]);

  before(async () => {
    C = await loadCrypto();
    built = compile(join(CIR, "health/health.circom"), join(BUILD, "hdiv-health"));
  });

  test("every mode accepts its honest witness", async () => {
    for (const mode of ALL) {
      const c = honest(mode);
      const w = await witness(built, c.input);
      assert.equal(BigInt(w[1]), c.hS, mode);
    }
  });

  for (const div of DIVISIONS) {
    for (const mode of div.up) {
      test(`${div.name}: ${mode} refuses a raised quotient with a wrapped remainder`, async () => {
        const { input } = honest(mode);
        const bad = div.move(input, div.step(input));
        assert.ok(bad[div.hint] >= 2n ** div.bits);
        await expectWitnessFail(built, bad);
      });
    }
    for (const mode of div.down) {
      test(`${div.name}: ${mode} refuses a lowered quotient with a remainder of den or more`, async () => {
        const { input } = honest(mode);
        const bad = div.move(input, -div.step(input));
        assert.ok(bad[div.hint] >= DEN && bad[div.hint] < 2n ** div.bits);
        await expectWitnessFail(built, bad);
      });
    }
  }
});
