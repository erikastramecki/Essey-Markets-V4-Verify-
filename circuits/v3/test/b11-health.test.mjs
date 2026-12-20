import { spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { before, describe, test } from "node:test";
import assert from "node:assert/strict";
import { DOM, R, loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { VALID, fixtureOf, rowsOf, text } from "../health/fixtures/gen-fixtures.mjs";
import { BASE, GRACE_S, HEALTH_VERSION, MODE, collFor, healthCase, hRestOf } from "../health/ref.mjs";
import {
  BUILD,
  CIR,
  compile,
  ensurePtau,
  expectWitnessFail,
  ser,
  verifyProof,
  witness,
  writeText,
} from "./kit.mjs";

const HEALTH = join(CIR, "health/health.circom");
const STORED = join(CIR, "health/fixtures/valid.json");
const SNARKJS = join(CIR, "node_modules/.bin/snarkjs");
const CRASH = 3_500_000_000_000n;
const DUE = BASE.maturity_s + GRACE_S;
const SEIZING = [MODE.LIQUIDATE, MODE.DEFAULT, MODE.FAULT];
const STRANGER_SK = 999n;

const SEIZE_HINTS = ["q_target", "r_target", "q_seize", "r_seize"];
const PAY_HINTS = ["q", "r", "q_kf", "r_kf"];

const bpsOf = (amount, bps) => ({ q: (amount * bps) / 10_000n, r: (amount * bps) % 10_000n });
const revive = (_k, v) => (typeof v === "string" && /^\d+$/.test(v) ? BigInt(v) : v);

function overFor(mode) {
  if (mode === MODE.LIQUIDATE) return { p_spot: CRASH, p_ema: CRASH };
  if (mode === MODE.DEFAULT) return { time_s: DUE };
  if (mode === MODE.TOPUP) return { addAmt: 20_000_000n };
  return {};
}

function snarkjs(...args) {
  const r = spawnSync(SNARKJS, args, { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 });
  assert.equal(r.status, 0, `snarkjs ${args.slice(0, 2).join(" ")}\n${r.stdout}\n${r.stderr}`.slice(-2000));
}

function bumpLastDigit(decimal) {
  const last = Number(decimal.at(-1));
  return `${decimal.slice(0, -1)}${(last + 1) % 10}`;
}

describe("B11 Health fixtures and negatives", { timeout: 900_000 }, () => {
  let built;
  let C;

  const build = (mode, over = {}) => healthCase(C, mode, { ...overFor(mode), ...over });

  async function digests(input) {
    const w = await witness(built, input);
    return { hS: BigInt(w[1]), hA: BigInt(w[2]), hD: BigInt(w[3]) };
  }

  async function accepts(c) {
    const got = await digests(c.input);
    assert.deepEqual(got, { hS: c.hS, hA: c.hA, hD: c.hD });
    return got;
  }

  async function rejects(mode, over = {}, mutate = () => {}) {
    const c = build(mode, over);
    mutate(c.input);
    await expectWitnessFail(built, c.input);
  }

  before(async () => {
    C = await loadCrypto();
    built = compile(HEALTH, join(BUILD, "b11-health"));
  });

  test("stored fixtures: one valid case per mode, equal in the circuit, the reference and circomlibjs", async () => {
    const raw = readFileSync(STORED, "utf8");
    assert.equal(
      `${text(VALID.map((spec) => fixtureOf(C, spec)))}\n`,
      raw,
      "valid.json is stale: run gen-fixtures.mjs",
    );
    const stored = JSON.parse(raw, revive);
    assert.deepEqual([...new Set(stored.map((f) => f.mode))].sort(), Object.values(MODE).sort());
    for (const f of stored) {
      const stated = { hS: f.hS, hA: f.hA, hD: f.hD };
      assert.deepEqual(await digests(f.input), stated, f.name);
      assert.deepEqual({ hS: C.H(f.rows.hS), hA: C.H(f.rows.hA), hD: C.H(f.rows.hD) }, stated, f.name);
      assert.equal(C.H(f.rows.hP), f.rows.hS[8], f.name);

      const paid = f.outs.reduce((sum, o) => sum + o.amount, f.fee);
      const locked =
        f.mode === MODE.OPEN ? 0n : f.input.collAmt + (f.mode === MODE.TOPUP ? f.input.addAmt : 0n);
      assert.equal(paid, locked, `${f.name} conservation`);
      assert.ok(f.input.fee_bps > 0n && f.input.keeper_bps > 0n, f.name);
      const seizes = SEIZING.includes(f.mode);
      assert.equal(f.fee, 0n, `${f.name} fee`);
      assert.equal(f.outs[2].amount > 0n, seizes, `${f.name} keeper`);
    }
    const byName = Object.fromEntries(stored.map((f) => [f.name, f]));
    assert.equal(byName["liquidate-surplus"].outs[1].amount, 7_000_000n);
    assert.equal(byName["liquidate-capped"].outs[1].amount, 0n);
    assert.equal(byName["heartbeat-k1"].input.p_spot, 5_700_000_000_000n);
    assert.equal(byName["heartbeat-k8-at-line"].input.p_spot, 3_600_000_000_000n);
    await rejects(MODE.HEARTBEAT, { ...byName["heartbeat-k8-at-line"].over, owed: 30_600_000_001n });
  });

  test("F-03: a seize, fee or keeper amount computed from the wrong price, base or mode is refused", async () => {
    await rejects(MODE.HEARTBEAT, { p_spot: CRASH }, (i) => {
      i.q_spot = i.q_ema;
      i.r_spot = i.r_ema;
    });
    await rejects(MODE.LIQUIDATE, { p_ema: BASE.p_ema }, (i) => {
      i.q_ema = i.q_spot;
      i.r_ema = i.r_spot;
    });
    await rejects(MODE.DEFAULT, {}, (i) => {
      for (const hint of [...SEIZE_HINTS, ...PAY_HINTS]) i[hint] = 0n;
    });
    await rejects(MODE.FAULT, {}, (i) => {
      for (const hint of PAY_HINTS) i[hint] = 0n;
    });
    await rejects(MODE.FAULT, {}, (i) => {
      const target = bpsOf(i.owed, 10_000n + i.bonus_bps);
      const seized = collFor(target.q, 1n, i.c_dec, i.l_dec, i.expo);
      Object.assign(i, { q_target: target.q, r_target: target.r, q_seize: seized.q, r_seize: seized.r });
    });
    const noBonus = build(MODE.LIQUIDATE, { bonus_bps: 0n }).input;
    await expectWitnessFail(built, { ...noBonus, bonus_bps: BASE.bonus_bps });
    await rejects(MODE.LIQUIDATE, {}, (i) => {
      Object.assign(i, bpsOf(i.collAmt, i.fee_bps));
    });
    await rejects(MODE.LIQUIDATE, {}, (i) => {
      const keeper = bpsOf(i.collAmt, i.keeper_bps);
      Object.assign(i, { q_kf: keeper.q, r_kf: keeper.r });
    });
  });

  test("F-04 F-05: a payout to another lender or borrower key cannot carry the loan's hS", async () => {
    const cases = [
      ...SEIZING.map((mode) => [mode, "lenderSk", 0]),
      ...SEIZING.map((mode) => [mode, "borrowerSk", 1]),
      [MODE.RELEASE, "borrowerSk", 0],
    ];
    for (const [mode, who, slot] of cases) {
      const honest = build(mode);
      const base = await digests(honest.input);
      const forged = build(mode, { [who]: STRANGER_SK });
      assert.notEqual(forged.outNotes[slot], honest.outNotes[slot], `mode ${mode} ${who}`);
      const got = await digests(forged.input);
      assert.equal(got.hA, forged.hA, `mode ${mode} ${who}`);
      assert.notEqual(got.hS, base.hS, `mode ${mode} ${who}`);
    }
  });

  test("F-06 F-07: a swapped commit, another loan's terms or another loan key changes hS", async () => {
    for (const mode of Object.values(MODE)) {
      const honest = build(mode);
      const base = await digests(honest.input);
      const swapped = rowsOf(honest).hS;
      swapped[3] = mode === MODE.OPEN ? honest.termsH : honest.reqH;
      assert.notEqual(base.hS, C.H(swapped), `mode ${mode} swapped commit`);

      const salt = mode === MODE.OPEN ? { salt_req: BASE.salt_req + 1n } : { salt_t: BASE.salt_t + 1n };
      for (const over of [salt, { loanKey: BASE.loanKey + 1n }]) {
        const got = await digests(build(mode, over).input);
        assert.notEqual(got.hS, base.hS, `mode ${mode} ${Object.keys(over)}`);
      }
    }
  });

  test("F-08 F-09: no hint overpays the keeper or moves the fee, and a fee floor no longer reaches a seizure", async () => {
    for (const mode of [MODE.DEFAULT, MODE.FAULT]) {
      await rejects(mode, {}, (i) => {
        i.q_kf += 1n;
        i.r_kf -= 10_000n;
      });
    }
    for (const mode of SEIZING) {
      await rejects(mode, {}, (i) => {
        i.q -= 1n;
        i.r += 10_000n;
      });
    }
    const floored = { bonus_bps: 10_000n, feeBps: 500n, feeMin: 10_000_000n };
    const full = build(MODE.FAULT, { ...floored, keeper_bps: 9_500n });
    assert.deepEqual(
      full.outs.map((o) => o.amount),
      [5_000_000n, 0n, 95_000_000n],
    );
    await accepts(full);
    await rejects(MODE.FAULT, { ...floored, keeper_bps: 9_501n });
  });

  test("F-11: the lender and borrower output blinds follow collBlind and nonce, never the prover", async () => {
    const honest = build(MODE.LIQUIDATE);
    await accepts(honest);
    for (const slot of [0, 1]) {
      const blind = C.H([DOM.BLIND, BASE.collBlind, BigInt(slot), BASE.nonce]);
      const out = honest.outs[slot];
      assert.equal(out.blind, blind);
      assert.equal(honest.outNotes[slot], C.H([out.amount, out.pk, blind]));
    }
    const other = build(MODE.LIQUIDATE, { keeperBlind: 9_999n, eph: 12n, eL: 13n });
    await accepts(other);
    assert.deepEqual(other.outNotes.slice(0, 2), honest.outNotes.slice(0, 2));
    assert.notEqual(other.outNotes[2], honest.outNotes[2]);
    const next = build(MODE.LIQUIDATE, { nonce: BASE.nonce + 1n });
    await accepts(next);
    assert.notEqual(next.outNotes[0], honest.outNotes[0]);
    assert.notEqual(next.outNotes[1], honest.outNotes[1]);
  });

  test("F-12: the fee ciphertext and the fee note blind use one secret under the committed treasury key", async () => {
    const honest = build(MODE.FAULT);
    const base = await accepts(honest);
    const { T, feePk } = honest.lane;
    const E = C.mul(C.Base8, BASE.eph);
    const S = C.mul(T.point, BASE.eph);
    const note = C.H([0n, feePk, C.H([DOM.FBLIND, S[0]])]);
    const ct = C.add(0n, C.H([DOM.FBLIND, S[0], 1n]));
    assert.equal(base.hD, C.H([E[0], E[1], ct, 0n, 1n, 0n, ...honest.dummies]));
    assert.equal(
      base.hA,
      C.H([BASE.p_spot, BASE.p_ema, BASE.expo, ...honest.outNotes, note, HEALTH_VERSION]),
    );

    const got = await accepts(build(MODE.FAULT, { eph: 13n }));
    assert.notEqual(got.hD, base.hD);
    assert.notEqual(got.hA, base.hA);
    assert.equal(got.hS, base.hS);

    const foreign = C.mul(C.Base8, 10n);
    const swap = (i) => {
      i.tX = foreign[0];
      i.tY = foreign[1];
    };
    await rejects(MODE.FAULT, {}, swap);
    const rebound = { ...honest.input };
    swap(rebound);
    rebound.fee_commit = C.H([
      DOM.FEE,
      rebound.fee_bps,
      rebound.fee_min,
      rebound.fee_max,
      rebound.fee_pk,
      rebound.tX,
      rebound.tY,
      rebound.fee_salt,
      rebound.cfg_version,
    ]);
    const moved = await digests(rebound);
    assert.notEqual(moved.hS, base.hS);
    assert.notEqual(moved.hD, base.hD);
  });

  test("rates are ranged in the field, and LIQUIDATE compares the EMA value with the liquidation line", async () => {
    for (const rate of ["ltv_bps", "liq_bps", "bonus_bps", "keeper_bps"]) {
      await rejects(MODE.RELEASE, { [rate]: R - 1n });
    }
    // 40,000 USDC of collateral at EMA: over the 70% LTV line, under the 85% liquidation line.
    await rejects(MODE.LIQUIDATE, { p_spot: CRASH, p_ema: 4_000_000_000_000n });
  });

  test("a lender point outside the subgroup is refused in TOPUP only", async () => {
    const lowOrder = (i) => {
      i.lenderEncX = 0n;
      i.lenderEncY = R - 1n;
    };
    const beat = build(MODE.HEARTBEAT);
    lowOrder(beat.input);
    const got = await digests(beat.input);
    assert.equal(got.hA, beat.hA);
    assert.equal(got.hD, beat.hD);
    await rejects(MODE.TOPUP, {}, (i) => {
      lowOrder(i);
      i.hRest = hRestOf(C, { ...i, encX: i.lenderEncX, encY: i.lenderEncY });
    });
  });

  test("F-19 Groth16: a dev proof verifies with 3 public signals, and one changed digit does not", async () => {
    const at = (name) => join(built.dir, name);
    snarkjs("groth16", "setup", built.r1cs, await ensurePtau(16), at("setup_0000.zkey"));
    snarkjs(
      "zkey",
      "contribute",
      at("setup_0000.zkey"),
      at("final.zkey"),
      "--name=local-dev",
      "-e=essey-v3-testnet-dev",
    );
    snarkjs("zkey", "export", "verificationkey", at("final.zkey"), at("verification_key.json"));
    assert.equal(JSON.parse(readFileSync(at("verification_key.json"), "utf8")).nPublic, 3);

    const c = build(MODE.LIQUIDATE);
    writeText(at("prove-input.json"), JSON.stringify(ser(c.input)));
    snarkjs(
      "groth16",
      "fullprove",
      at("prove-input.json"),
      built.wasm,
      at("final.zkey"),
      at("proof.json"),
      at("public.json"),
    );
    const publics = JSON.parse(readFileSync(at("public.json"), "utf8"));
    assert.deepEqual(publics.map(BigInt), [c.hS, c.hA, c.hD]);
    assert.equal(verifyProof(at("verification_key.json"), at("public.json"), at("proof.json")), true);

    const proof = JSON.parse(readFileSync(at("proof.json"), "utf8"));
    const edits = [
      (p) => (p.pi_a[0] = bumpLastDigit(p.pi_a[0])),
      (p) => (p.pi_b[0][1] = bumpLastDigit(p.pi_b[0][1])),
      (p) => (p.pi_c[1] = bumpLastDigit(p.pi_c[1])),
    ];
    for (const [n, edit] of edits.entries()) {
      const bad = structuredClone(proof);
      edit(bad);
      writeText(at(`proof-bad-${n}.json`), JSON.stringify(bad));
      assert.equal(
        verifyProof(at("verification_key.json"), at("public.json"), at(`proof-bad-${n}.json`)),
        false,
      );
    }
    for (const slot of [0, 1, 2]) {
      const rows = [...publics];
      rows[slot] = bumpLastDigit(rows[slot]);
      writeText(at("public-bad.json"), JSON.stringify(rows));
      assert.equal(verifyProof(at("verification_key.json"), at("public-bad.json"), at("proof.json")), false);
    }
  });
});
