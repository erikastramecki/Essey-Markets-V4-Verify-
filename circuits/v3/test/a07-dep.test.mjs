import { join } from "node:path";
import { before, describe, test } from "node:test";
import assert from "node:assert/strict";
import { DOM, R, feeBundle, loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { DEP_FEES, DEP_SPECS, PUBLIC_ORDER, depCase, depCases } from "../deposit/ref.mjs";
import {
  compileMutant,
  domainReturn,
  fixtureDoc,
  loadFixtures,
  poolSource,
  poseidonArities,
  proveBig,
} from "../joinsplit/harness.mjs";
import { BUILD, CIR, compile, expectWitnessFail, signal, witness } from "./kit.mjs";

const DEP = join(CIR, "deposit/deposit.circom");
const FIXTURES = join(CIR, "deposit/fixtures.json");
const U64 = 1n << 64n;
const WIDE = 1_000_000_000n;

describe("A07 DEP", { timeout: 900_000 }, () => {
  let C;
  let built;
  let cases;

  const publicsOf = (b, w) => PUBLIC_ORDER.map((name) => signal(b, w, name));

  before(async () => {
    C = await loadCrypto();
    cases = depCases(C);
    built = compile(DEP, join(BUILD, "a07-dep"));
  });

  test("dep_public_len_le_8: 3 publics, under 2^17 constraints, Poseidon arity <= 16", () => {
    console.log("A07 DEP constraints", built.counts);
    assert.equal(built.counts.publicInputs, 0);
    assert.equal(built.counts.publicOutputs, 3);
    assert.ok(built.counts.nPublic <= 8);
    assert.ok(built.counts.total < 2 ** 17, `constraints ${built.counts.total}`);
    const arities = poseidonArities(DEP);
    console.log(
      "A07 DEP Poseidon arities",
      [...new Set(arities)].sort((a, b) => a - b),
    );
    assert.ok(arities.length > 0 && arities.every((n) => n <= 16));
    assert.equal(DOM.DEP, domainReturn("DOM_DEP"));
  });

  test("the committed fixtures are what the reference produces", () => {
    assert.deepEqual(loadFixtures(FIXTURES), fixtureDoc("deposit", 11, PUBLIC_ORDER, cases));
    assert.deepEqual(Object.keys(cases), Object.keys(DEP_FEES));
    for (const [name, fee] of Object.entries(DEP_FEES)) assert.equal(cases[name].fee, fee, name);
  });

  test("every fixture satisfies the circuit and yields the reference publics", async () => {
    for (const [name, c] of Object.entries(cases)) {
      const w = await witness(built, c.input);
      assert.deepEqual(publicsOf(built, w), c.publics, name);
    }
  });

  test("dep_fold_matches_move: pool.move folds the same rows in the same order", () => {
    const pool = poolSource();
    const expected = [
      "poseidon_bn254(&vector[ domains::dom_dep(), value, base, fee_commit, eph_x, eph_y, fee_ct, cfg_version, ])",
      "h_ctx_dep(value as u256, dep_fee_base(false, value), commit, eph_x, eph_y, fee_ct, version)",
      "h_ctx_dep(value as u256, dep_fee_base(true, value), commit, eph_x, eph_y, fee_ct, version)",
      "if (is_faucet) 0 else (value as u256)",
      "pack(&vector[note, fee_note, h_ctx])",
    ];
    for (const line of expected) assert.ok(pool.includes(line), `pool.move no longer has: ${line}`);
    for (const c of [cases.deposit_bps100, cases.faucet_bps100_base0]) {
      const m = c.move;
      assert.equal(m.base, m.is_faucet ? 0n : m.value);
      assert.equal(
        C.H([DOM.DEP, m.value, m.base, m.fee_commit, m.eph_x, m.eph_y, m.fee_ct, m.cfg_version]),
        c.publics[2],
      );
    }
  });

  test("dep_note_value_minus_fee", async () => {
    const c = cases.deposit_bps100;
    const { value, pk, blind } = c.input;
    assert.equal(c.fee, 10_000n);
    assert.equal(c.publics[0], C.H([value - c.fee, pk, blind]));
    assert.notEqual(c.publics[0], C.H([value, pk, blind]));

    const short = depCase(C, {
      value: 0n,
      pk,
      blind,
      base: 100n,
      fee: { bps: 100n, feeMin: 0n, feeMax: WIDE },
    });
    assert.equal(short.fee, 1n);
    await expectWitnessFail(built, short.input);
  });

  test("dep_fee_zero_note_present, dep_fee_bps_100_correct, dep_fee_clamp_min_max, 10% cap", async () => {
    assert.equal(cases.deposit_fee0.fee, 0n);
    assert.notEqual(cases.deposit_fee0.publics[1], 0n);
    assert.equal(cases.deposit_fee0.publics[0], C.H([1_000_000n, 31n, 32n]));
    assert.equal(cases.deposit_cap_bps1000.fee, cases.deposit_cap_bps1000.input.value / 10n);
    assert.equal(cases.deposit_clamp_min.fee, 50_000n);
    assert.equal(cases.deposit_clamp_max.fee, 300n);
    for (const name of ["deposit_fee0", "deposit_bps100", "deposit_clamp_min", "deposit_clamp_max"]) {
      const c = cases[name];
      const f = feeBundle(C, {
        base: c.input.base,
        bps: c.input.fee_bps,
        feeMin: c.input.fee_min,
        feeMax: c.input.fee_max,
      });
      assert.equal(c.publics[1], f.fee_note, name);
    }
    const base = DEP_SPECS.deposit_bps100;
    await expectWitnessFail(
      built,
      depCase(C, { ...base, fee: { bps: 1001n, feeMin: 0n, feeMax: WIDE } }).input,
    );
    await expectWitnessFail(
      built,
      depCase(C, { ...base, fee: { bps: 100n, feeMin: 100_001n, feeMax: WIDE } }).input,
    );
    const i = cases.deposit_bps100.input;
    await expectWitnessFail(built, { ...i, q: i.q - 1n, r: i.r + 10_000n });
  });

  test("the faucet base is 0: a 1% config takes nothing, and hCtx says which base was used", async () => {
    const faucet = cases.faucet_bps100_base0;
    const paid = cases.deposit_bps100;
    assert.equal(faucet.input.fee_bps, 100n);
    assert.equal(faucet.fee, 0n);
    assert.equal(faucet.publics[0], C.H([faucet.input.value, faucet.input.pk, faucet.input.blind]));
    assert.equal(faucet.input.fee_commit, paid.input.fee_commit);
    assert.notEqual(faucet.publics[2], paid.publics[2]);
  });

  test("dep_fee_wrong_commit_fails", async () => {
    const c = cases.deposit_bps100;
    await expectWitnessFail(built, { ...c.input, fee_commit: c.input.fee_commit + 1n });
    const free = feeBundle(C, { base: c.input.value, bps: 0n, feeMin: 0n, feeMax: WIDE });
    assert.notEqual(free.fee_commit, c.input.fee_commit);
    await expectWitnessFail(built, { ...c.input, ...free.inputs, fee_commit: c.input.fee_commit });
    await expectWitnessFail(built, { ...c.input, tX: c.input.tX + 1n });
  });

  test("dep_amount_2pow64_fails", async () => {
    const max = cases.deposit_u64_max;
    assert.equal(max.input.value, U64 - 1n);
    await expectWitnessFail(built, { ...max.input, value: U64 });

    // value = 2^64 with a fee of 1 leaves a 64-bit note amount, so only the value range objects.
    const over = depCase(C, {
      value: U64,
      pk: 31n,
      blind: 32n,
      base: 100n,
      fee: { bps: 100n, feeMin: 0n, feeMax: WIDE },
    });
    assert.equal(U64 - over.fee, U64 - 1n);
    await expectWitnessFail(built, over.input);
    const mutant = compileMutant(DEP, "value-range", [
      ["    component vR = Range(64);\n    vR.in <== value;\n", ""],
    ]);
    const w = await witness(mutant, over.input);
    assert.equal(signal(mutant, w, "note"), over.publics[0]);
  });

  test("dep_value_mismatch_fails and dep_honest_verifies", async () => {
    const c = cases.deposit_bps100;
    const proved = await proveBig(built, c.input);
    assert.equal(proved.ok, true);
    assert.equal(proved.nPublic, 3);
    assert.deepEqual(proved.publicSignals.map(BigInt), c.publics);

    const m = c.move;
    const ctxFor = (value, base) =>
      C.H([DOM.DEP, value, base, m.fee_commit, m.eph_x, m.eph_y, m.fee_ct, m.cfg_version]);
    assert.equal(ctxFor(m.value, m.base), c.publics[2]);
    const [note, feeNote] = c.publics;
    assert.equal(proved.verifyWith([note, feeNote, ctxFor(m.value + 1n, m.base)]), false);
    assert.equal(proved.verifyWith([note, feeNote, ctxFor(m.value - 1n, m.base)]), false);
    assert.equal(proved.verifyWith([note, feeNote, ctxFor(m.value, 0n)]), false);
    assert.equal(proved.verifyWith([feeNote, note, c.publics[2]]), false);
    for (let k = 0; k < 3; k++) {
      const bumped = [...c.publics];
      bumped[k] = (bumped[k] + 1n) % R;
      assert.equal(proved.verifyWith(bumped), false, `public ${PUBLIC_ORDER[k]}`);
    }

    const other = await witness(built, { ...c.input, value: c.input.value + 1n });
    assert.notEqual(signal(built, other, "hCtx"), c.publics[2]);
  });
});
