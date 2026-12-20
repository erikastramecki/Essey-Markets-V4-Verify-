// HEAVY: compiles FundsRead (kind 31). The check list the mutant runner uses holds on the circuit, and
// witness[1..4] are the four public inputs in Move's order.

import assert from "node:assert/strict";
import { join } from "node:path";
import { before, describe, test } from "node:test";
import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { publicWireUse } from "../funds_read/mutants.checks.mjs";
import { FUNDS_READ } from "../funds_read/mutants.mjs";
import { CASES, PUBLIC_ORDER, fundsReadCase } from "../funds_read/ref.mjs";
import { failure } from "../joinsplit/mutants.run.mjs";
import { BUILD, CIR, compile, signal, witness } from "./kit.mjs";

describe("Z1 FundsRead, kind 31", { timeout: 900_000 }, () => {
  let C;
  let built;

  before(async () => {
    C = await loadCrypto();
    built = compile(join(CIR, FUNDS_READ.main), join(BUILD, "z1-funds-read"));
  });

  test("limits: 4 public inputs and no outputs, each public in a constraint, under 2^17", () => {
    assert.equal(built.counts.publicInputs, 4);
    assert.equal(built.counts.publicOutputs, 0);
    assert.equal(built.counts.nPublic, FUNDS_READ.nPublic);
    assert.deepEqual(publicWireUse(built.r1cs), { nPublic: 4, unused: [] });
    assert.ok(built.counts.total < 2 ** 17, JSON.stringify(built.counts));
    console.log("Z1 FUNDS-READ constraints", JSON.stringify(built.counts));
  });

  test("witness[1..4] are root, fee_commit, bindLo, bindHi", async () => {
    const c = fundsReadCase(C, CASES.funds_exact_floor);
    const w = await witness(built, c.input);
    assert.deepEqual(w.slice(1, 5).map(BigInt), c.publics);
    assert.deepEqual(
      PUBLIC_ORDER.map((p) => signal(built, w, p)),
      c.publics,
    );
  });

  test("every check holds on the circuit", async () => {
    const checks = FUNDS_READ.checks(C);
    for (const check of checks)
      assert.equal(await failure(built, FUNDS_READ.nPublic, check), null, check.name);
  });
});
