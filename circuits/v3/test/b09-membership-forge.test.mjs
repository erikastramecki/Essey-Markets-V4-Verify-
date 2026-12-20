import assert from "node:assert/strict";
import { join } from "node:path";
import { describe, test } from "node:test";
import { ACCEPTED, REFUSED, forged } from "../membership/mutants.cases.mjs";
import { membershipInput } from "../membership/tools/common.mjs";
import { BUILD, CIR, compile, expectWitnessFail, witness } from "./kit.mjs";

// mutants.mjs points these at a mutated copy; a test that turns red there is that mutant's kill.
const SOURCE = process.env.B09_CIRCUIT ?? join(CIR, "membership/membership.circom");
const OUT = process.env.B09_OUT ?? join(BUILD, "b09-membership");

let built;
const circuit = () => built ?? assert.fail("the circuit did not compile");

describe("membership K2 (B09)", () => {
  test("compiles: membership.circom", () => {
    built = compile(SOURCE, OUT);
  });

  test("lanes: seven public inputs", () => {
    assert.equal(circuit().counts.publicInputs, 7);
  });

  for (const [name, opts] of Object.entries(ACCEPTED)) {
    test(`accepted: ${name}`, async () => {
      const { input } = await membershipInput(opts);
      const w = await witness(circuit(), input);
      assert.equal(w[0], 1n);
    });
  }

  for (const [name, attempt] of Object.entries(REFUSED)) {
    test(`refused: ${name}`, async () => {
      await expectWitnessFail(circuit(), await forged(attempt));
    });
  }
});
