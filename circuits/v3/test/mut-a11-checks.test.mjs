// HEAVY: compiles LoanRepay. The check list the mutant runner uses holds on the merged circuit.
// Red evidence for each check is the mutant run: loan_repay/mutants.mjs.

import assert from "node:assert/strict";
import { join } from "node:path";
import { before, describe, test } from "node:test";
import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { failure } from "../joinsplit/mutants.run.mjs";
import { LOAN_REPAY } from "../loan_repay/mutants.mjs";
import { PUBLIC_ORDER } from "../loan_repay/ref.mjs";
import { BUILD, CIR, compile, signal, witness } from "./kit.mjs";

describe("MUT-A11 loan_repay checks", { timeout: 900_000 }, () => {
  let built;
  let checks;

  before(async () => {
    checks = LOAN_REPAY.checks(await loadCrypto());
    built = compile(join(CIR, LOAN_REPAY.main), join(BUILD, "mut-a11-loan-repay"));
  });

  // Pins: the runner reads public signals as witness[1..8], and the probe's count is what circom reports.
  test("witness[1..8] are the 8 public signals in pool order", async () => {
    assert.equal(built.counts.nPublic, LOAN_REPAY.nPublic);
    const w = await witness(built, checks[0].input);
    const named = PUBLIC_ORDER.map((s) => signal(built, w, s));
    assert.deepEqual(w.slice(1, 1 + LOAN_REPAY.nPublic).map(BigInt), named);
    assert.deepEqual(named, checks[0].expect);
  });

  // Pins: every refused witness is refused by the merged circuit, every accepted one accepted.
  test("every check holds on the merged circuit", async () => {
    const kinds = { fixture: 0, accepted: 0, refused: 0, probe: 0 };
    for (const check of checks) {
      assert.equal(await failure(built, LOAN_REPAY.nPublic, check), null, check.name);
      kinds[check.name.split(":")[0]]++;
    }
    console.log("MUT-A11 loan_repay checks", kinds);
    assert.deepEqual(kinds, { fixture: 5, accepted: 3, refused: 13, probe: 1 });
  });
});
