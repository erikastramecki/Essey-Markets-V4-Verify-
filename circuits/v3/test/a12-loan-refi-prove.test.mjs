import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";
import assert from "node:assert/strict";
import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { MAIN } from "../loan_refi/harness.mjs";
import { OUTPUTS, loanRefiCase } from "../loan_refi/ref.mjs";
import { prove17 } from "../loan_settle/harness.mjs";
import { FLAT } from "../loan_settle/ref.mjs";
import { BUILD, compile } from "./kit.mjs";

test(
  "A12 LoanRefi: a dev Groth16 proof verifies with 7 publics in order, and a tampered one does not",
  { timeout: 900_000 },
  async () => {
    const C = await loadCrypto();
    const built = compile(MAIN, join(BUILD, "loan_refi_prove"));
    console.log("A12 r1cs sha256", createHash("sha256").update(readFileSync(built.r1cs)).digest("hex"));
    const c = loanRefiCase(C, FLAT);
    const proved = await prove17(built, c.input);
    assert.equal(proved.nPublic, 7);
    assert.deepEqual(proved.publicSignals, c.publics);
    assert.equal(proved.verifyWith(proved.publicSignals), true);
    for (let i = 0; i < OUTPUTS.length; i++) {
      const tampered = [...proved.publicSignals];
      tampered[i] += 1n;
      assert.equal(proved.verifyWith(tampered), false, OUTPUTS[i]);
    }
  },
);
