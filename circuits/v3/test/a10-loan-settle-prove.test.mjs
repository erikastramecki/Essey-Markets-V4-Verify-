import { join } from "node:path";
import { test } from "node:test";
import assert from "node:assert/strict";
import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { MAIN, prove17 } from "../loan_settle/harness.mjs";
import { FLAT, OUTPUTS, loanSettleCase } from "../loan_settle/ref.mjs";
import { BUILD, compile } from "./kit.mjs";

test(
  "A10 LoanSettle: a dev Groth16 proof verifies with 6 publics in order, and a tampered one does not",
  { timeout: 900_000 },
  async () => {
    const C = await loadCrypto();
    const built = compile(MAIN, join(BUILD, "loan_settle_prove"));
    const c = loanSettleCase(C, FLAT);
    const proved = await prove17(built, c.input);
    assert.equal(proved.nPublic, 6);
    assert.deepEqual(proved.publicSignals, c.publics);
    assert.equal(proved.verifyWith(proved.publicSignals), true);
    for (let i = 0; i < OUTPUTS.length; i++) {
      const tampered = [...proved.publicSignals];
      tampered[i] += 1n;
      assert.equal(proved.verifyWith(tampered), false, OUTPUTS[i]);
    }
  },
);
