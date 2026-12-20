// LoanRepay has about 48k constraints, so the dev setup needs the 2^16 ptau of joinsplit/harness.mjs.

import { join } from "node:path";
import { test } from "node:test";
import assert from "node:assert/strict";
import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { proveBig } from "../joinsplit/harness.mjs";
import { PUBLIC_ORDER, loanRepayCase } from "../loan_repay/ref.mjs";
import { BUILD, CIR, compile } from "./kit.mjs";

test(
  "A11 LoanRepay: a dev Groth16 proof verifies with 8 publics in order, and a tampered one does not",
  { timeout: 900_000 },
  async () => {
    const C = await loadCrypto();
    const built = compile(join(CIR, "loan_repay/loan_repay.circom"), join(BUILD, "loan_repay-prove"));
    const c = loanRepayCase(C, { bps: 1n, feeMin: 25n, feeMax: 25n, relayer_fee: 7n });
    const proved = await proveBig(built, c.input);
    assert.equal(proved.ok, true);
    assert.equal(proved.nPublic, 8);
    assert.deepEqual(proved.publicSignals.map(BigInt), c.publics);
    for (let i = 0; i < 8; i++) {
      const tampered = [...c.publics];
      tampered[i] += 1n;
      assert.equal(proved.verifyWith(tampered), false, PUBLIC_ORDER[i]);
    }
  },
);
