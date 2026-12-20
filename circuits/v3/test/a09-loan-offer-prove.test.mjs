import { join } from "node:path";
import { test } from "node:test";
import assert from "node:assert/strict";
import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { proveBig } from "../joinsplit/harness.mjs";
import { loanOfferCase } from "../loan_offer/ref.mjs";
import { BUILD, CIR, compile } from "./kit.mjs";

test(
  "A09 LoanOffer: a local dev Groth16 proof verifies with 7 publics in order, and a swapped lock, hCtx or root does not",
  { timeout: 900_000 },
  async () => {
    const C = await loadCrypto();
    const built = compile(join(CIR, "loan_offer/loan_offer.circom"), join(BUILD, "a09-loan-offer-prove"));
    const c = loanOfferCase(C, { cAmt: 393n, relayer_fee: 7n });
    const proved = await proveBig(built, c.input);
    assert.equal(proved.ok, true);
    assert.equal(proved.nPublic, 7);
    assert.deepEqual(proved.publicSignals.map(BigInt), c.publics);
    const other = loanOfferCase(C, { cAmt: 400n, relayer_fee: 0n, round: 1n });
    for (const i of [0, 3, 4]) {
      const swapped = [...c.publics];
      swapped[i] = other.publics[i] === c.publics[i] ? c.publics[i] + 1n : other.publics[i];
      assert.equal(proved.verifyWith(swapped), false, `public ${i}`);
    }
  },
);
