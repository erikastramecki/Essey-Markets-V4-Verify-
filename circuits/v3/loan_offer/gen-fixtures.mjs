// node circuits/v3/loan_offer/gen-fixtures.mjs > circuits/v3/loan_offer/fixtures.json

import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { fixtureDoc } from "../joinsplit/harness.mjs";
import { PUBLIC_ORDER, VERIFIER_KIND, loanOfferFixtures } from "./ref.mjs";

const C = await loadCrypto();
const doc = fixtureDoc("loan_offer", VERIFIER_KIND, PUBLIC_ORDER, loanOfferFixtures(C));
process.stdout.write(`${JSON.stringify(doc, null, 2)}\n`);
