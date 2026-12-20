// Prints the committed fixture file:
//   node circuits/v3/loan_repay/gen-fixtures.mjs > circuits/v3/loan_repay/fixtures.json

import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { fixtureDoc } from "../joinsplit/harness.mjs";
import { KIND, PUBLIC_ORDER, loanRepayCases } from "./ref.mjs";

const C = await loadCrypto();
const doc = fixtureDoc("loan_repay", KIND, PUBLIC_ORDER, loanRepayCases(C));
process.stdout.write(`${JSON.stringify(doc, null, 2)}\n`);
