// node circuits/v3/loan_refi/gen-fixtures.mjs > circuits/v3/loan_refi/fixtures.json

import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { fixtureDoc } from "../joinsplit/harness.mjs";
import { OUTPUTS, loanRefiCases } from "./ref.mjs";

const C = await loadCrypto();
process.stdout.write(`${JSON.stringify(fixtureDoc("loan_refi", 15, OUTPUTS, loanRefiCases(C)), null, 2)}\n`);
