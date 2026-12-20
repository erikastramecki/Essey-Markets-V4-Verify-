// node circuits/v3/loan_settle/gen-fixtures.mjs > circuits/v3/loan_settle/fixtures.json

import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { fixtureDoc } from "../joinsplit/harness.mjs";
import { OUTPUTS, loanSettleCases } from "./ref.mjs";

const C = await loadCrypto();
process.stdout.write(
  `${JSON.stringify(fixtureDoc("loan_settle", 13, OUTPUTS, loanSettleCases(C)), null, 2)}\n`,
);
