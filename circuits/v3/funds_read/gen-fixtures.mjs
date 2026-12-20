// Prints the committed fixture file:
//   node circuits/v3/funds_read/gen-fixtures.mjs > circuits/v3/funds_read/fixtures.json

import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { fixtureDoc } from "../joinsplit/harness.mjs";
import { KIND, PUBLIC_ORDER, fundsReadCases } from "./ref.mjs";

const C = await loadCrypto();
const doc = fixtureDoc("funds_read", KIND, PUBLIC_ORDER, fundsReadCases(C));
process.stdout.write(`${JSON.stringify(doc, null, 2)}\n`);
