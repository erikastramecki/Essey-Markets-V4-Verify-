// Prints the committed fixture file:
//   node circuits/v3/reclaim_coll/gen-fixtures.mjs > circuits/v3/reclaim_coll/fixtures.json

import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { fixtureDoc } from "../joinsplit/harness.mjs";
import { KIND, PUBLIC_ORDER, reclaimCollCases } from "./ref.mjs";

const C = await loadCrypto();
const doc = fixtureDoc("reclaim_coll", KIND, PUBLIC_ORDER, reclaimCollCases(C));
process.stdout.write(`${JSON.stringify(doc, null, 2)}\n`);
