// Prints the committed fixture file:
//   node circuits/v3/lock_bid/gen-fixtures.mjs > circuits/v3/lock_bid/fixtures.json

import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { fixtureDoc } from "../joinsplit/harness.mjs";
import { PUBLIC_ORDER, VERIFIER_KIND, lockBidFixtures } from "./ref.mjs";

const C = await loadCrypto();
const doc = fixtureDoc("lock_bid", VERIFIER_KIND, PUBLIC_ORDER, lockBidFixtures(C));
process.stdout.write(`${JSON.stringify(doc, null, 2)}\n`);
