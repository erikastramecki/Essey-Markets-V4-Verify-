// Prints the committed fixture file for one circuit:
//   node circuits/v3/joinsplit/gen-fixtures.mjs js4 > circuits/v3/joinsplit/fixtures.json
//   node circuits/v3/joinsplit/gen-fixtures.mjs dep > circuits/v3/deposit/fixtures.json

import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { depCases, PUBLIC_ORDER as DEP_ORDER } from "../deposit/ref.mjs";
import { fixtureDoc } from "./harness.mjs";
import { js4Cases, PUBLIC_ORDER as JS4_ORDER } from "./ref.mjs";

const which = process.argv[2];
if (which !== "js4" && which !== "dep") throw new Error("usage: gen-fixtures.mjs js4|dep");
const C = await loadCrypto();
const doc =
  which === "js4"
    ? fixtureDoc("js4", 10, JS4_ORDER, js4Cases(C))
    : fixtureDoc("deposit", 11, DEP_ORDER, depCases(C));
process.stdout.write(`${JSON.stringify(doc, null, 2)}\n`);
