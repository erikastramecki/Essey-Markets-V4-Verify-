// Writes the committed fixture file circuits/v3/sale_settle/fixtures.json from ref.mjs:
//   node circuits/v3/sale_settle/gen-fixtures.mjs

import { writeFileSync } from "node:fs";
import { loadCrypto, ser } from "../../../scripts/v3/spikes/crypto.mjs";
import { OUTPUTS, PUBLICS, saleCases } from "./ref.mjs";

const C = await loadCrypto();
const doc = {
  circuit: "sale_settle",
  verifier_kind: 2,
  public_order: PUBLICS,
  output_order: OUTPUTS,
  cases: saleCases(C),
};
writeFileSync(new URL("./fixtures.json", import.meta.url), `${JSON.stringify(ser(doc), null, 2)}\n`);
