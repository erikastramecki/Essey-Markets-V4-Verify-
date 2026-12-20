// node circuits/v4/loan_action/gen-v3-negs.mjs <out dir>
// Witness inputs for the deployed V3 sale_settle and reclaim circuits (no V3 change). `*.v4lock.json` opens a V4 lock
// and must be refused at the circuit's root line; `*.control.json` holds the same opening as a V3 Lock5 leaf and must
// be accepted, so the refusal is the leaf format and nothing else.

import { mkdirSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { loadCrypto, pkOf } from "../../../scripts/v3/spikes/crypto.mjs";
import { reclaimInput, treeWith } from "../../v3/reclaim/reclaim-ref.mjs";
import { DEFAULT_BID, saleInput } from "../../v3/sale_settle/ref.mjs";
import { lockV4, v4LockField } from "./ref.mjs";

export const V3_REFUSAL_LINES = { sale_settle: ["SaleSettle", 83], reclaim: ["Reclaim", 84] };

async function underV4Lock(C, control, opening) {
  const tree = treeWith(C, (await lockV4(opening)).lock);
  return { ...control, root: tree.root, lockIndex: tree.lockIndex, lockPath: tree.lockPath };
}

export async function v3Negatives() {
  const C = await loadCrypto();
  const field = await v4LockField(1_234_567n, 2n);
  const sale = saleInput(C, { roomField: field });
  const bid = { field, ownerPk: pkOf(C, DEFAULT_BID.sk), ...DEFAULT_BID };
  const reclaim = reclaimInput(C, { field });
  const own = {
    field,
    ownerPk: pkOf(C, reclaim.ownerSk),
    ns: reclaim.ns,
    amount: reclaim.amount,
    b: reclaim.b,
    unlockS: reclaim.unlock_s,
  };
  return {
    C,
    sale_settle: { control: sale, v4lock: await underV4Lock(C, sale, bid) },
    reclaim: { control: reclaim, v4lock: await underV4Lock(C, reclaim, own) },
  };
}

const asText = (v) => (Array.isArray(v) ? v.map(asText) : v.toString());

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const outDir = resolve(process.argv[2] ?? "inputs-v3");
  mkdirSync(outDir, { recursive: true });
  const all = await v3Negatives();
  for (const circuit of Object.keys(V3_REFUSAL_LINES))
    for (const [kind, input] of Object.entries(all[circuit])) {
      const doc = Object.fromEntries(Object.entries(input).map(([k, v]) => [k, asText(v)]));
      writeFileSync(join(outDir, `${circuit}.${kind}.json`), `${JSON.stringify(doc, null, 2)}\n`);
      console.log(`${circuit}.${kind}.json signals=${Object.keys(input).length}`);
    }
}
