// Compiles every SP-03 main, including the twelve circuits this PR does not own,
// and checks the spike witness still satisfies. ItemClaim's counts are diffed
// against spikes/v3/SP-03/summary.json. This does not rewrite that file.

import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";
import assert from "node:assert/strict";
import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { inputsFor } from "../../../scripts/v3/spikes/inputs.mjs";
import { BUILD, CIR, REPO, compile, witness } from "./kit.mjs";

const CIRCUITS = [
  { id: "item_claim", file: "item_claim/item_claim.circom" },
  { id: "fee_lane", file: "fee_lane/fee_lane.circom" },
  { id: "deposit", file: "deposit/deposit.circom" },
  { id: "reclaim", file: "reclaim/reclaim.circom" },
  { id: "health_liq", file: "health/health_liq.circom" },
  { id: "coll_lock", file: "coll_lock/coll_lock.circom" },
  { id: "lock_bid", file: "lock_bid/lock_bid.circom" },
  { id: "js4", file: "joinsplit/js4.circom" },
  { id: "loan_offer", file: "loan_offer/loan_offer.circom" },
  { id: "loan_repay", file: "loan_repay/loan_repay.circom" },
  { id: "sale_settle", file: "sale_settle/sale_settle.circom" },
  { id: "loan_settle", file: "loan_settle/loan_settle.circom" },
  { id: "loan_refi", file: "loan_refi/loan_refi.circom" },
];

test("thirteen circuits compile and the spike witnesses still pass", { timeout: 900_000 }, async () => {
  const summary = JSON.parse(readFileSync(join(REPO, "spikes/v3/SP-03/summary.json"), "utf8"));
  const previous = new Map(summary.circuits.map((row) => [row.id, row]));
  const C = await loadCrypto();
  const rows = [];
  const errors = [];
  for (const spec of CIRCUITS) {
    try {
      const built = compile(join(CIR, spec.file), join(BUILD, "skeletons", spec.id));
      await witness(built, inputsFor(spec.id, C));
      const prev = previous.get(spec.id);
      const delta = {
        nonLinear: built.counts.nonLinear - prev.constraints.nonLinear,
        linear: built.counts.linear - prev.constraints.linear,
        total: built.counts.total - prev.constraints.total,
        nPublic: built.counts.nPublic - prev.constraints.nPublicDeclared,
      };
      rows.push({ id: spec.id, counts: built.counts, delta, nPublicOk: built.counts.nPublic <= 8 });
      console.log(`${spec.id} total ${built.counts.total} delta ${delta.total} public ${built.counts.nPublic}`);
      assert.ok(built.counts.nPublic <= 8, `${spec.id} public ${built.counts.nPublic}`);
      assert.ok(built.counts.total <= 2 ** 17, `${spec.id} constraints ${built.counts.total}`);
    } catch (err) {
      errors.push(`${spec.id}: ${String(err?.message ?? err).slice(0, 1500)}`);
      console.error(errors.at(-1));
    }
  }
  writeFileSync(join(BUILD, "skeleton-counts.json"), JSON.stringify(rows, null, 2));
  assert.deepEqual(errors, []);
  const item = rows.find((row) => row.id === "item_claim");
  assert.ok(item, "item_claim row missing");
  console.log("item_claim delta vs SP-03", item.delta);
});
