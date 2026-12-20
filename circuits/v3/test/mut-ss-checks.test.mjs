// HEAVY: compiles ReclaimColl. The check list the mutant runner uses holds on the merged circuit.
// Red evidence for each check is the mutant run: <circuit>/mutants.mjs.

import assert from "node:assert/strict";
import { join } from "node:path";
import { before, describe, test } from "node:test";
import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { failure } from "../joinsplit/mutants.run.mjs";
import { RECLAIM_COLL } from "../reclaim_coll/mutants.mjs";
import { PUBLIC_ORDER } from "../reclaim_coll/ref.mjs";
import { BUILD, CIR, compile, signal, witness } from "./kit.mjs";

const LISTS = {
  reclaim_coll: {
    circuit: RECLAIM_COLL,
    order: PUBLIC_ORDER,
    kinds: { fixture: 4, accepted: 4, refused: 8 },
  },
};

for (const [name, { circuit, order, kinds }] of Object.entries(LISTS)) {
  describe(`MUT-SS ${name} checks`, { timeout: 900_000 }, () => {
    let built;
    let checks;

    before(async () => {
      checks = circuit.checks(await loadCrypto());
      built = compile(join(CIR, circuit.main), join(BUILD, `mut-ss-${name}`));
    });

    // Pins: the runner reads public signals as witness[1..nPublic]; that is where circom puts them.
    test("witness[1..nPublic] are the public outputs in the reference's order", async () => {
      const w = await witness(built, checks[0].input);
      const named = order.map((s) => signal(built, w, s));
      assert.equal(circuit.nPublic, order.length);
      assert.equal(built.counts.nPublic, order.length);
      assert.deepEqual(w.slice(1, 1 + circuit.nPublic).map(BigInt), named);
      assert.deepEqual(named, checks[0].expect);
    });

    // Pins: a check that is red on the merged circuit would count every mutant as killed.
    test("every check holds on the merged circuit", async () => {
      const seen = { fixture: 0, accepted: 0, refused: 0 };
      for (const check of checks) {
        assert.equal(await failure(built, circuit.nPublic, check), null, check.name);
        seen[check.name.split(":")[0]]++;
      }
      console.log(`MUT-SS ${name} checks`, seen, JSON.stringify(built.counts));
      assert.deepEqual(seen, kinds);
    });
  });
}
