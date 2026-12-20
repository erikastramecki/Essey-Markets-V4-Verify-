// HEAVY: compiles JS4 and DEP. The check lists the mutant runner uses hold on the merged circuits.
// Red evidence for each check is the mutant run: joinsplit/mutants.mjs and deposit/mutants.mjs.

import assert from "node:assert/strict";
import { join } from "node:path";
import { before, describe, test } from "node:test";
import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { PUBLIC_ORDER as DEP_ORDER } from "../deposit/ref.mjs";
import { CIRCUITS, failure } from "../joinsplit/mutants.run.mjs";
import { BUILD, CIR, compile, signal, witness } from "./kit.mjs";

const OUTPUTS = { js4: ["rootOut", "n0Out", "n1Out", "hOut", "hCtx"], dep: DEP_ORDER };

for (const [name, circuit] of Object.entries(CIRCUITS)) {
  describe(`A08 ${name} checks`, { timeout: 900_000 }, () => {
    let built;
    let checks;

    before(async () => {
      checks = circuit.checks(await loadCrypto());
      built = compile(join(CIR, circuit.main), join(BUILD, `a08-${name}`));
    });

    // Pins: the runner reads public signals as witness[1..n]; that is where circom puts them.
    test(`${name}: witness[1..${circuit.nPublic}] are the public outputs in pool order`, async () => {
      const w = await witness(built, checks[0].input);
      const named = OUTPUTS[name].map((s) => signal(built, w, s));
      assert.deepEqual(w.slice(1, 1 + circuit.nPublic).map(BigInt), named);
      assert.deepEqual(named, checks[0].expect);
    });

    test(`${name}: every check holds on the merged circuit`, async () => {
      const kinds = { fixture: 0, accepted: 0, refused: 0 };
      for (const check of checks) {
        assert.equal(await failure(built, circuit.nPublic, check), null, check.name);
        kinds[check.name.split(":")[0]]++;
      }
      console.log(`A08 ${name} checks`, kinds);
      assert.ok(kinds.fixture > 0 && kinds.refused > 0);
    });
  });
}
