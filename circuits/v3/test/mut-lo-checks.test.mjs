// HEAVY: compiles LoanOffer (twice: the second copy takes P' as an input). The check list the
// mutant runner uses holds on the merged circuit. Red evidence for each check is the
// mutant run: loan_offer/mutants.mjs.

import assert from "node:assert/strict";
import { cpSync, rmSync } from "node:fs";
import { join } from "node:path";
import { before, describe, test } from "node:test";
import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { failure } from "../joinsplit/mutants.run.mjs";
import { LOAN_OFFER } from "../loan_offer/mutants.mjs";
import { PUBLIC_ORDER } from "../loan_offer/ref.mjs";
import { BUILD, CIR, compile, signal, witness } from "./kit.mjs";

const LISTS = [
  {
    name: "loan_offer",
    list: LOAN_OFFER,
    order: PUBLIC_ORDER,
    kinds: { fixture: 10, accepted: 2, refused: 23, probe: 1, hint: 1, "hint refused": 3 },
  },
];

// Staged as the runner stages a mutant: the hint checks read the source next to the build directory.
function staged(name, list) {
  const dir = join(BUILD, `mut-lo-${name}`);
  rmSync(dir, { recursive: true, force: true });
  for (const source of list.sources) cpSync(join(CIR, source), join(dir, source), { recursive: true });
  return compile(join(dir, list.main), join(dir, "build"));
}

for (const { name, list, order, kinds } of LISTS) {
  describe(`MUT-LO ${name} checks`, { timeout: 900_000 }, () => {
    let built;
    let checks;

    before(async () => {
      checks = list.checks(await loadCrypto());
      built = staged(name, list);
    });

    // Pins: the runner reads public signals as witness[1..n], and the probe's count is what circom reports.
    test("witness[1..n] are the public signals in the reference order", async () => {
      assert.equal(list.nPublic, order.length);
      assert.equal(built.counts.nPublic, list.nPublic);
      const w = await witness(built, checks[0].input);
      const named = order.map((s) => signal(built, w, s));
      assert.deepEqual(w.slice(1, 1 + list.nPublic).map(BigInt), named);
      assert.deepEqual(named, checks[0].expect);
    });

    // Pins: every refused witness is refused by the merged circuit, every accepted one accepted.
    test("every check holds on the merged circuit", async () => {
      const seen = {};
      for (const check of checks) {
        assert.equal(await failure(built, list.nPublic, check), null, check.name);
        const kind = check.name.split(":")[0];
        seen[kind] = (seen[kind] ?? 0) + 1;
      }
      console.log(`MUT-LO ${name} checks`, seen);
      assert.deepEqual(seen, kinds);
    });
  });
}
