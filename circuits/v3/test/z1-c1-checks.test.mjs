// HEAVY: compiles Z1 LoanSettle and LoanRefiSettle. The check lists the mutant runner uses hold on the merged
// circuits, and witness[1..n] are the publics in the freeze order. Red evidence for each check is the mutant run.

import assert from "node:assert/strict";
import { cpSync, rmSync } from "node:fs";
import { join } from "node:path";
import { before, describe, test } from "node:test";
import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { failure } from "../joinsplit/mutants.run.mjs";
import { LOAN_REFI } from "../loan_refi/mutants.mjs";
import { OUTPUTS as REFI_OUTPUTS } from "../loan_refi/ref.mjs";
import { LOAN_SETTLE } from "../loan_settle/mutants.mjs";
import { OUTPUTS } from "../loan_settle/ref.mjs";
import { BUILD, CIR, compile, signal, witness } from "./kit.mjs";

const LISTS = [
  {
    name: "loan_settle",
    list: LOAN_SETTLE,
    order: OUTPUTS,
    kinds: { fixture: 4, accepted: 2, refused: 8, probe: 1 },
  },
  {
    name: "loan_refi",
    list: LOAN_REFI,
    order: REFI_OUTPUTS,
    kinds: { fixture: 5, accepted: 2, refused: 10, probe: 1 },
  },
];

function staged(name, list) {
  const dir = join(BUILD, `z1-c1-${name}`);
  rmSync(dir, { recursive: true, force: true });
  for (const source of list.sources) cpSync(join(CIR, source), join(dir, source), { recursive: true });
  return compile(join(dir, list.main), join(dir, "build"));
}

for (const { name, list, order, kinds } of LISTS) {
  describe(`Z1 ${name} checks`, { timeout: 900_000 }, () => {
    let built;
    let checks;

    before(async () => {
      checks = list.checks(await loadCrypto());
      built = staged(name, list);
      console.log(`Z1 ${name} constraints`, built.counts);
    });

    test("the circuit fits the 2^17 setup with at most 8 publics", () => {
      assert.ok(built.counts.total + built.counts.nPublic < 2 ** 17, `${built.counts.total} constraints`);
      assert.equal(built.counts.nPublic, list.nPublic);
    });

    test("witness[1..n] are the public signals in the reference order", async () => {
      const w = await witness(built, checks[0].input);
      const named = order.map((s) => signal(built, w, s));
      assert.deepEqual(w.slice(1, 1 + list.nPublic).map(BigInt), named);
      assert.deepEqual(named, checks[0].expect);
    });

    test("every check holds on the merged circuit", async () => {
      const seen = {};
      for (const check of checks) {
        assert.equal(await failure(built, list.nPublic, check), null, check.name);
        const kind = check.name.split(":")[0];
        seen[kind] = (seen[kind] ?? 0) + 1;
      }
      assert.deepEqual(seen, kinds);
    });
  });
}
