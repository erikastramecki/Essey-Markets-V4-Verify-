// No compile. The Z1 LoanSettle and LoanRefiSettle short mutant lists apply to the merged sources, match
// their MUTANTS.md, and every check they name holds on the reference model.

import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { describe, test } from "node:test";
import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { RUNNABLE, listErrors, mutated } from "../joinsplit/mutants.run.mjs";
import { LOAN_REFI } from "../loan_refi/mutants.mjs";
import { loanRefiRefusal, loanRefiRow, OUTPUTS as REFI_OUTPUTS } from "../loan_refi/ref.mjs";
import { LOAN_SETTLE, mdLine } from "../loan_settle/mutants.mjs";
import { OUTPUTS, loanSettleRefusal, loanSettleRow } from "../loan_settle/ref.mjs";
import { CIR } from "./kit.mjs";

const C = await loadCrypto();
const read = (file) => readFileSync(join(CIR, file), "utf8");
const LISTS = [
  {
    name: "loan_settle",
    list: LOAN_SETTLE,
    refusal: loanSettleRefusal,
    row: loanSettleRow,
    outputs: OUTPUTS,
  },
  { name: "loan_refi", list: LOAN_REFI, refusal: loanRefiRefusal, row: loanRefiRow, outputs: REFI_OUTPUTS },
];

for (const { name, list, refusal, row, outputs } of LISTS) {
  describe(`Z1 ${name} short mutant list`, () => {
    test("every mutant is one edit that matches once and changes the circuit; ids are unique", () => {
      assert.deepEqual(listErrors(list.mutants), []);
      assert.equal(new Set(list.mutants.map((m) => m.id)).size, list.mutants.length);
      for (const m of list.mutants) {
        assert.ok([list.main, "lib/fee_flat.circom"].includes(m.file), m.id);
        assert.equal(m.edits.length, 1, m.id);
        assert.deepEqual(Object.keys(mutated(read(m.file), m)), ["text"], m.id);
      }
      assert.equal(RUNNABLE[name], list);
      assert.equal(list.nPublic, outputs.length);
    });

    test("MUTANTS.md is the list, one line per mutant", () => {
      const md = read(`${name}/MUTANTS.md`)
        .split("\n")
        .filter((l) => l.startsWith("- "));
      assert.deepEqual(md, list.mutants.map(mdLine));
    });

    test("every `by` names a check, and the model agrees with every check", () => {
      const checks = list.checks(C);
      const names = checks.map((c) => c.name);
      assert.equal(new Set(names).size, names.length);
      for (const m of list.mutants)
        for (const by of m.by ?? []) assert.ok(names.includes(by), `${m.id}: no "${by}"`);
      for (const check of checks.filter((c) => !c.probe)) {
        const why = refusal(C, check.input);
        if (check.expect === "refused") assert.notEqual(why, null, check.name);
        else {
          assert.equal(why, null, check.name);
          const r = row(C, check.input);
          assert.deepEqual(
            outputs.map((k) => r[k]),
            check.expect,
            check.name,
          );
        }
      }
    });
  });
}
