// No compile. The LoanRepay mutant list stays applicable to the merged sources, and the runner
// changes it relies on (NOT-APPLIED, EQUIVALENT, its own scratch directory) hold.

import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { describe, test } from "node:test";
import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { JS4_MUTANTS } from "../joinsplit/mutants.mjs";
import { CIRCUITS, RUNNABLE, SCRATCH, mutated, verdict } from "../joinsplit/mutants.run.mjs";
import { LOAN_REPAY } from "../loan_repay/mutants.mjs";
import { CIR } from "./kit.mjs";

const read = (file) => readFileSync(join(CIR, file), "utf8");
const finds = (file) =>
  LOAN_REPAY.mutants.filter((m) => m.file === file).flatMap((m) => m.edits.map(([find]) => find));

describe("MUT-A11 LoanRepay mutant list", () => {
  // Pins: a refactor of the circuit or a lib cannot silently turn a mutant into the original.
  test("every edit matches its source exactly once and changes it; ids are unique", () => {
    const ids = LOAN_REPAY.mutants.map((m) => m.id);
    assert.equal(new Set(ids).size, ids.length);
    for (const m of LOAN_REPAY.mutants) {
      assert.ok(LOAN_REPAY.sources.includes(m.file.split("/")[0]), `${m.id}: ${m.file} is not staged`);
      const edit = mutated(read(m.file), m);
      assert.ok(edit.text && edit.text !== read(m.file), `${m.id}: ${edit.why}`);
    }
    assert.equal(ids.length, 107);
  });

  // Pins: one mutant per constraint. A line added to the circuit without a mutant fails here.
  test("every assignment and constraint line of loan_repay.circom is the anchor of a mutant", () => {
    const anchors = finds(LOAN_REPAY.main);
    const lines = read(LOAN_REPAY.main)
      .split("\n")
      .map((line) => line.replace(/\/\/.*$/, "").trim())
      .filter((line) => /<==|===/.test(line));
    assert.equal(lines.length, 63);
    for (const line of lines)
      assert.ok(
        anchors.some((find) => find.includes(line) || line.includes(find.trim())),
        `no mutant for: ${line}`,
      );
  });

  // Pins: each hCtx slot is both replaced by a constant and swapped with its neighbour. The terms are Terms2's
  // (lib/terms2.circom), pinned by ref/test/terms2 and loan-repay-z1.
  test("each of the 10 hCtx terms has an unbound and a swapped mutant", () => {
    const anchors = finds(LOAN_REPAY.main);
    for (const [component, arity] of Object.entries({ hc: 10 })) {
      for (let k = 0; k < arity; k++) {
        const slot = `${component}.inputs[${k}] <== `;
        const hits = anchors.filter((find) => find.includes(slot));
        assert.ok(
          hits.some((find) => find.split(" <== ").length === 2),
          `${slot} alone`,
        );
        assert.ok(
          hits.some((find) => find.split(" <== ").length === 3),
          `${slot} swapped`,
        );
      }
    }
  });

  // Pins: a lib mutant added to or changed in the JS4 list is judged against LoanRepay too.
  test("the lib mutants are the JS4 list's lib mutants, edit for edit", () => {
    const lib = (list) => list.filter((m) => m.file.startsWith("lib/")).map((m) => [m.id, m.file, m.edits]);
    assert.deepEqual(lib(LOAN_REPAY.mutants), lib(JS4_MUTANTS));
    assert.equal(lib(LOAN_REPAY.mutants).length, 16);
  });

  // Pins: `by` names a check that exists, so an expected killer cannot be a typo that never runs.
  test("every `by` names a check in the list, and check names are unique", async () => {
    const checks = LOAN_REPAY.checks(await loadCrypto()).map((c) => c.name);
    assert.equal(new Set(checks).size, checks.length);
    for (const m of LOAN_REPAY.mutants)
      for (const by of m.by ?? []) assert.ok(checks.includes(by), `${m.id}: no check "${by}"`);
    const named = new Set(LOAN_REPAY.mutants.flatMap((m) => m.by ?? []));
    for (const name of checks.filter((c) => !c.startsWith("fixture: ")))
      assert.ok(named.has(name), `check "${name}" is no mutant's expected killer`);
  });

  // Pins: an equivalence claim quotes a line that is really at the cited place.
  test("every `equivalent` cites file:line with the quoted text on that line, and has no `by`", () => {
    const claimed = LOAN_REPAY.mutants.filter((m) => m.equivalent);
    assert.deepEqual(
      claimed.map((m) => m.id),
      ["lane-base-is-owed", "lane-q-r-swapped"],
    );
    for (const m of claimed) {
      const [, file, line, quoted] = String(m.reason ?? "").match(/^(\S+\.circom):(\d+) `([^`]+)`/) ?? [];
      assert.ok(file, m.id);
      assert.equal(read(`loan_repay/${file}`).split("\n")[line - 1].trim(), quoted, m.id);
      assert.equal(m.by, undefined, m.id);
    }
  });

  // Pins: an edit that changes nothing is NOT-APPLIED, never compiled and counted as a survivor.
  test("mutated refuses an edit that leaves the file byte-identical or misses its anchor", () => {
    const m = (edits) => ({ id: "x", edits });
    assert.deepEqual(mutated("a === b;\n", m([["a === b;", "a === c;"]])), { text: "a === c;\n" });
    assert.match(mutated("a === b;\n", m([["a === b;", "a === b;"]])).why, /byte-identical/);
    assert.match(mutated("a === b;\n", m([["a === d;", ""]])).why, /matched 0 times/);
    assert.deepEqual(mutated("a === b;\n", m([])), { text: "a === b;\n" });
  });

  // Pins: an equivalence claim that a check contradicts is unjudged, and no claim means SURVIVED.
  test("verdict: a claimed-equivalent mutant is EQUIVALENT only while nothing is red", () => {
    const red = [{ check: "fixture: repay_fee0", why: "public signals differ" }];
    assert.equal(verdict({ id: "m", equivalent: true, reason: "why" }, []), "EQUIVALENT");
    assert.equal(verdict({ id: "m", equivalent: true, reason: "why" }, red), "UNEXPECTED");
    assert.equal(verdict({ id: "m" }, []), "SURVIVED");
    assert.equal(verdict({ id: "m" }, red), "KILLED");
  });

  // Pins: a LoanRepay run and a JS4 or DEP run cannot stage into, or delete, each other's directory.
  test("loan_repay is runnable from its own scratch directory, apart from the A08 one", () => {
    assert.equal(RUNNABLE.loan_repay, LOAN_REPAY);
    assert.deepEqual(Object.keys(CIRCUITS), ["js4", "dep"]);
    assert.equal(LOAN_REPAY.scratch, "/srv/essey/wt/MUTA11-mut/loan_repay");
    assert.ok(!LOAN_REPAY.scratch.startsWith(SCRATCH));
  });
});
