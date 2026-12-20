// LIGHT: no compile. The mutant lists stay applicable to the merged sources.

import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { describe, test } from "node:test";
import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { CIRCUITS, applyEdits, verdict } from "../joinsplit/mutants.run.mjs";
import { CIR } from "./kit.mjs";

describe("A08 mutant lists", () => {
  // Pins: a refactor of a merged circuit cannot silently turn a mutant into the original.
  test("every edit matches its source exactly once and changes it; ids are unique", () => {
    for (const [name, circuit] of Object.entries(CIRCUITS)) {
      const ids = circuit.mutants.map((m) => m.id);
      assert.equal(new Set(ids).size, ids.length, `${name} ids`);
      for (const m of circuit.mutants) {
        const source = readFileSync(join(CIR, m.file), "utf8");
        assert.notEqual(applyEdits(source, m.edits, m.id), source, `${name}/${m.id}`);
      }
    }
    assert.equal(CIRCUITS.js4.mutants.length, 48);
    assert.equal(CIRCUITS.dep.mutants.length, 18);
  });

  test("applyEdits refuses an anchor that matches zero times or twice", () => {
    assert.equal(applyEdits("a === b;\n", [["a === b;", "a === c;"]], "x"), "a === c;\n");
    assert.throws(() => applyEdits("a === b;\n", [["a === d;", ""]], "x"), /matched 0 times/);
    assert.throws(() => applyEdits("a;\na;\n", [["a;", ""]], "x"), /matched 2 times/);
    assert.equal(applyEdits("x <== 1;", [["x <== 1;", "x <== $&;"]], "x"), "x <== $&;");
  });

  // Pins: `by` names a check that exists, so an expected killer cannot be a typo that never runs.
  test("every `by` names a check in that circuit's list, and check names are unique", async () => {
    const C = await loadCrypto();
    for (const [name, circuit] of Object.entries(CIRCUITS)) {
      const checks = circuit.checks(C).map((c) => c.name);
      assert.equal(new Set(checks).size, checks.length, `${name} check names`);
      for (const m of circuit.mutants)
        for (const by of m.by ?? []) assert.ok(checks.includes(by), `${name}/${m.id}: no check "${by}"`);
    }
  });

  test("verdict: no red check survives; a missing expected killer is not a kill", () => {
    const red = [{ check: "refused: n0 + 1", why: "bad witness accepted" }];
    assert.equal(verdict({ id: "m" }, []), "SURVIVED");
    assert.equal(verdict({ id: "m", by: ["refused: n0 + 1"] }, []), "SURVIVED");
    assert.equal(verdict({ id: "m" }, red), "KILLED");
    assert.equal(verdict({ id: "m", by: ["refused: n0 + 1"] }, red), "KILLED");
    assert.equal(verdict({ id: "m", by: ["refused: root + 1"] }, red), "UNEXPECTED");
  });
});
