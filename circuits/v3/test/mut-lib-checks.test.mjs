// No compile. The CB-2 lib mutant list applies to the lib as merged, and the lib runner's reading of a
// failed gate test is pinned. Red evidence for each entry is the mutant run: lib/mutants.run.mjs.

import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { basename, join } from "node:path";
import { describe, test } from "node:test";
import { listErrors, mutated } from "../joinsplit/mutants.run.mjs";
import { LIB } from "../lib/mutants.mjs";
import { failedTests } from "../lib/mutants.run.mjs";
import { CIR, REPO } from "./kit.mjs";

const lines = (path) => readFileSync(path, "utf8").split("\n").length;
const block = (name, type, body) =>
  `not ok 1 - ${name}\n  ---\n  duration_ms: 1\n  type: '${type}'\n${body}\n  ...\n`;
const ACCEPTED = block("refuses x", "test", "  error: 'witness was accepted'\n  code: 'ERR_TEST_FAILURE'");
const ASSERTED = block("refuses y", "test", "  code: 'ERR_ASSERTION'\n  expected: false\n  actual: true");
const SUITE = block("a suite", "suite", "  error: '2 subtests failed'\n  code: 'ERR_TEST_FAILURE'");

describe("CB-2 lib mutant list", () => {
  test("54 mutants with unique ids, the five width twins among them", () => {
    assert.deepEqual(listErrors(LIB.mutants), []);
    const ids = LIB.mutants.map((m) => m.id);
    assert.equal(new Set(ids).size, 54);
    assert.equal(ids.length, 54);
    for (const twin of ["D10", "D11", "D12", "D13", "D14"]) assert.ok(ids.includes(twin), twin);
  });

  test("every anchor matches exactly once on the merged lib and changes it", () => {
    for (const m of LIB.mutants) {
      const edit = mutated(readFileSync(join(CIR, m.file), "utf8"), m);
      assert.equal(edit.why, undefined, m.id);
      assert.equal(m.edits.length, 1, m.id);
    }
  });

  test("every entry that is not expected KILLED carries a reason that cites a real file:line", () => {
    for (const m of LIB.mutants) {
      assert.ok(["KILLED", "EQUIVALENT", "NOT-APPLIED"].includes(m.expect), m.id);
      assert.equal(m.equivalent === true, m.expect === "EQUIVALENT", m.id);
      if (m.expect === "KILLED") continue;
      const cited = [...String(m.reason).matchAll(/([\w/]+\.circom):(\d+)/g)];
      assert.ok(cited.length > 0, `${m.id}: no file:line in the reason`);
      for (const [, file, line] of cited) {
        assert.ok(existsSync(join(CIR, file)), `${m.id}: ${file}`);
        assert.ok(Number(line) <= lines(join(CIR, file)), `${m.id}: ${file}:${line}`);
      }
    }
  });

  test("every expected kill names one test that exists in a gate file", () => {
    for (const m of LIB.mutants.filter((x) => x.expect === "KILLED")) {
      assert.equal(m.by?.length, 1, m.id);
      const [judge, name] = m.by[0].split(" > ");
      const gate = LIB.gate.find((path) => basename(path) === judge);
      assert.ok(gate, `${m.id}: ${judge} is not a gate file`);
      assert.ok(readFileSync(join(REPO, gate), "utf8").includes(`"${name}"`), `${m.id}: ${name}`);
    }
  });
});

describe("lib mutant runner reads a failed gate test", () => {
  test("an accepted bad witness and a failed assertion are kills; a failed suite line is not counted", () => {
    assert.deepEqual(failedTests(`TAP version 13\n${ACCEPTED}${ASSERTED}${SUITE}`, "test/x.test.mjs"), [
      { check: "x.test.mjs > refuses x", why: "bad witness accepted" },
      { check: "x.test.mjs > refuses y", why: "assertion failed" },
    ]);
    assert.deepEqual(failedTests("TAP version 13\nok 1 - fine\n", "x.test.mjs"), []);
  });

  test("a test that failed outside an assertion is thrown, never a kill", () => {
    const cancelled = block(
      "refuses z",
      "test",
      "  failureType: 'cancelledByParent'\n  code: 'ERR_TEST_FAILURE'",
    );
    const crashed = block("x.test.mjs", "test", "  error: 'test failed'\n  code: 'ERR_TEST_FAILURE'");
    for (const tap of [cancelled, crashed, ACCEPTED + cancelled])
      assert.throws(() => failedTests(tap, "x.test.mjs"), /failed outside an assertion/);
  });
});
