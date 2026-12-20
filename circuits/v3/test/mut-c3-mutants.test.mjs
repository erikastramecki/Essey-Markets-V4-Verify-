// No compile. The LockBid mutant list stays applicable to the merged sources and covers every
// constraint line of lock_bid.circom.

import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { describe, test } from "node:test";
import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { RUNNABLE, editedLines, mutated, unreasoned, verdict } from "../joinsplit/mutants.run.mjs";
import { LOCK_BID } from "../lock_bid/mutants.mjs";
import { CIR } from "./kit.mjs";

const { mutants } = LOCK_BID;
const read = (file) => readFileSync(join(CIR, file), "utf8");

describe("MUT-C3 LockBid mutant list", () => {
  // Pins: a refactor of a merged circuit cannot silently turn a mutant into the original.
  test("every mutant is one edit that matches once and changes its file; ids are unique", () => {
    const ids = mutants.map((m) => m.id);
    assert.equal(new Set(ids).size, ids.length);
    assert.equal(RUNNABLE.lock_bid, LOCK_BID);
    for (const m of mutants) {
      assert.equal(m.edits.length, 1, m.id);
      assert.ok(editedLines(m.edits[0]) <= 2, `${m.id} changes more than two lines`);
      assert.ok(LOCK_BID.sources.includes(m.file.split("/")[0]), `${m.id}: ${m.file} is not staged`);
      assert.deepEqual(Object.keys(mutated(read(m.file), m)), ["text"], m.id);
    }
    assert.equal(mutants.length, 103);
    assert.equal(mutants.filter((m) => m.file === LOCK_BID.main).length, 77);
  });

  // Pins: a constraint added to lock_bid.circom without a mutant turns this red.
  test("every constraint line of lock_bid.circom is the anchor of a mutant", () => {
    const anchors = mutants
      .filter((m) => m.file === LOCK_BID.main)
      .flatMap((m) => m.edits[0][0].split("\n"))
      .map((line) => line.trim())
      .filter(Boolean);
    const lines = read(LOCK_BID.main)
      .split("\n")
      .filter((line) => /<==|===|component main/.test(line) && !line.trim().startsWith("//"));
    assert.equal(lines.length, 53);
    for (const line of lines)
      assert.ok(
        anchors.some((a) => line.includes(a)),
        `no mutant for: ${line.trim()}`,
      );
  });

  // Pins: `by` names a check that exists, and an equivalence claim cites a line that exists (D2).
  test("every `by` names a check; every equivalent has a reason citing file:line and names no killer", async () => {
    const checks = LOCK_BID.checks(await loadCrypto()).map((c) => c.name);
    assert.equal(new Set(checks).size, checks.length);
    for (const m of mutants) {
      for (const by of m.by ?? []) assert.ok(checks.includes(by), `${m.id}: no check "${by}"`);
      if (m.equivalent === undefined) continue;
      assert.equal(m.equivalent, true, m.id);
      assert.equal(typeof m.reason, "string", `${m.id}: equivalent without a reason`);
      assert.ok(!m.reason.includes("\n"), `${m.id}: the reason is one line`);
      const cited = [...m.reason.matchAll(/([\w/]+\.circom):(\d+)/g)];
      assert.ok(cited.length > 0, `${m.id}: the reason cites no file:line`);
      for (const [at, file, line] of cited)
        assert.ok(read(file).split("\n")[Number(line) - 1]?.trim(), `${m.id}: ${at} is not a source line`);
      assert.equal(m.by, undefined, m.id);
    }
    assert.equal(mutants.filter((m) => m.equivalent).length, 5);
  });

  test("runner: an unapplied edit is NOT-APPLIED, an equivalent needs a reason and survives, a killed one is not a kill", () => {
    const edit = (find, replace) => ({ id: "x", edits: [[find, replace]] });
    assert.deepEqual(mutated("a === b;\n", edit("a === b;", "a === c;")), { text: "a === c;\n" });
    assert.match(mutated("a === b;\n", edit("a === d;", "")).why, /matched 0 times/);
    assert.match(mutated("a;\na;\n", edit("a;", "")).why, /matched 2 times/);
    assert.match(mutated("a === b;\n", edit("a === b;", "a === b;")).why, /byte-identical/);
    assert.deepEqual(mutated("a;\n", { id: "baseline", edits: [] }), { text: "a;\n" });
    const red = [{ check: "fixture: honest", why: "public signals differ" }];
    const marked = { id: "m", equivalent: true, reason: "x.circom:1" };
    assert.equal(unreasoned(marked), false);
    assert.equal(unreasoned({ id: "m" }), false);
    for (const reason of [undefined, "", " \n"]) assert.equal(unreasoned({ ...marked, reason }), true);
    assert.equal(verdict(marked, []), "EQUIVALENT");
    assert.equal(verdict(marked, red), "UNEXPECTED");
    assert.equal(verdict({ id: "m" }, []), "SURVIVED");
    assert.equal(verdict({ id: "m" }, red), "KILLED");
  });
});
