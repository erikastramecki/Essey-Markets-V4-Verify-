// No compile. The LoanOffer mutant list stays applicable to the merged sources and
// cover every assignment and constraint line of their circuit.

import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { describe, test } from "node:test";
import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { JS4_MUTANTS } from "../joinsplit/mutants.mjs";
import { CIRCUITS, RUNNABLE, SCRATCH, editedLines, listErrors, mutated } from "../joinsplit/mutants.run.mjs";
import { LOAN_OFFER } from "../loan_offer/mutants.mjs";
import { LOCK_BID } from "../lock_bid/mutants.mjs";
import { CIR } from "./kit.mjs";

const read = (file) => readFileSync(join(CIR, file), "utf8");
const LISTS = [
  {
    name: "loan_offer",
    list: LOAN_OFFER,
    count: 161,
    inMain: 137,
    lines: 86,
    hashes: { req: 6, offer: 5, lf: 3, hc: 10 },
    reused: 24,
    equivalent: [
      "enc-curve-check-on-identity",
      "lane-base-zero",
      "conservation-no-fee",
      "lock4-nullifier-ignores-ns",
    ],
    unnamed: ["refused: enc key off the curve", "hint: P' = enc / 8 is accepted"],
  },
];

for (const { name, list, count, inMain, lines, hashes, reused, equivalent, unnamed } of LISTS) {
  const { mutants } = list;
  const finds = (file) => mutants.filter((m) => m.file === file).map((m) => m.edits[0][0]);

  describe(`MUT-LO ${name} mutant list`, () => {
    // Pins: a refactor of the circuit or a lib cannot silently turn a mutant into the original.
    test("every mutant is one edit of at most two lines that matches once and changes its file; ids are unique", () => {
      const ids = mutants.map((m) => m.id);
      assert.equal(new Set(ids).size, ids.length);
      assert.deepEqual(listErrors(mutants), []);
      for (const m of mutants) {
        assert.equal(m.edits.length, 1, m.id);
        assert.ok(editedLines(m.edits[0]) <= 2, `${m.id} changes more than two lines`);
        assert.ok(list.sources.includes(m.file.split("/")[0]), `${m.id}: ${m.file} is not staged`);
        assert.deepEqual(Object.keys(mutated(read(m.file), m)), ["text"], m.id);
      }
      assert.equal(mutants.length, count);
      assert.equal(mutants.filter((m) => m.file === list.main).length, inMain);
    });

    // Pins: one mutant per constraint. A line added to the circuit without a mutant fails here.
    test("every assignment, hint and constraint line of the circuit is the anchor of a mutant", () => {
      const anchors = finds(list.main)
        .flatMap((find) => find.split("\n"))
        .map((line) => line.trim())
        .filter(Boolean);
      const code = read(list.main)
        .split("\n")
        .map((line) => line.replace(/\/\/.*$/, "").trim())
        .filter((line) => /<==|===|<--|component main/.test(line));
      assert.equal(code.length, lines);
      for (const line of code)
        assert.ok(
          anchors.some((a) => line.includes(a)),
          `no mutant for: ${line}`,
        );
    });

    // Pins: each slot of each hash the circuit builds is set to a constant and swapped with a neighbour.
    test("each hash slot has a mutant that replaces it alone and one that swaps it", () => {
      const anchors = finds(list.main);
      for (const [component, arity] of Object.entries(hashes)) {
        for (let k = 0; k < arity; k++) {
          const hits = anchors.filter((find) => find.includes(`${component}.inputs[${k}] <== `));
          assert.ok(
            hits.some((find) => find.split(" <== ").length === 2),
            `${component}.inputs[${k}] alone`,
          );
          assert.ok(
            hits.some((find) => find.split(" <== ").length === 3),
            `${component}.inputs[${k}] swapped`,
          );
        }
      }
    });

    // Pins: a lib mutant changed in the JS4 or LockBid list is judged here with the same edit.
    test("the reused lib mutants are the JS4 and LockBid lists' mutants, edit for edit", () => {
      const source = new Map([...JS4_MUTANTS, ...LOCK_BID.mutants].map((m) => [m.id, m]));
      const shared = mutants.filter((m) => m.file.startsWith("lib/") && source.has(m.id));
      for (const m of shared)
        assert.deepEqual([m.file, m.edits], [source.get(m.id).file, source.get(m.id).edits]);
      assert.equal(shared.length, reused);
    });

    // Pins: `by` names a check that exists; the checks that kill nothing are the pinned ones (the accepted
    // hint and the witnesses that would separate an equivalent mark).
    test("every `by` names a check; every other check but the fixtures and the pinned ones is an expected killer", async () => {
      const checks = list.checks(await loadCrypto()).map((c) => c.name);
      assert.equal(new Set(checks).size, checks.length);
      for (const m of mutants)
        for (const by of m.by ?? []) assert.ok(checks.includes(by), `${m.id}: no check "${by}"`);
      const named = new Set(mutants.flatMap((m) => m.by ?? []));
      const idle = checks.filter((c) => !c.startsWith("fixture: ") && !named.has(c));
      assert.deepEqual(idle, unnamed);
    });

    // Pins: an equivalence claim cites a line that exists (D2) and names no killer.
    test("every `equivalent` has a one-line reason citing file:line, and the marked ids are the pinned ones", () => {
      const marked = mutants.filter((m) => m.equivalent !== undefined);
      assert.deepEqual(
        marked.map((m) => m.id),
        equivalent,
      );
      for (const m of marked) {
        assert.equal(m.equivalent, true, m.id);
        assert.ok(!m.reason.includes("\n"), `${m.id}: the reason is one line`);
        const cited = [...m.reason.matchAll(/([\w/]+\.circom):(\d+)/g)];
        assert.ok(cited.length > 0, `${m.id}: the reason cites no file:line`);
        for (const [at, file, line] of cited)
          assert.ok(read(file).split("\n")[Number(line) - 1]?.trim(), `${m.id}: ${at} is not a source line`);
        assert.equal(m.by, undefined, m.id);
      }
    });

    // Pins: a run of this list cannot stage into, or delete, another list's directory.
    test("the list is runnable from its own scratch directory", () => {
      assert.equal(RUNNABLE[name], list);
      assert.deepEqual(Object.keys(CIRCUITS), ["js4", "dep"]);
      assert.equal(list.scratch, `/srv/essey/wt/MUTLO-mut/${name}`);
      assert.ok(!list.scratch.startsWith(SCRATCH));
      const others = Object.values(RUNNABLE).filter((c) => c !== list);
      for (const other of others) assert.notEqual(other.scratch, list.scratch);
    });
  });
}
