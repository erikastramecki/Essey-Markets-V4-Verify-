// No compile. The ReclaimColl mutant list stays applicable to the merged sources and covers every
// assignment and constraint line of its circuit.

import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { describe, test } from "node:test";
import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { JS4_MUTANTS } from "../joinsplit/mutants.mjs";
import { CIRCUITS, RUNNABLE, SCRATCH, listErrors, mutated } from "../joinsplit/mutants.run.mjs";
import { RECLAIM_COLL } from "../reclaim_coll/mutants.mjs";
import { CIR } from "./kit.mjs";

const LISTS = {
  reclaim_coll: {
    circuit: RECLAIM_COLL,
    count: 121,
    covered: { [RECLAIM_COLL.main]: 52 },
    digests: { ho: 5, hc: 9 },
    twoEdits: ["hout-arity-4", "hctx-arity-8"],
    computational: [],
    cited: {
      "lib/fee_lane.circom:105": "feeR.in <== fee;",
      "lib/fee_lane.circom:108": "signal rateCap <== base * bpsMax;",
      "lib/fee_lane.circom:116": "feeCap.out === 1;",
      "lib/lock.circom:98": "amt.in <== collAmt;",
      "lib/note.circom:15": "amt.in <== amount;",
      [`${RECLAIM_COLL.main}:80`]: "relayer_fee === 0;",
      [`${RECLAIM_COLL.main}:81`]: "base === 0;",
      [`${RECLAIM_COLL.main}:83`]: "lane.base <== base;",
      [`${RECLAIM_COLL.main}:97`]: "collAmt === outAmt + lane.fee + relayer_fee;",
    },
    equivalent: [
      "lane-base-zero",
      "conservation-no-fee",
      "conservation-no-relayer-fee",
      "hctx-7-unbound",
      "coll-range-off",
      "note-range-off",
    ],
  },
};

const read = (file) => readFileSync(join(CIR, file), "utf8");
const constraintLines = (file) =>
  read(file)
    .split("\n")
    .map((line) => line.replace(/\/\/.*$/, "").trim())
    .filter((line) => /<==|===/.test(line));

for (const [name, list] of Object.entries(LISTS)) {
  const { circuit, count, covered, digests, twoEdits, computational, cited, equivalent } = list;
  const { mutants } = circuit;
  const finds = (file) => mutants.filter((m) => m.file === file).map((m) => m.edits[0][0]);

  describe(`MUT-SS ${name} mutant list`, () => {
    // Pins: a refactor of the circuit or a lib cannot silently turn a mutant into the original.
    test("every mutant is one edit that matches once and changes a staged file; ids are unique", () => {
      assert.deepEqual(listErrors(mutants), []);
      for (const m of mutants) {
        assert.equal(m.edits.length, twoEdits.includes(m.id) ? 2 : 1, m.id);
        for (const [find] of m.edits)
          assert.ok(find.trimEnd().split("\n").length <= 3, `${m.id} spans more than three lines`);
        assert.ok(circuit.sources.includes(m.file.split("/")[0]), `${m.id}: ${m.file} is not staged`);
        assert.deepEqual(Object.keys(mutated(read(m.file), m)), ["text"], m.id);
      }
      assert.equal(mutants.length, count);
    });

    // Pins: one mutant per constraint. A line added to the circuit without a mutant fails here.
    test("every assignment and constraint line is the anchor of a mutant", () => {
      for (const [file, lines] of Object.entries(covered)) {
        const anchors = finds(file);
        assert.equal(constraintLines(file).length, lines, file);
        for (const line of constraintLines(file))
          assert.ok(
            anchors.some((find) => find.includes(line) || line.includes(find.trim())),
            `no mutant for ${file}: ${line}`,
          );
      }
    });

    // Pins: each digest slot is both replaced by a constant and swapped with its neighbour.
    test("each hCtx and hOut slot has an unbound and a swapped mutant", () => {
      const anchors = finds(circuit.main);
      for (const [component, arity] of Object.entries(digests)) {
        for (let k = 0; k < arity; k++) {
          const hits = anchors.filter((find) => find.includes(`${component}.inputs[${k}] <== `));
          assert.ok(
            hits.some((find) => find.split(" <== ").length === 2),
            `${component}[${k}] alone`,
          );
          assert.ok(
            hits.some((find) => find.split(" <== ").length === 3),
            `${component}[${k}] swapped`,
          );
        }
      }
    });

    // Pins: `by` names a check that runs, and every accepted or refused check is some mutant's killer.
    test("every `by` names a check, and every check beyond the fixtures is an expected killer", async () => {
      const checks = circuit.checks(await loadCrypto()).map((c) => c.name);
      assert.equal(new Set(checks).size, checks.length);
      for (const m of mutants)
        for (const by of m.by ?? []) assert.ok(checks.includes(by), `${m.id}: no check "${by}"`);
      const named = new Set(mutants.flatMap((m) => m.by ?? []));
      for (const check of checks.filter((c) => !c.startsWith("fixture: ")))
        assert.ok(named.has(check), `check "${check}" is no mutant's expected killer`);
    });

    // Pins: an equivalence claim is on this list by name and each line it cites still holds the
    // constraint pinned here, so a circuit whose lines shift turns the citation red (D2).
    test("every equivalent is listed here, has a one-line reason citing file:line and names no killer", () => {
      const claimed = mutants.filter((m) => m.equivalent !== undefined);
      const used = new Set();
      assert.deepEqual(
        claimed.map((m) => m.id),
        equivalent,
      );
      for (const m of claimed) {
        assert.equal(m.equivalent, true, m.id);
        assert.equal(typeof m.reason, "string", m.id);
        assert.ok(!m.reason.includes("\n"), `${m.id}: the reason is one line`);
        const cites = [...m.reason.matchAll(/([\w/]+\.circom):(\d+)/g)];
        assert.ok(cites.length > 0, `${m.id}: the reason cites no file:line`);
        for (const [at, file, line] of cites) {
          assert.match(cited[at] ?? "", /<==|===/, `${m.id}: ${at} is not pinned`);
          assert.equal(read(file).split("\n")[Number(line) - 1]?.trim(), cited[at], `${m.id}: ${at}`);
          used.add(at);
        }
        assert.equal(m.by, undefined, m.id);
      }
      assert.deepEqual([...used].sort(), Object.keys(cited).sort());
    });

    // Pins: a reason that is no proof says so in the run's output (file U reply E3).
    test("the computationally equivalent marks are listed here and their reasons start with the label", () => {
      const label = "computationally equivalent: ";
      const marked = mutants.filter((m) => m.computational !== undefined);
      assert.deepEqual(
        marked.map((m) => m.id),
        computational,
      );
      for (const m of mutants.filter((x) => x.equivalent))
        assert.equal(m.reason.startsWith(label), m.computational === true, m.id);
      for (const m of marked) assert.deepEqual([m.computational, m.equivalent], [true, true], m.id);
    });

    // Pins: a run of this list cannot stage into, or delete, another list's directory.
    test("the list is runnable from its own scratch directory", () => {
      assert.equal(RUNNABLE[name], circuit);
      assert.deepEqual(Object.keys(CIRCUITS), ["js4", "dep"]);
      assert.equal(circuit.scratch, `/srv/essey/wt/MUTSS-mut/${name}`);
      assert.ok(!circuit.scratch.startsWith(SCRATCH));
      const others = Object.values(RUNNABLE).filter((c) => c !== circuit);
      assert.ok(others.every((c) => c.scratch !== circuit.scratch));
    });
  });
}

describe("MUT-SS shared lib mutants", () => {
  const edits = (list, ids) => list.filter((m) => ids.includes(m.id)).map((m) => [m.id, m.file, m.edits]);

  // Pins: a lib mutant changed in the JS4 list is judged against ReclaimColl too.
  test("the reused lib mutants are the JS4 list's own, edit for edit", () => {
    const notes = ["note-range-off", "note-pk-blind-swapped", "u64-is-65-bits"];
    assert.deepEqual(edits(RECLAIM_COLL.mutants, notes), edits(JS4_MUTANTS, notes));
    assert.equal(edits(RECLAIM_COLL.mutants, notes).length, 3);
  });
});
