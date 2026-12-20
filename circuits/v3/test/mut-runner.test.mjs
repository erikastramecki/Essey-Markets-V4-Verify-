// No compile. The shared mutant runner refuses a bad list or a bad selection before it builds anything.

import assert from "node:assert/strict";
import { describe, test } from "node:test";
import { RUNNABLE, listErrors, selection } from "../joinsplit/mutants.run.mjs";

const m = (id, rest = {}) => ({ id, file: "x.circom", edits: [["a === b;", "a === c;"]], ...rest });
const same = (rest) => m("eq", { equivalent: true, reason: "x.circom:1", ...rest });
const LIST = [m("a"), m("b"), m("c")];
const ids = (args) => selection(LIST, args).picked?.map((x) => x.id);
const refusal = (args) => selection(LIST, args).errors?.join("\n") ?? "";

describe("mutant runner guards", () => {
  test("a list with one id on two mutants is refused; the four real lists are not", () => {
    assert.deepEqual(listErrors([m("a"), m("b"), m("a"), m("a")]), ["id a is used by more than one mutant"]);
    assert.deepEqual(listErrors([m("a"), same()]), []);
    for (const [name, circuit] of Object.entries(RUNNABLE))
      assert.deepEqual(listErrors(circuit.mutants), [], name);
  });

  test("--only refuses an id that is not in the list and names it", () => {
    assert.deepEqual(ids(["x", "--only", "c,a"]), ["a", "c"]);
    assert.match(refusal(["x", "--only", "nope"]), /--only ids not in the list: nope$/);
    assert.match(refusal(["x", "--only", "a,nope,b,gone"]), /--only ids not in the list: nope, gone$/);
  });

  test("--from and --count must be non-negative integers", () => {
    assert.deepEqual(ids(["x", "--from", "1", "--count", "1"]), ["b"]);
    for (const bad of ["abc", "-2", "1.5", "", "1e1"]) {
      assert.match(
        refusal(["x", "--from", bad, "--count", "2"]),
        /^--from must be a non-negative integer/,
        bad,
      );
      assert.match(
        refusal(["x", "--from", "0", "--count", bad]),
        /^--count must be a non-negative integer/,
        bad,
      );
    }
    assert.match(refusal(["x", "--from", "1", "--count"]), /^--count must be a non-negative integer/);
  });

  test("a selection that runs zero mutants is refused; a batch that ends at the end of the list is not", () => {
    assert.deepEqual(ids(["x"]), ["a", "b", "c"]);
    assert.deepEqual(ids(["x", "--from", "2", "--count", "36"]), ["c"]);
    for (const args of [["--from", "3"], ["--count", "0"], ["--only", ""], ["--only"]])
      assert.equal(refusal(["x", ...args]), "the selection runs zero mutants", args.join(" "));
    assert.equal(selection([], ["x"]).ok, false);
  });

  test("equivalent is exactly true or absent", () => {
    for (const equivalent of ["yes", 1, false, null])
      assert.deepEqual(listErrors([same({ equivalent })]), ["eq: equivalent must be true or absent"]);
    assert.deepEqual(listErrors([same({ equivalent: undefined })]), []);
  });

  test("an equivalent mutant needs a reason that is a non-empty string", () => {
    for (const reason of [undefined, "", " \n\t", {}, ["x.circom:1"], 7, true])
      assert.deepEqual(listErrors([same({ reason })]), ["eq: marked equivalent without a reason"]);
  });

  test("an equivalent mutant needs at least one edit", () => {
    for (const edits of [[], undefined])
      assert.deepEqual(listErrors([same({ edits })]), ["eq: marked equivalent without an edit"]);
  });
});
