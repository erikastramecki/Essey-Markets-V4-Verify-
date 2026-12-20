import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";

import { CIRCUITS, CIRCUIT_TAGS, DOM, tagToField } from "../z1-domains.mjs";

function circomTags(file) {
  const text = readFileSync(join(CIRCUITS, "lib", file), "utf8");
  const re = /\/\/ (ess3\/[a-z0-9]+)\nfunction (DOM_[A-Z0-9_]+)\(\) \{\n {4}return (\d+);/g;
  return [...text.matchAll(re)].map(([, tag, name, value]) => ({ tag, name, value: BigInt(value) }));
}

test("every domains_z1.circom constant is its comment's ASCII tag, and they are the circuit tags", () => {
  const rows = circomTags("domains_z1.circom");
  assert.deepEqual(Object.fromEntries(rows.map((r) => [r.name, r.tag])), CIRCUIT_TAGS);
  for (const r of rows) assert.equal(r.value, tagToField(r.tag), r.name);
});

test("the shared tags the ref models use are the domains.circom values", () => {
  const old = Object.fromEntries(circomTags("domains.circom").map((r) => [r.name, r.value]));
  for (const k of ["LOCK", "LNULL", "DUMMY", "FEE", "ROUND", "TSALT"])
    assert.equal(DOM[k], old[`DOM_${k}`], k);
});

test("no Z1 tag repeats an existing one", () => {
  const old = new Set(circomTags("domains.circom").map((r) => r.value));
  for (const k of ["TERMS", "TREST", "LOCKB"]) assert.equal(old.has(DOM[k]), false, k);
  assert.equal(new Set([DOM.TERMS, DOM.TREST, DOM.LOCKB]).size, 3);
});
