// ARG-GLUE-2-SIX D4 (Dec 15, D5): SegmentMulSafe and EscalarMulSafe are deterministic only on points of the
// prime-order subgroup, which EcdhBlind checks before it calls them. A second caller would lose that guarantee.
//   node --test circuits/v4/test/curve-callers.test.mjs

import assert from "node:assert/strict";
import { mkdirSync, mkdtempSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import { curveCallers } from "./curve-callers.mjs";

const CIRCUITS = fileURLToPath(new URL("../..", import.meta.url));
const ALLOWED = [
  "v3/lib/escalarmul_safe.circom: segments[s] = SegmentMulSafe(nseg);",
  "v3/lib/ecdh_blind.circom: component mul = EscalarMulSafe(253);",
];

function callersOf(source, extra = {}) {
  const root = mkdtempSync(join(tmpdir(), "curve-callers-"));
  try {
    mkdirSync(join(root, "v4/lib"), { recursive: true });
    writeFileSync(join(root, "v4/lib/direct.circom"), source);
    for (const [rel, text] of Object.entries(extra)) {
      mkdirSync(dirname(join(root, rel)), { recursive: true });
      writeFileSync(join(root, rel), text);
    }
    return curveCallers(root);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}

test("SegmentMulSafe and EscalarMulSafe are instantiated only inside EscalarMulSafe and EcdhBlind", () => {
  assert.deepEqual(curveCallers(CIRCUITS).sort(), [...ALLOWED].sort());
});

test("a new caller outside EcdhBlind is reported", () => {
  assert.deepEqual(callersOf("template T() {\n    component m = EscalarMulSafe(253);\n}\n"), [
    "v4/lib/direct.circom: component m = EscalarMulSafe(253);",
  ]);
});

test("a caller split across lines is reported, and a template definition split the same way is not", () => {
  const source =
    "template\n  EscalarMulSafe\n  (n) {\n}\ntemplate T() {\n    component m =\n EscalarMulSafe\n (253);\n}\n";
  assert.deepEqual(callersOf(source), ["v4/lib/direct.circom: component m = EscalarMulSafe(253);"]);
});

test("a caller with a block comment before its arguments is reported, and a commented-out call is not", () => {
  const source =
    "template T() {\n    component m = EscalarMulSafe /* x */ (253);\n    /* SegmentMulSafe(1); */\n}\n";
  assert.deepEqual(callersOf(source), ["v4/lib/direct.circom: component m = EscalarMulSafe(253);"]);
});

test("a caller in an included file is reported whatever its extension or directory", () => {
  const source = 'include "../../picus/helper.inc";\ntemplate T() {\n}\n';
  const helper = "template H() {\n    component m = EscalarMulSafe(253);\n}\n";
  assert.deepEqual(callersOf(source, { "picus/helper.inc": helper }), [
    "picus/helper.inc: component m = EscalarMulSafe(253);",
  ]);
});

test("an include after other code on its line is followed, and one that does not resolve is refused", () => {
  const source = 'pragma circom 2.1.0; include "../../picus/helper.inc";\ntemplate T() {\n}\n';
  const helper = "template H() {\n    component m = EscalarMulSafe(253);\n}\n";
  assert.deepEqual(callersOf(source, { "picus/helper.inc": helper }), [
    "picus/helper.inc: component m = EscalarMulSafe(253);",
  ]);
  assert.throws(() => callersOf('include "/nowhere/x.inc";\ntemplate T() {\n}\n', {}), /does not resolve/);
});

test("an include with no space before its path is followed", () => {
  const source = 'include"../../picus/helper.inc";\ntemplate T() {\n}\n';
  const helper = "template H() {\n    component m = EscalarMulSafe(253);\n}\n";
  assert.deepEqual(callersOf(source, { "picus/helper.inc": helper }), [
    "picus/helper.inc: component m = EscalarMulSafe(253);",
  ]);
});

test("a symlink under the scanned tree is refused", () => {
  const root = mkdtempSync(join(tmpdir(), "curve-callers-"));
  try {
    mkdirSync(join(root, "v4"), { recursive: true });
    mkdirSync(join(root, "outside"));
    writeFileSync(
      join(root, "outside", "m.circom"),
      "template T() {\n    component m = EscalarMulSafe(253);\n}\n",
    );
    symlinkSync(join(root, "outside"), join(root, "v4", "linked"));
    assert.throws(() => curveCallers(join(root, "v4")), /symlink under the scanned tree is refused/);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
});
