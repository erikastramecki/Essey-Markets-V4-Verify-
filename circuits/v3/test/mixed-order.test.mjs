// Regression for reviews/SP-08-poc/mixed_order.mjs. The script builds T, T+Q8,
// T+Q4, T+Q2, Q8 and Q4. EcdhBlind must accept T and reject the other five.

import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, symlinkSync, cpSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import assert from "node:assert/strict";
import { CIR, REPO, compile, expectWitnessFail, witness } from "./kit.mjs";

const REJECTED = ["mixed_ord8", "mixed_ord4", "mixed_ord2", "pure_ord8", "pure_ord4"];

test("mixed_order points: prime-order T accepted, torsion sums rejected", { timeout: 180_000 }, async () => {
  const dir = mkdtempSync(join(tmpdir(), "mixed-order-"));
  symlinkSync(join(CIR, "node_modules"), join(dir, "node_modules"));
  cpSync(join(REPO, "reviews/SP-08-poc/mixed_order.mjs"), join(dir, "mixed_order.mjs"));
  const ran = spawnSync(process.execPath, ["mixed_order.mjs"], { cwd: dir, encoding: "utf8" });
  assert.equal(ran.status, 0, `${ran.stdout}\n${ran.stderr}`);
  assert.match(ran.stdout, /Q8 order 8/);
  assert.match(ran.stdout, /Q4 order 4/);
  assert.match(ran.stdout, /Q2 order 2/);
  assert.match(ran.stdout, /T in prime subgroup/);

  const built = compile(join(CIR, "lib/test/ecdh_check.circom"), join(dir, "ecdh"));
  const honest = JSON.parse(readFileSync(join(dir, "honest2.json"), "utf8"));
  await witness(built, honest);
  for (const name of REJECTED) {
    const input = JSON.parse(readFileSync(join(dir, `${name}.json`), "utf8"));
    await expectWitnessFail(built, input);
  }
});
