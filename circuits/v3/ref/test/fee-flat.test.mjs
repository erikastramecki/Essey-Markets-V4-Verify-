import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { test } from "node:test";

import { feeCommit, feeFlat, flatOpening, minBase } from "../fee-flat.mjs";
import { CIRCUITS, DOM, poseidon } from "../z1-domains.mjs";

const F = 100_000n;
const flat = flatOpening(F);

test("a live flat config charges exactly F at three different bases", () => {
  for (const base of [minBase(F), 37n * F + 3n, (1n << 63n) + 5n])
    assert.deepEqual(feeFlat({ on: 1n, base, ...flat }), { ok: true, fee: F });
});

test("rate flag 0 charges 0 whatever min and max say, and on = 0 charges 0", () => {
  assert.deepEqual(feeFlat({ on: 1n, base: 5n, feeBps: 0n, feeMin: 9n, feeMax: 70n }), { ok: true, fee: 0n });
  assert.deepEqual(feeFlat({ on: 0n, base: 1n, ...flat }), { ok: true, fee: 0n });
});

test("a base under 10 F has no witness; exactly 10 F has one", () => {
  assert.equal(feeFlat({ on: 1n, base: minBase(F) - 1n, ...flat }).ok, false);
  assert.equal(feeFlat({ on: 1n, base: minBase(F), ...flat }).ok, true);
});

test("a live rate-shaped config (min != max) and a rate over the cap have no witness", () => {
  assert.equal(feeFlat({ on: 1n, base: 10n ** 12n, feeBps: 50n, feeMin: 0n, feeMax: F }).ok, false);
  assert.equal(feeFlat({ on: 1n, base: 10n ** 12n, feeBps: 1001n, feeMin: F, feeMax: F }).ok, false);
  assert.equal(feeFlat({ on: 2n, base: 10n ** 12n, ...flat }).ok, false);
});

test("the commit is Poseidon9 with DOM_FEE first", async () => {
  const H = await poseidon();
  const o = { ...flat, feePk: 11n, tX: 12n, tY: 13n, feeSalt: 14n, cfgVersion: 3n };
  assert.equal(await feeCommit(o), H([DOM.FEE, 1n, F, F, 11n, 12n, 13n, 14n, 3n]));
});

test("fee_flat.circom keeps FeeLane's note, ciphertext and commit lines term for term", () => {
  const lines = (f) =>
    readFileSync(join(CIRCUITS, "lib", f), "utf8")
      .split("\n")
      .filter((l) => /^\s+(rFee|note|ctBlind|commit|ecdh)\./.test(l) || /fee_(note|ct) <==/.test(l));
  const flatLines = lines("fee_flat.circom");
  assert.equal(flatLines.length, 23);
  assert.deepEqual(flatLines, lines("fee_lane.circom"));
});
