import assert from "node:assert/strict";
import { test } from "node:test";

import { feeCommit, flatOpening } from "../fee-flat.mjs";
import { LEVELS, fundsBind, fundsRead, halves, merkleRoot, sealListingBind } from "../funds-bind.mjs";
import { poseidon } from "../z1-domains.mjs";

const F = 100_000n;
const opening = { ...flatOpening(F), feePk: 1n, tX: 2n, tY: 3n, feeSalt: 4n, cfgVersion: 2n };
const path = Array.from({ length: LEVELS }, (_, i) => BigInt(i + 100));
const note = { sk: 7n, blinding: 8n, pathElements: path, index: 5n, opening, bindLo: 1n, bindHi: 2n };

test("sealListingBind matches the SDK's (packages/sdk-v3/src/v3/loans/offer-plan.ts:67-68)", () => {
  const got = Buffer.from(sealListingBind(`0x${"ab".repeat(32)}`, `0x${"0c".repeat(32)}`)).toString("hex");
  assert.equal(got, "b3eb03be4d82a8b72474b718562dbed97fe5ad94c29b15145250f0fae265f953");
});

test("halves reads bytes 16..32 as lo and 0..16 as hi, big-endian (halves.move:8-11)", () => {
  const b = Uint8Array.from({ length: 32 }, (_, i) => i);
  assert.deepEqual(halves(b), {
    lo: BigInt(`0x${Buffer.from(b.subarray(16)).toString("hex")}`),
    hi: BigInt(`0x${Buffer.from(b.subarray(0, 16)).toString("hex")}`),
  });
});

test("the funds bind moves with the seal bind and with the nonce", () => {
  const bind = sealListingBind(`0x${"ab".repeat(32)}`, `0x${"0c".repeat(32)}`);
  const a = fundsBind(bind, 5n);
  assert.deepEqual(fundsBind(bind, 5n), a);
  assert.notDeepEqual(fundsBind(bind, 6n), a);
  assert.notDeepEqual(fundsBind(sealListingBind(`0x${"ab".repeat(32)}`, `0x${"0d".repeat(32)}`), 5n), a);
  assert.ok(a.bindLo < 1n << 128n && a.bindHi < 1n << 128n);
});

test("a note of exactly 10 F proves, one unit under does not, and a zero note never does", async () => {
  const ok = await fundsRead({ ...note, amount: 10n * F });
  assert.equal(ok.ok, true);
  assert.equal(ok.publics[1], await feeCommit(opening));
  assert.deepEqual(ok.publics.slice(2), [1n, 2n]);
  assert.equal((await fundsRead({ ...note, amount: 10n * F - 1n })).ok, false);
  const free = { ...opening, feeBps: 0n, feeMin: 0n, feeMax: 0n };
  assert.equal((await fundsRead({ ...note, amount: 0n, opening: free })).ok, false);
});

test("the root is the depth-20 path of the note commitment", async () => {
  const H = await poseidon();
  const ok = await fundsRead({ ...note, amount: 10n * F });
  assert.equal(ok.publics[0], await merkleRoot(H([10n * F, H([7n]), 8n]), path, 5n));
  const two = await merkleRoot(9n, [1n, 2n], 1n);
  assert.equal(two, H([H([1n, 9n]), 2n]));
});
