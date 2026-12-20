import assert from "node:assert/strict";
import { test } from "node:test";

import { constantLeaf, deriveNoteKey, drawDummySeed, dummyNull, padFromSeed, padLeaf } from "../pad.mjs";
import { DOM, poseidon } from "../z1-domains.mjs";

const seed = Uint8Array.from({ length: 32 }, (_, i) => i + 1);

test("deriveNoteKey matches the SDK's (vector from packages/sdk-v3/src/v3/notes/derive.ts, index 7)", () => {
  assert.deepEqual(deriveNoteKey(seed, 7), {
    sk: 20495890343669347355445319969384493794177100215006351731343603735060623843293n,
    blinding: 3739635568867834194166667999848397587245251612453895483840125651348108316013n,
  });
});

test("a pad leaf is the zero note of a derived key, so the wallet finds it on recovery", async () => {
  const H = await poseidon();
  const p = await padFromSeed(seed, 7);
  const k = deriveNoteKey(seed, 7);
  assert.equal(p.pk, H([k.sk]));
  assert.equal(p.leaf, H([0n, H([k.sk]), k.blinding]));
  assert.equal(await padLeaf(p.pk, p.blinding), p.leaf);
});

test("pads from different indices differ and none is the constant leaf", async () => {
  const leaves = await Promise.all([0, 1, 2, 3].map(async (i) => (await padFromSeed(seed, i)).leaf));
  assert.equal(new Set(leaves).size, 4);
  assert.equal(leaves.includes(await constantLeaf()), false);
});

test("a dummy nullifier is Poseidon2(DOM_DUMMY, seed), and two draws differ", async () => {
  const H = await poseidon();
  const [s0, s1] = [drawDummySeed(), drawDummySeed()];
  assert.equal(await dummyNull(s0), H([DOM.DUMMY, s0]));
  assert.notEqual(await dummyNull(s0), await dummyNull(s1));
});
