// Reference for circuits/v3/lib/pad.circom (Z1 D15) and the pad draw from the note path.

import { randomBytes } from "node:crypto";

import { blake2b } from "@noble/hashes/blake2.js";

import { DOM, R, poseidon } from "./z1-domains.mjs";

function seedField(seed, tag, index) {
  if (seed.length !== 32) throw new Error("seed is not 32 bytes");
  const i = new Uint8Array(8);
  new DataView(i.buffer).setBigUint64(0, BigInt(index));
  const d = blake2b(Uint8Array.from([...seed, ...Buffer.from(tag, "utf8"), ...i]), { dkLen: 64 });
  return BigInt(`0x${Buffer.from(d).toString("hex")}`) % R;
}

/** `packages/sdk-v3/src/v3/notes/derive.ts:25-32` `deriveNoteKey`, the path pads are drawn from. */
export const deriveNoteKey = (seed, index) => ({
  sk: seedField(seed, "ess3/notekey", index),
  blinding: seedField(seed, "ess3/noteblind", index),
});

export async function padLeaf(pk, blinding) {
  const H = await poseidon();
  return H([0n, pk, blinding]);
}

/** A pad for note index `index`: Note(0, Poseidon1(sk), blinding), which the wallet recognises on recovery. */
export async function padFromSeed(seed, index) {
  const H = await poseidon();
  const { sk, blinding } = deriveNoteKey(seed, index);
  const pk = H([sk]);
  return { pk, blinding, leaf: await padLeaf(pk, blinding) };
}

export async function dummyNull(seed) {
  const H = await poseidon();
  return H([DOM.DUMMY, seed]);
}

export const drawDummySeed = () => BigInt(`0x${randomBytes(32).toString("hex")}`) % R;

export async function constantLeaf() {
  const H = await poseidon();
  return H([0n, 0n, 0n]);
}
