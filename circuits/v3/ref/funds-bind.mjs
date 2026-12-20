// Reference for funds_read, kind 31 (Z1 D9, D10; PRV-22 A/A): "held a note of at least 10 * F", F the fee_min of the
// config opening the policy reads, bound to one Seal read by the pass's bind and nonce.

import { blake2b } from "@noble/hashes/blake2.js";

import { feeCommit } from "./fee-flat.mjs";
import { assertU64, poseidon } from "./z1-domains.mjs";

const SEAL_LIST = "essey-v3/seal/list";
const SEAL_FUNDS = "essey-v3/seal/funds";
export const LEVELS = 20;

const ascii = (s) => Buffer.from(s, "ascii");
const blake256 = (bytes) => blake2b(Uint8Array.from(bytes), { dkLen: 32 });
const addr = (id) => Buffer.from(BigInt(id).toString(16).padStart(64, "0"), "hex");
const beNum = (b) => BigInt(`0x${Buffer.from(b).toString("hex")}`);

function u256le(x) {
  const out = new Uint8Array(32);
  for (let i = 0; i < 32; i++) out[i] = Number((x >> BigInt(8 * i)) & 0xffn);
  return out;
}

/** `membership.move:189-194` `seal_listing(room, viewer).bind`. */
export const sealListingBind = (room, viewer) =>
  blake256([...ascii(SEAL_LIST), ...addr(room), ...addr(viewer)]);

/** `halves.move:8-11`: lo is bytes 16..32 and hi bytes 0..16, each read big-endian. */
export const halves = (b32) => ({ lo: beNum(b32.subarray(16, 32)), hi: beNum(b32.subarray(0, 16)) });

/** blake2b256("essey-v3/seal/funds" ‖ seal bind ‖ bcs(nonce: u256)), split by `halves`. */
export function fundsBind(sealBind, nonce) {
  if (sealBind.length !== 32) throw new Error("the seal bind is not 32 bytes");
  const digest = blake256([...ascii(SEAL_FUNDS), ...sealBind, ...u256le(nonce)]);
  const { lo, hi } = halves(digest);
  return { bindLo: lo, bindHi: hi };
}

/** `merkle.circom:8-31`: bit i of index set puts pathElements[i] on the left. */
export async function merkleRoot(leaf, pathElements, index) {
  const H = await poseidon();
  let node = leaf;
  pathElements.forEach((sib, i) => {
    node = (index >> BigInt(i)) & 1n ? H([sib, node]) : H([node, sib]);
  });
  return node;
}

/** The funds_read relation: the publics it proves, in order, or why no witness exists. */
export async function fundsRead({ amount, sk, blinding, pathElements, index, opening, bindLo, bindHi }) {
  assertU64(amount, "amount");
  assertU64(opening.feeMin, "fee_min");
  if (pathElements.length !== LEVELS) return { ok: false, error: "the path is not 20 levels" };
  if (amount === 0n) return { ok: false, error: "a zero note proves nothing" };
  if (amount < 10n * opening.feeMin) return { ok: false, error: "the note is under the floor" };
  const H = await poseidon();
  const root = await merkleRoot(H([amount, H([sk]), blinding]), pathElements, index);
  return { ok: true, publics: [root, await feeCommit(opening), bindLo, bindHi] };
}
