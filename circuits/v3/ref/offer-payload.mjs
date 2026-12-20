// Z1 PRV-28 B+C: an offer (or bid) is a plain pool::transfer whose first output is a Lock5 leaf. Its four
// 128-byte ciphertexts (pool.move:35, enforced by enc_ok at :719) carry the counterparty's payload in slots 0 and 2
// and the owner's lock recovery in slot 3; slot 1 is the ordinary change box. Each box is the SDK note box
// (packages/sdk-v3/src/v3/notes/opening.ts:47-54) under its own HKDF label, so an outsider sees what a transfer shows.

import { randomBytes } from "node:crypto";

import { xchacha20poly1305 } from "@noble/ciphers/chacha.js";
import { secp256k1 } from "@noble/curves/secp256k1.js";
import { hkdf } from "@noble/hashes/hkdf.js";
import { sha256 } from "@noble/hashes/sha2.js";

import { feeFlat } from "./fee-flat.mjs";
import { offerBlind } from "./lock5.mjs";
import { DOM, assertField, assertU64, babyjub, poseidon } from "./z1-domains.mjs";

export const ENC_BYTES = 128;
const EPH = 33;
const NONCE = 24;
const MAC = 16;
export const PLAIN = ENC_BYTES - EPH - NONCE - MAC;
export const PAYLOAD_BYTES = 104;
const SPLIT = PLAIN;
const INDEX_MAX = 1n << 56n;
export const NOW_STEP_S = 15n;
export const INFO = { offer: "ess3/offer-enc/v1", lockRec: "ess3/lock-rec/v1", noteV1: "ess3/note-enc/v1" };
export const SLOT = { partA: 0, change: 1, partB: 2, recovery: 3 };

function be(x, n) {
  if (x < 0n || x >= 1n << BigInt(8 * n)) throw new Error(`value does not fit ${n} bytes`);
  return Uint8Array.from({ length: n }, (_, i) => Number((x >> BigInt(8 * (n - 1 - i))) & 0xffn));
}

const num = (b) => (b.length === 0 ? 0n : BigInt(`0x${Buffer.from(b).toString("hex")}`));
const cat = (...parts) => Uint8Array.from(parts.flatMap((p) => [...p]));

/** pk (32) ‖ ns (32) ‖ aux (32) ‖ unlock_s (u64): 104 bytes, big-endian. aux is the packed enc point or the bid amount. */
export function packPayload({ ownerPk, ns, aux, unlockS }) {
  assertField(ownerPk, "ownerPk");
  assertField(ns, "ns");
  assertU64(unlockS, "unlock_s");
  if (aux.length !== 32) throw new Error("aux is not 32 bytes");
  return cat(be(ownerPk, 32), be(ns, 32), aux, be(unlockS, 8));
}

export function unpackPayload(p) {
  if (p.length !== PAYLOAD_BYTES) return null;
  const out = { ownerPk: num(p.subarray(0, 32)), ns: num(p.subarray(32, 64)), aux: p.slice(64, 96) };
  try {
    assertField(out.ownerPk, "ownerPk");
    assertField(out.ns, "ns");
  } catch {
    return null;
  }
  return { ...out, unlockS: num(p.subarray(96, 104)) };
}

/** Part A is bytes 0..55 of the payload; part B is bytes 55..104 then six zero bytes. */
export const splitPayload = (p) => [
  p.slice(0, SPLIT),
  cat(p.subarray(SPLIT), new Uint8Array(2 * PLAIN - PAYLOAD_BYTES)),
];

export function joinPayload(a, b) {
  if (a.length !== PLAIN || b.length !== PLAIN) return null;
  if (b.subarray(PAYLOAD_BYTES - SPLIT).some((x) => x !== 0)) return null;
  return cat(a, b.subarray(0, PAYLOAD_BYTES - SPLIT));
}

/** amount (u64) ‖ field (32) ‖ unlock_s (u64) ‖ note index (7 bytes): 55 bytes, sealed to the owner's own note key. */
export function packRecovery({ amount, field, unlockS, index }) {
  assertU64(amount, "amount");
  assertField(field, "field");
  assertU64(unlockS, "unlock_s");
  if (index < 0n || index >= INDEX_MAX) throw new Error("index does not fit 7 bytes");
  return cat(be(amount, 8), be(field, 32), be(unlockS, 8), be(index, 7));
}

export function unpackRecovery(p) {
  if (p.length !== PLAIN) return null;
  const field = num(p.subarray(8, 40));
  try {
    assertField(field, "field");
  } catch {
    return null;
  }
  return {
    amount: num(p.subarray(0, 8)),
    field,
    unlockS: num(p.subarray(40, 48)),
    index: num(p.subarray(48, 55)),
  };
}

/** circomlibjs packPoint: y little-endian, bit 255 set when x > (p-1)/2. */
export async function packEncPoint(x, y) {
  const bj = await babyjub();
  return bj.packPoint([bj.F.e(x), bj.F.e(y)]);
}

export async function unpackEncPoint(aux) {
  const bj = await babyjub();
  const P = bj.unpackPoint(Uint8Array.from(aux));
  if (!P || !bj.inSubgroup(P)) return null;
  return { x: bj.F.toObject(P[0]), y: bj.F.toObject(P[1]) };
}

export const packAmount = (amount) => (assertU64(amount, "amount"), cat(new Uint8Array(24), be(amount, 8)));

export const unpackAmount = (aux) =>
  aux.subarray(0, 24).some((x) => x !== 0) ? null : num(aux.subarray(24));

const boxKey = (shared, info) => hkdf(sha256, shared, undefined, new TextEncoder().encode(info), 32);
const sharedX = (secret, pub) => secp256k1.getSharedSecret(secret, pub, true).slice(1);

export function sealBox(plain, recvPub, info) {
  if (plain.length !== PLAIN) throw new Error("a box carries exactly 55 bytes");
  const eph = secp256k1.utils.randomSecretKey();
  const nonce = randomBytes(NONCE);
  const ct = xchacha20poly1305(boxKey(sharedX(eph, recvPub), info), nonce).encrypt(plain);
  return cat(secp256k1.getPublicKey(eph, true), nonce, ct);
}

export function openBox(enc, recvSecret, info) {
  if (enc.length !== ENC_BYTES) return null;
  try {
    const key = boxKey(sharedX(recvSecret, enc.subarray(0, EPH)), info);
    return xchacha20poly1305(key, enc.subarray(EPH, EPH + NONCE)).decrypt(enc.subarray(EPH + NONCE));
  } catch {
    return null;
  }
}

/** opening.ts:114-117: what an ordinary transfer puts in its fee and pad slots. */
export const fillerEnc = () =>
  cat(secp256k1.getPublicKey(secp256k1.utils.randomSecretKey(), true), randomBytes(ENC_BYTES - EPH));

/** The four encs of an offer transfer, in leaf order (out0, out1, fee_note, pad). */
export function offerEncs({ payload, changeEnc, recovery, counterpartyPub, ownPub }) {
  const [a, b] = splitPayload(payload);
  return [
    sealBox(a, counterpartyPub, INFO.offer),
    changeEnc,
    sealBox(b, counterpartyPub, INFO.offer),
    sealBox(recovery, ownPub, INFO.lockRec),
  ];
}

export function readOffer(encs, recvSecret) {
  if (encs.length !== 4) return null;
  const a = openBox(encs[SLOT.partA], recvSecret, INFO.offer);
  const b = openBox(encs[SLOT.partB], recvSecret, INFO.offer);
  const joined = a && b && joinPayload(a, b);
  return joined ? unpackPayload(joined) : null;
}

/** R1's per-offer keys (essey.ts:3263-3276) from the reserved note index's (sk, blinding); b is new (ruling R5). */
export async function offerKeys(sk, blinding) {
  const H = await poseidon();
  const bj = await babyjub();
  const ns = H([sk, blinding, 3n]);
  const encSk = H([sk, blinding, 6n]) >> 2n;
  const P = bj.mulPointEscalar(bj.Base8, encSk);
  const enc = { x: bj.F.toObject(P[0]), y: bj.F.toObject(P[1]) };
  return { ownerPk: H([sk]), ns, b: await offerBlind(ns, enc.x, enc.y), encSk, enc };
}

/** A bid's lock blind: no ECDH reads a bid key (sale_settle.circom:70-83, :118-134 at dd94ea49e), so only ns. */
export async function lockBlind(ns) {
  const H = await poseidon();
  return H([DOM.LOCKB, ns]);
}

/** The first 15 s grid second strictly after the deadline (loan settle_by_ms, room finish_by_ms). */
export const unlockAfter = (deadlineMs) => (deadlineMs / 1000n / NOW_STEP_S + 1n) * NOW_STEP_S;

/** Condition 4, borrower side: an on-time reclaim must be impossible while a settle is still possible. */
export const acceptUnlock = (unlockS, deadlineMs) => unlockS * 1000n > deadlineMs;

/** Reclaim's lane: FeeFlat with on = (now_s < unlock_s) and base = the lock amount, so the bond is F or 0. */
export const reclaimFee = ({ nowS, unlockS, amount, opening }) =>
  feeFlat({ on: nowS < unlockS ? 1n : 0n, base: amount, ...opening });
