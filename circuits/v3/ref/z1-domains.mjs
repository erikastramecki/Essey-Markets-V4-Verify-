// Z1 interface freeze (/root/scopes/V3-PRIVACY-CYCLE3/Z1-INTERFACE-FREEZE.md): tags, Poseidon, Baby Jubjub.
// Poseidon is circomlibjs, which SP-02 matched to sui::poseidon::poseidon_bn254 on arities 1 to 16 (item-claim.mjs:2).

import { createRequire } from "node:module";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const require = createRequire(import.meta.url);
export const CIRCUITS = join(dirname(fileURLToPath(import.meta.url)), "..");
const { buildBabyjub, buildPoseidon } = require(join(CIRCUITS, "node_modules/circomlibjs"));

export const R = 21888242871839275222246405745257275088548364400416034343698204186575808495617n;
export const U64 = (1n << 64n) - 1n;

export function tagToField(tag) {
  let n = 0n;
  for (const ch of tag) {
    const byte = ch.charCodeAt(0);
    if (byte > 0x7f) throw new Error("domain tag is not ASCII");
    n = (n << 8n) + BigInt(byte);
  }
  if (n <= 0n || n >= R) throw new Error("domain tag is outside the field");
  return n;
}

export const DOM = {
  LOCK: tagToField("ess3/lock"),
  LNULL: tagToField("ess3/lnull"),
  DUMMY: tagToField("ess3/dummy"),
  FEE: tagToField("ess3/fee"),
  ROUND: tagToField("ess3/round"),
  TSALT: tagToField("ess3/tsalt"),
  TERMS: tagToField("ess3/terms"),
  TREST: tagToField("ess3/trest"),
  LOCKB: tagToField("ess3/lockb"),
};

/** Tags the Z1 circuits read; LOCKB since ruling R5 (loan_settle and loan_refi check an offer's lock blind). */
export const CIRCUIT_TAGS = { DOM_TERMS: "ess3/terms", DOM_TREST: "ess3/trest", DOM_LOCKB: "ess3/lockb" };

let poseidonP;
export function poseidon() {
  poseidonP ??= buildPoseidon().then((h) => (xs) => h.F.toObject(h(xs.map((x) => BigInt(x)))));
  return poseidonP;
}

let babyP;
export function babyjub() {
  babyP ??= buildBabyjub();
  return babyP;
}

export function assertU64(x, what) {
  if (typeof x !== "bigint" || x < 0n || x > U64) throw new Error(`${what} is not a u64`);
}

export function assertField(x, what) {
  if (typeof x !== "bigint" || x < 0n || x >= R) throw new Error(`${what} is not a field element`);
}
