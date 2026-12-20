// Reference for circuits/v3/item_claim/item_claim.circom.
// Poseidon is circomlibjs, which SP-02 showed matches sui::poseidon::poseidon_bn254
// on arities 1 through 16. roomField is the sale_key (E-2, E-34).

import { createRequire } from "node:module";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const require = createRequire(import.meta.url);
const REPO = join(dirname(fileURLToPath(import.meta.url)), "../../..");
const { buildPoseidon } = require(join(REPO, "circuits/v3/node_modules/circomlibjs"));

export const R = 21888242871839275222246405745257275088548364400416034343698204186575808495617n;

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

export const DOM_ITEM = tagToField("ess3/item");
export const DOM_ISALT = tagToField("ess3/isalt");
export const DOM_INULL = tagToField("ess3/inull");

export function fieldOfAddress(addr) {
  const n = BigInt(addr);
  if (n < 0n) throw new Error("address must be non-negative");
  return n % R;
}

let poseidonP;
export function poseidon() {
  if (!poseidonP) {
    poseidonP = buildPoseidon().then((poseidonFn) => {
      return (xs) => poseidonFn.F.toObject(poseidonFn(xs.map((x) => BigInt(x))));
    });
  }
  return poseidonP;
}

export async function winnerSalt(ns) {
  const H = await poseidon();
  return H([DOM_ISALT, ns]);
}

// C §4.6 no-winner claim salt. Different from sellerItemFallback.
export async function sellerNoWinnerSalt(sellerSecret, roomField) {
  const H = await poseidon();
  return H([DOM_ISALT, sellerSecret, roomField]);
}

export async function sellerFallbackSalt(sellerSecret) {
  const H = await poseidon();
  return H([DOM_ISALT, sellerSecret]);
}

export async function itemClaim(args) {
  const H = await poseidon();
  const claimPk = H([args.claimSk]);
  const itemClaimC = H([DOM_ITEM, claimPk, args.claimSalt]);
  const Ni = H([DOM_INULL, args.claimSk, args.roomField]);
  const hCtx = H([args.roomField, args.recipientField, args.relayerField]);
  return { claimPk, itemClaimC, Ni, hCtx };
}
