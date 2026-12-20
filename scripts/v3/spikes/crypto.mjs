import { createRequire } from "node:module";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const require = createRequire(import.meta.url);
const REPO = join(dirname(fileURLToPath(import.meta.url)), "../../..");
const { buildPoseidon, buildBabyjub } = require(join(REPO, "circuits/v3/node_modules/circomlibjs"));

export const REPO_ROOT = REPO;
export const R = 21888242871839275222246405745257275088548364400416034343698204186575808495617n;

export function tag(s) {
  let n = 0n;
  for (const c of s) n = (n << 8n) + BigInt(c.charCodeAt(0));
  return n;
}

export const DOM = {
  LOCK: tag("ess3/lock"),
  LNULL: tag("ess3/lnull"),
  RESID: tag("ess3/resid"),
  RBLIND: tag("ess3/rblind"),
  BID: tag("ess3/bid"),
  BOUNDS: tag("ess3/bounds"),
  SELLER: tag("ess3/seller"),
  SBLIND: tag("ess3/sblind"),
  ITEM: tag("ess3/item"),
  ISALT: tag("ess3/isalt"),
  INULL: tag("ess3/inull"),
  DUMMY: tag("ess3/dummy"),
  FEE: tag("ess3/fee"),
  FBLIND: tag("ess3/fblind"),
  ACT: tag("ess3/act"),
  ROUND: tag("ess3/round"),
  OFFER: tag("ess3/offer"),
  REQ: tag("ess3/req"),
  TSALT: tag("ess3/tsalt"),
  LBLIND: tag("ess3/lblind"),
  LOCK_COLL: tag("ess3/lockcoll"),
  A1: tag("ess3/a1"),
  A2: tag("ess3/a2"),
  A2O: tag("ess3/a2o"),
  A2D: tag("ess3/a2d"),
  A3: tag("ess3/a3"),
  A6: tag("ess3/a6"),
  A6O: tag("ess3/a6o"),
  A6D: tag("ess3/a6d"),
  A6P: tag("ess3/a6p"),
  JS: tag("ess3/js"),
  JSO: tag("ess3/jso"),
  DEP: tag("ess3/dep"),
  BLIND: tag("ess3/blind"),
  HEALTH: tag("ess3/health"),
  PRICE: tag("ess3/price"),
  CL: tag("ess3/colllock"),
  KPR: tag("ess3/kpr"),
  SALEKEY: tag("ess3/salekey"),
  CNULL: tag("ess3/cnull"),
};

export async function loadCrypto() {
  const poseidon = await buildPoseidon();
  const baby = await buildBabyjub();
  const H = (xs) => poseidon.F.toObject(poseidon(xs.map((x) => BigInt(x))));
  const mul = (point, scalar) => {
    const p = baby.mulPointEscalar(point, BigInt(scalar));
    const out = [baby.F.toObject(p[0]), baby.F.toObject(p[1])];
    out.point = p;
    return out;
  };
  const add = (a, b) => (BigInt(a) + BigInt(b)) % R;
  return { poseidon, baby, H, mul, add, Base8: baby.Base8 };
}

export function feeMath(base, bps, feeMin, feeMax) {
  base = BigInt(base);
  bps = BigInt(bps);
  feeMin = BigInt(feeMin);
  feeMax = BigInt(feeMax);
  const prod = base * bps;
  const q = prod / 10000n;
  const r = prod % 10000n;
  const cap = feeMax < base ? feeMax : base;
  const lo = feeMin < cap ? feeMin : cap;
  let clamped = q;
  if (q < lo) clamped = lo;
  else if (cap < q) clamped = cap;
  const fee = bps === 0n ? 0n : clamped;
  return { q, r, fee };
}

export function feeBundle(C, { base, bps = 0n, feeMin = 0n, feeMax = 0n, eph = 4n, cfg = 1n }) {
  const T = C.mul(C.Base8, 9n);
  const feePk = C.H([3n]);
  const feeSalt = 11n;
  const { q, r, fee } = feeMath(base, bps, feeMin, feeMax);
  const E = C.mul(C.Base8, eph);
  const S = C.mul(T.point, eph);
  const fee_commit = C.H([DOM.FEE, bps, feeMin, feeMax, feePk, T[0], T[1], feeSalt, cfg]);
  const fee_note = C.H([fee, feePk, C.H([DOM.FBLIND, S[0]])]);
  const fee_ct = C.add(fee, C.H([DOM.FBLIND, S[0], 1n]));
  return {
    fee,
    q,
    r,
    fee_commit,
    fee_note,
    fee_ct,
    ephX: E[0],
    ephY: E[1],
    Sx: S[0],
    T,
    feePk,
    cfg,
    inputs: {
      base,
      fee_bps: bps,
      fee_min: feeMin,
      fee_max: feeMax,
      fee_pk: feePk,
      tX: T[0],
      tY: T[1],
      fee_salt: feeSalt,
      cfg_version: cfg,
      eph,
      q,
      r,
      fee_commit,
    },
  };
}

export function emptyAt(C, level) {
  let z = 0n;
  for (let i = 0; i < level; i++) z = C.H([z, z]);
  return z;
}

export function twoLeaf(C, leaf0, leaf1, levels) {
  const path0 = [leaf1];
  const path1 = [leaf0];
  let node = C.H([leaf0, leaf1]);
  for (let k = 1; k < levels; k++) {
    const sib = emptyAt(C, k);
    path0.push(sib);
    path1.push(sib);
    node = C.H([node, sib]);
  }
  return { root: node, path0, path1, idx0: 0n, idx1: 1n };
}

export function pkOf(C, sk) {
  return C.H([sk]);
}

export function commitmentOf(C, amount, sk, blinding) {
  return C.H([amount, pkOf(C, sk), blinding]);
}

export function nullifierOf(C, commitment, sk, idx) {
  const sig = C.H([sk, commitment, idx]);
  return C.H([commitment, idx, sig]);
}

export function joinSplit(C, levels, a0, sk0, b0, a1, sk1, b1) {
  const c0 = commitmentOf(C, a0, sk0, b0);
  const c1 = commitmentOf(C, a1, sk1, b1);
  const tree = twoLeaf(C, c0, c1, levels);
  return {
    root: tree.root,
    n0: nullifierOf(C, c0, sk0, tree.idx0),
    n1: nullifierOf(C, c1, sk1, tree.idx1),
    inAmount: [a0, a1],
    inPrivateKey: [sk0, sk1],
    inBlinding: [b0, b1],
    inPathIndices: [tree.idx0, tree.idx1],
    inPathElements: [tree.path0, tree.path1],
  };
}

export function interest(principal, rate, termMs) {
  principal = BigInt(principal);
  rate = BigInt(rate);
  termMs = BigInt(termMs);
  const q_term = termMs / 1000n;
  const r_term = termMs % 1000n;
  const num = principal * rate * q_term;
  const D = 315360000000n;
  const numAdj = num + D - 1n;
  const q_intr = numAdj / D;
  const r_intr = numAdj % D;
  return { q_term, r_term, q_intr, r_intr, owed: principal + q_intr, term_s: q_term };
}

export function valueAt(amount, price, cDec, lDec, expo) {
  const n = BigInt(amount) * BigInt(price) * 10n ** BigInt(lDec);
  const d = 10n ** (BigInt(cDec) + BigInt(expo));
  const q = n / d;
  const r = n % d;
  return { q, r, v: q };
}

export function collFor(value, price, cDec, lDec, expo) {
  const num = BigInt(value) * 10n ** (BigInt(cDec) + BigInt(expo));
  const den = BigInt(price) * 10n ** BigInt(lDec);
  const q = num / den;
  const r = num % den;
  return { q, r, out: q };
}

export function lock4(C, field, ownerPk, ns, amount, b) {
  const pk = C.H([DOM.LOCK, field, ownerPk, C.H([ns])]);
  const lock = C.H([amount, pk, b]);
  return { lock, N: C.H([DOM.LNULL, ns, lock]) };
}

export function collLock(C, amt, loanKey, borrowerPk, blind) {
  const lockPk = C.H([DOM.LOCK_COLL, loanKey, borrowerPk, 0n]);
  return { lockPk, note: C.H([amt, lockPk, blind]) };
}

export function point(C, scalar) {
  return C.mul(C.Base8, scalar);
}

export const ser = (v) => {
  if (typeof v === "bigint") return v.toString();
  if (Array.isArray(v)) return v.map(ser);
  if (v && typeof v === "object") {
    const o = {};
    for (const [k, val] of Object.entries(v)) o[k] = ser(val);
    return o;
  }
  return v;
};
