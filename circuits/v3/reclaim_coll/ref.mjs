// Reference for circuits/v3/reclaim_coll/reclaim_coll.circom (A3 reply and reply 2, kind 17; Z1 freeze §3.7).

import { keccak_256 } from "@noble/hashes/sha3.js";
import { DOM, R, collLock, feeBundle, pkOf } from "../../../scripts/v3/spikes/crypto.mjs";

export const KIND = 17;
export const OUTPUTS = ["lock", "N", "nDummy", "loanKeyPub", "hOut", "hCtx"];
export const PUBLIC_ORDER = OUTPUTS;
export const SCALARS = [
  "loan_key",
  "collAmt",
  "borrowerSk",
  "collBlind",
  "outAmt",
  "outPk",
  "outB",
  "relayerField",
  "relayer_fee",
  "cfg_version",
  "encHash",
  "padPk0",
  "padBlind0",
  "padPk1",
  "padBlind1",
  "dummySeed",
  "base",
  "fee_bps",
  "fee_min",
  "fee_max",
  "fee_pk",
  "tX",
  "tY",
  "fee_salt",
  "eph",
  "q",
  "r",
  "fee_commit",
];
// essey_v3_config::domains::addr_field(@0x0): keccak256 of 32 zero bytes, mod R.
export const NO_RELAYER = 18569430475105882587588266137607568536673111973893317399460219858819262702947n;

// What move/v3/loan/tests/entry_kit.move `enc()` returns, four times: one per leaf the entry inserts (freeze §4).
export const KIT_ENCS = Array.from({ length: 4 }, () => new Uint8Array(128).fill(0x11));

const DEFAULTS = {
  loanKey: 32n,
  borrowerSk: 70n,
  collAmt: 400n,
  collBlind: 31n,
  outPk: 74n,
  outB: 75n,
  relayerField: NO_RELAYER,
  relayer_fee: 0n,
  encs: KIT_ENCS,
  padPk0: 81n,
  padBlind0: 82n,
  padPk1: 83n,
  padBlind1: 84n,
  dummySeed: 85n,
  base: 0n,
  bps: 0n,
  feeMin: 0n,
  feeMax: 0n,
  eph: 4n,
};

function uleb(n) {
  const out = [];
  for (; n >= 0x80; n >>>= 7) out.push((n & 0x7f) | 0x80);
  return [...out, n];
}

// rows::enc_hash in Move: the keccak256 digest of bcs(vector<vector<u8>>), read big-endian, mod r.
export function encHash(encs) {
  const bcs = [...uleb(encs.length), ...encs.flatMap((e) => [...uleb(e.length), ...e])];
  return BigInt(`0x${Buffer.from(keccak_256(Uint8Array.from(bcs))).toString("hex")}`) % R;
}

export function collNullifier(C, loanKey, lock) {
  return C.H([DOM.CNULL, loanKey, lock]);
}

export function dummyNullifier(C, seed) {
  return C.H([DOM.DUMMY, seed]);
}

// What the Move entry rebuilds: `m.fee_commit` is the commit the loan stored at open and
// `m.encHash` the hash of the ciphertexts it inserts.
export function reclaimCollCtx(C, m) {
  return C.H([
    KIND,
    m.loanKey,
    m.fee_commit,
    m.ephX,
    m.ephY,
    m.fee_ct,
    m.relayerField,
    m.relayer_fee,
    m.encHash,
  ]);
}

/** Poseidon5(17, out_note, fee_note, pad0, pad1): the four leaves `room_apply` inserts, in order. */
export function reclaimCollOut(C, m) {
  return C.H([KIND, m.outNote, m.fee_note, m.pad0, m.pad1]);
}

// Every public value recomputed from a witness input, the way reclaim-ref.mjs does for Reclaim.
export function reclaimCollRow(C, input) {
  const fee = feeBundle(C, {
    base: input.base,
    bps: input.fee_bps,
    feeMin: input.fee_min,
    feeMax: input.fee_max,
    eph: input.eph,
  });
  const lock = collLock(C, input.collAmt, input.loan_key, pkOf(C, input.borrowerSk), input.collBlind).note;
  const move = {
    loanKey: input.loan_key,
    outNote: C.H([input.outAmt, input.outPk, input.outB]),
    fee_commit: input.fee_commit,
    fee_note: fee.fee_note,
    pad0: C.H([0n, input.padPk0, input.padBlind0]),
    pad1: C.H([0n, input.padPk1, input.padBlind1]),
    ephX: fee.ephX,
    ephY: fee.ephY,
    fee_ct: fee.fee_ct,
    relayerField: input.relayerField,
    relayer_fee: input.relayer_fee,
    encHash: input.encHash,
  };
  const row = {
    lock,
    N: collNullifier(C, input.loan_key, lock),
    nDummy: dummyNullifier(C, input.dummySeed),
    loanKeyPub: input.loan_key,
    hOut: reclaimCollOut(C, move),
    hCtx: reclaimCollCtx(C, move),
  };
  return { row, move, fee };
}

export function reclaimCollCase(C, over = {}) {
  const v = { ...DEFAULTS, ...over };
  const fee = feeBundle(C, {
    base: v.base,
    bps: v.bps,
    feeMin: v.feeMin,
    feeMax: v.feeMax,
    eph: v.eph,
    cfg: v.cfg,
  });
  const input = {
    loan_key: v.loanKey,
    collAmt: v.collAmt,
    borrowerSk: v.borrowerSk,
    collBlind: v.collBlind,
    outAmt: v.outAmt ?? v.collAmt - fee.fee - v.relayer_fee,
    outPk: v.outPk,
    outB: v.outB,
    relayerField: v.relayerField,
    relayer_fee: v.relayer_fee,
    encHash: v.encHash ?? encHash(v.encs),
    padPk0: v.padPk0,
    padBlind0: v.padBlind0,
    padPk1: v.padPk1,
    padBlind1: v.padBlind1,
    dummySeed: v.dummySeed,
    ...fee.inputs,
  };
  const { row, move } = reclaimCollRow(C, input);
  return { input, row, fee, move, publics: OUTPUTS.map((k) => row[k]) };
}

// The bps37 case is the fee > 0 sentinel config (37, 0, 5%), with fee_max taken as 5% of the collateral.
export function reclaimCollCases(C) {
  const locked = { collAmt: 1_000_000n, loanKey: 0x1234n };
  const specs = {
    reclaim_fee_off: locked,
    reclaim_fee_bps37: { ...locked, bps: 37n, feeMin: 0n, feeMax: 50_000n },
    reclaim_fee_cap_bps1000: { ...locked, bps: 1000n, feeMin: 50n, feeMax: 1_000_000n },
    reclaim_zero_collateral: { ...locked, collAmt: 0n },
  };
  const cases = {};
  for (const [name, spec] of Object.entries(specs)) {
    const c = reclaimCollCase(C, spec);
    cases[name] = { input: c.input, publics: c.publics, move: c.move };
  }
  return cases;
}
