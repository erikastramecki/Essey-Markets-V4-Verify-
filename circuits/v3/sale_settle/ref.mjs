// Reference for circuits/v3/sale_settle/sale_settle.circom (Z1 freeze §3.5). Poseidon and Baby Jubjub are
// circomlibjs through crypto.mjs. saleModel mirrors every constraint but EcdhBlind's point checks.

import { createRequire } from "node:module";
import { DOM, R, pkOf } from "../../../scripts/v3/spikes/crypto.mjs";
import { feeFlat } from "../ref/fee-flat.mjs";
import {
  ENCS,
  LEVELS,
  NOW_S,
  dummyNull,
  encHash,
  feeCommitOf,
  flatBundle,
  isU64,
  laneOf,
  lock5,
  merkleRoot,
  padLeaf,
  treeWith,
} from "../reclaim/reclaim-ref.mjs";

const { keccak256 } = createRequire(import.meta.url)("../node_modules/js-sha3");

export const VERSION = 4n;
export const SALE_KEY = 0x5a1e0001n;
// The address move/v3/pool/tests/harness.move names RELAYER.
export const RELAYER = "0xe1a7";
// relayer_fee is fixed to 0 and relayerField bound as given: finish rebuilds hCtx with NO_RELAYER and fee 0.
export const NO_RELAYER = "0x0";

export const ARRAYS = ["lockPath"];
export const SCALARS = [
  "price",
  "postSalt",
  "roomField",
  "sellerPk",
  "sellerSecret",
  "amount_w",
  "ownerPk_w",
  "ns_w",
  "b_w",
  "unlock_w",
  "lockIndex",
  "root",
  "padPk",
  "padBlind",
  "dummySeed",
  "relayerField",
  "relayer_fee",
  "encHash",
  "base",
  "fee_bps",
  "fee_min",
  "fee_max",
  "fee_pk",
  "tX",
  "tY",
  "fee_salt",
  "cfg_version",
  "eph",
  "q",
  "r",
  "fee_commit",
];
export const PUBLICS = ["rootOut", "nLock", "nDummy", "hCtx", "hOut"];
export const OUTPUTS = ["sellerOut", "feeOut", "changeNote", "itemClaimC", "pad", "ephX", "ephY", "feeCt"];

// essey_v3_config::domains::addr_field: keccak256 of the 32 address bytes, mod R.
export function addrField(address) {
  const hex = address.replace(/^0x/i, "").padStart(64, "0");
  if (!/^[0-9a-fA-F]{64}$/.test(hex)) throw new Error(`${address} is not a 32-byte address`);
  return BigInt(`0x${keccak256(Buffer.from(hex, "hex"))}`) % R;
}

/** sale_room.move's posted_commit. */
export function postedCommit(C, price, postSalt) {
  return C.H([DOM.BID, price, postSalt]);
}

export function sellerCommit(C, sellerPk, sellerSecret) {
  return C.H([DOM.SELLER, sellerPk, C.H([sellerSecret])]);
}

/** A bid: a Lock5 leaf under the room's field, made by js4 with outPk0 = lockPk (freeze D15). */
export function bidLock(C, roomField, bid) {
  return lock5(C, { field: roomField, ownerPk: pkOf(C, bid.sk), ...bid });
}

export const DEFAULT_BID = { sk: 2001n, ns: 3001n, b: 4001n, amount: 300n, unlockS: NOW_S + 900n };

export function saleInput(C, o = {}) {
  const roomField = o.roomField ?? SALE_KEY;
  const price = o.price ?? 250n;
  const bid = { ...DEFAULT_BID, ...o.bid };
  const lock = bidLock(C, roomField, bid);
  const tree = treeWith(C, lock.lock, o.index, o.others);
  const fee = flatBundle(C, {
    on: 1n,
    base: price,
    bps: o.bps,
    feeMin: o.feeMin,
    feeMax: o.feeMax,
    eph: o.eph,
  });
  return {
    price,
    postSalt: o.postSalt ?? 98n,
    roomField,
    sellerPk: pkOf(C, o.sellerSk ?? 95n),
    sellerSecret: o.sellerSecret ?? 96n,
    amount_w: bid.amount,
    ownerPk_w: pkOf(C, bid.sk),
    ns_w: bid.ns,
    b_w: bid.b,
    unlock_w: bid.unlockS,
    lockIndex: tree.lockIndex,
    lockPath: tree.lockPath,
    root: tree.root,
    padPk: o.padPk ?? 87n,
    padBlind: o.padBlind ?? 88n,
    dummySeed: o.dummySeed ?? 89n,
    relayerField: addrField(o.relayer ?? NO_RELAYER),
    relayer_fee: o.relayerFee ?? 0n,
    encHash: o.encHash ?? encHash(o.encs ?? ENCS),
    ...fee.inputs,
  };
}

const refuse = (error) => ({ ok: false, error });

export function saleModel(C, x) {
  for (const k of ["price", "amount_w", "unlock_w", "base", "fee_min", "fee_max"])
    if (!isU64(x[k])) return refuse(`${k} is not a u64`);
  if (x.lockIndex < 0n || x.lockIndex >= 1n << BigInt(LEVELS)) return refuse("lockIndex is over the depth");
  const w = lock5(C, {
    field: x.roomField,
    ownerPk: x.ownerPk_w,
    ns: x.ns_w,
    amount: x.amount_w,
    b: x.b_w,
    unlockS: x.unlock_w,
  });
  if (merkleRoot(C, w.lock, x.lockIndex, x.lockPath) !== x.root)
    return refuse("the bid lock is not under root");
  if (x.base !== x.price) return refuse("base is not the price");
  if (x.q !== 0n || x.r !== 0n) return refuse("q and r are not 0");
  const fee = feeFlat({ on: 1n, base: x.base, feeBps: x.fee_bps, feeMin: x.fee_min, feeMax: x.fee_max });
  if (!fee.ok) return refuse(fee.error);
  if (feeCommitOf(C, x) !== x.fee_commit) return refuse("fee_commit does not open");
  const sellerAmt = x.price - fee.fee;
  const change = x.amount_w - x.price;
  if (!isU64(sellerAmt)) return refuse("the seller amount is not a u64");
  if (!isU64(change)) return refuse("the bid does not cover the price");
  if (x.relayer_fee !== 0n) return refuse("relayer_fee is not 0");
  const lane = laneOf(C, x, fee.fee);
  const out = {
    sellerOut: C.H([sellerAmt, x.sellerPk, C.H([DOM.SBLIND, x.sellerSecret, x.roomField])]),
    feeOut: lane.fee_note,
    changeNote: C.H([change, x.ownerPk_w, C.H([DOM.RBLIND, x.ns_w])]),
    itemClaimC: C.H([DOM.ITEM, x.ownerPk_w, C.H([DOM.ISALT, x.ns_w])]),
    pad: padLeaf(C, x.padPk, x.padBlind),
    ephX: lane.ephX,
    ephY: lane.ephY,
    feeCt: lane.fee_ct,
  };
  const nDummy = dummyNull(C, x.dummySeed);
  const row = {
    rootOut: x.root,
    nLock: w.N,
    nDummy,
    hCtx: C.H([
      VERSION,
      postedCommit(C, x.price, x.postSalt),
      sellerCommit(C, x.sellerPk, x.sellerSecret),
      x.fee_commit,
      x.roomField,
      x.relayerField,
      x.relayer_fee,
      x.encHash,
    ]),
    hOut: C.H(OUTPUTS.map((k) => out[k])),
  };
  const leaves = [out.sellerOut, out.feeOut, out.changeNote, out.pad];
  return { ok: true, fee: fee.fee, row, out, leaves, nulls: [w.N, nDummy] };
}

export function saleRow(C, input) {
  const m = saleModel(C, input);
  if (!m.ok) throw new Error(`no witness: ${m.error}`);
  return m.row;
}

const F = 25n;
export const FLAT = { bps: 1n, feeMin: F, feeMax: F };

export function saleCases(C) {
  const others = [11n, 12n, 13n, 14n, 15n, 16n, 17n];
  const specs = [
    ["winner_first_leaf", { ...FLAT }],
    ["winner_deep_leaf", { ...FLAT, index: 5, others }],
    ["exact_cover", { ...FLAT, price: 300n }],
    ["price_at_ten_f", { ...FLAT, price: 10n * F, bid: { amount: 10n * F } }],
    ["rate_zero_config", { bps: 0n, feeMin: F, feeMax: F }],
    ["relayer_e1a7", { ...FLAT, relayer: RELAYER }],
  ];
  return specs.map(([name, spec]) => {
    const input = saleInput(C, spec);
    const m = saleModel(C, input);
    if (!m.ok) throw new Error(`${name}: ${m.error}`);
    const relayer = spec.relayer ?? NO_RELAYER;
    return { name, relayer, input, outputs: m.out, public: PUBLICS.map((p) => m.row[p]) };
  });
}
