// Reference for circuits/v3/lock_bid/lock_bid.circom (C §8.3 with E-2, E-21, E-22, E-25).
// Poseidon and Baby Jubjub come from circomlibjs through the SP-03 spike helpers.

import { DOM, R, feeBundle, joinSplit, lock4, pkOf } from "../../../scripts/v3/spikes/crypto.mjs";

export const LEVELS = 20;
export const VERIFIER_KIND = 1;
export const U64_MAX = (1n << 64n) - 1n;
export const OUTPUTS = ["hOuts", "hCtx"];
export const PUBLIC_ORDER = ["hOuts", "hCtx", "root", "publicAmount", "extHash", "n0", "n1"];

const DEFAULTS = {
  in0: 300n,
  sk0: 8n,
  blind0: 9n,
  in1: 200n,
  sk1: 10n,
  blind1: 11n,
  amount: 400n,
  ownerSk: 80n,
  ns: 81n,
  b: 82n,
  roomField: 83n,
  v: 250n,
  s: 84n,
  chg: 100n,
  pkC: 85n,
  bC: 86n,
  relayer_fee: 0n,
  extHash: 87n,
  base: 0n,
  bps: 0n,
  feeMin: 0n,
  feeMax: 0n,
  eph: 4n,
};

// E-25: the pool pays the relayer, so the fee leaves as a negative public amount.
export function publicAmountFor(relayerFee) {
  return (R - relayerFee) % R;
}

export function bidCommit(C, v, s) {
  return C.H([DOM.BID, v, s]);
}

export function lockBidOuts(C, rows) {
  return C.H([rows.lock, rows.change, rows.fee_note, rows.commit, rows.ephX, rows.ephY, rows.fee_ct]);
}

export function lockBidCtx(C, roomField, feeCommit, paidFee) {
  return C.H([roomField, feeCommit, paidFee]);
}

export function lockBidCase(C, over = {}) {
  const v = { ...DEFAULTS, ...over };
  v.ownerPk ??= pkOf(C, v.ownerSk);
  v.publicAmount ??= publicAmountFor(v.relayer_fee);
  const js = joinSplit(C, LEVELS, v.in0, v.sk0, v.blind0, v.in1, v.sk1, v.blind1);
  const fee = feeBundle(C, { base: v.base, bps: v.bps, feeMin: v.feeMin, feeMax: v.feeMax, eph: v.eph });
  const input = {
    ...js,
    publicAmount: v.publicAmount,
    extHash: v.extHash,
    amount: v.amount,
    ownerPk: v.ownerPk,
    ns: v.ns,
    b: v.b,
    roomField: v.roomField,
    v: v.v,
    s: v.s,
    chg: v.chg,
    pkC: v.pkC,
    bC: v.bC,
    relayer_fee: v.relayer_fee,
    ...fee.inputs,
  };
  const rows = {
    lock: lock4(C, v.roomField, v.ownerPk, v.ns, v.amount, v.b).lock,
    change: C.H([v.chg, v.pkC, v.bC]),
    fee_note: fee.fee_note,
    commit: bidCommit(C, v.v, v.s),
    ephX: fee.ephX,
    ephY: fee.ephY,
    fee_ct: fee.fee_ct,
    fee_commit: fee.fee_commit,
  };
  const row = {
    hOuts: lockBidOuts(C, rows),
    hCtx: lockBidCtx(C, v.roomField, fee.fee_commit, v.relayer_fee),
  };
  return {
    input,
    rows,
    row,
    fee,
    v,
    publics: [row.hOuts, row.hCtx, js.root, v.publicAmount, v.extHash, js.n0, js.n1],
  };
}

// name -> overrides. `paid_fee` is the fee the Move entry pays, where it differs from the witness.
export const CASES = {
  honest: {},
  bid_equals_deposit: { v: 400n },
  zero_bid: { v: 0n },
  single_note: { in0: 500n, in1: 0n },
  zero_change: { amount: 500n, chg: 0n },
  bps_cap_base0: { bps: 1000n, feeMin: 5n, feeMax: 50n },
  relayer_fee_7: { amount: 393n, relayer_fee: 7n },
  u64_max: { in0: U64_MAX, in1: 0n, amount: U64_MAX, v: U64_MAX, chg: 0n },
};

export function lockBidFixtures(C) {
  const out = {};
  for (const [name, over] of Object.entries(CASES)) {
    const c = lockBidCase(C, over);
    out[name] = {
      over,
      fee: c.fee.fee,
      relayer_fee: c.v.relayer_fee,
      rows: c.rows,
      publics: c.publics,
    };
  }
  return out;
}
