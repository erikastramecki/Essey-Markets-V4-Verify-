// Reference for circuits/v3/coll_lock/coll_lock.circom (E-28; Z1 freeze §7 item 2, padded).

import { DOM, collLock, feeBundle, joinSplit } from "../../../scripts/v3/spikes/crypto.mjs";

export const LEVELS = 20;
export const OUTPUTS = ["lock", "hOut", "hCtx"];
export const PUBLIC_ORDER = [...OUTPUTS, "root", "n0", "n1"];

export function collLockPk(C, loanKey, borrowerPk) {
  return collLock(C, 0n, loanKey, borrowerPk, 0n).lockPk;
}

const DEFAULTS = {
  in0: 300n,
  sk0: 8n,
  blind0: 9n,
  in1: 200n,
  sk1: 10n,
  blind1: 11n,
  amt: 400n,
  lockPk: 4242n,
  b: 31n,
  cAmt: 100n,
  cPk: 33n,
  cBlind: 34n,
  relayer_fee: 0n,
  loanKey: 32n,
  extHash: 35n,
  padPk0: 51n,
  padBlind0: 52n,
  padPk1: 53n,
  padBlind1: 54n,
  base: 0n,
  bps: 0n,
  feeMin: 0n,
  feeMax: 0n,
  eph: 4n,
};

export function collLockCtx(C, v, fee, paidFee) {
  return C.H([DOM.CL, v.loanKey, fee.fee_commit, fee.ephX, fee.ephY, fee.fee_ct, v.extHash, paidFee]);
}

/** What the Move entry rebuilds from the four leaves it hands `pool::room_apply`. */
export function collLockOut(C, leaves) {
  return C.H([DOM.CL, leaves.change, leaves.fee_note, leaves.pad0, leaves.pad1]);
}

export function collLockCase(C, over = {}) {
  const v = { ...DEFAULTS, ...over };
  const js = joinSplit(C, LEVELS, v.in0, v.sk0, v.blind0, v.in1, v.sk1, v.blind1);
  const fee = feeBundle(C, {
    base: v.base,
    bps: v.bps,
    feeMin: v.feeMin,
    feeMax: v.feeMax,
    eph: v.eph,
    cfg: v.cfg,
  });
  const input = {
    ...js,
    amt: v.amt,
    lockPk: v.lockPk,
    b: v.b,
    cAmt: v.cAmt,
    cPk: v.cPk,
    cBlind: v.cBlind,
    relayer_fee: v.relayer_fee,
    loanKey: v.loanKey,
    extHash: v.extHash,
    padPk0: v.padPk0,
    padBlind0: v.padBlind0,
    padPk1: v.padPk1,
    padBlind1: v.padBlind1,
    ...fee.inputs,
  };
  const leaves = {
    change: C.H([v.cAmt, v.cPk, v.cBlind]),
    fee_note: fee.fee_note,
    pad0: C.H([0n, v.padPk0, v.padBlind0]),
    pad1: C.H([0n, v.padPk1, v.padBlind1]),
  };
  const row = {
    lock: C.H([v.amt, v.lockPk, v.b]),
    hOut: collLockOut(C, leaves),
    hCtx: collLockCtx(C, v, fee, v.relayer_fee),
  };
  return {
    input,
    row,
    leaves,
    fee,
    v,
    nullifiers: [js.n0, js.n1],
    publics: [row.lock, row.hOut, row.hCtx, js.root, js.n0, js.n1],
  };
}
