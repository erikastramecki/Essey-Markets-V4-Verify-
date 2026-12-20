// Reference for js4c.circom, written from the design, not the witness code. Flags are field numbers, not
// booleans, so a witness that breaks one rule stays consistent with every other line of the circuit.

import { DOM, R, feeBundle, tag } from "../../../scripts/v3/spikes/crypto.mjs";
import {
  EXT_TRANSFER,
  EXT_WITHDRAW,
  FRESH,
  LEVELS,
  NO_ADDRESS,
  RELAYER,
  ZERO_LEAF,
  extHash,
  publicAmountOf,
} from "../../v3/joinsplit/ref.mjs";

export const PUBLIC_ORDER = ["root", "n0", "n1", "hOut", "hCtx"];
export const TAG_TEXT = {
  JS2: "ess4/js2",
  CAPID: "ess4/capid",
  CAPPK: "ess4/cappk",
  CAPNK: "ess4/capnk",
  CAPST: "ess4/capst",
  CAPNUL: "ess4/capnul",
  CAPBL: "ess4/capbl",
  CAPCB: "ess4/capcb",
  CAPCT: "ess4/capct",
};
export const T = Object.fromEntries(Object.entries(TAG_TEXT).map(([k, v]) => [k, tag(v)]));
export const NOW_LAG_S = 120n;
export const CTX_ROWS = [
  "public_amount",
  "ext_hash",
  "fee_commit",
  "eph_x",
  "eph_y",
  "fee_ct",
  "cfg_version",
  "relayer_fee",
  "now_s",
  "cap_ct0",
  "cap_ct1",
];

const mod = (x) => ((x % R) + R) % R;
const pick = (flag, on, off) => mod(flag * (on - off) + off);

export const NO_LIMITS = { capAct: 0n, capWin: 0n, winLen: 0n, expiry: 0n };
export const NO_STATE = { limits: NO_LIMITS, winStart: 0n, total: 0n, seq: 0n, ephX: 0n };
export const CAP_OFF = {
  mode: 0n,
  capSk: 0n,
  ownerPk: 0n,
  agentPk: 0n,
  capKey: 0n,
  inCapped: [0n, 0n],
  stIn: 0n,
  stOut: 0n,
  stParams: 0n,
  stWinStart_s: 0n,
  stTotal: 0n,
  stSeq: 0n,
  stInEphX: 0n,
  capAct: 0n,
  capWin: 0n,
  winLen_s: 0n,
  expiry_s: 0n,
  newWinStart_s: 0n,
  newTotal: 0n,
};

export function capOf(C, { ownerPk, agentPk, capKey }) {
  const capId = C.H([T.CAPID, ownerPk, agentPk, capKey]);
  return { capId, cpk: C.H([T.CAPPK, capId]), nk: C.H([T.CAPNK, capId, capKey]) };
}

export function packParams({ capAct, capWin, winLen, expiry }) {
  return mod(capAct + (capWin << 64n) + (winLen << 128n) + (expiry << 160n));
}

export const ephXOf = (C, eph) => C.mul(C.Base8, eph)[0];

/** `ephX` is the eph_x of the call that writes the leaf; the nullifier holds none. */
export function stateOf(C, capId, capKey, { params, winStart, total, seq, ephX }) {
  const blind = C.H([T.CAPBL, capId, capKey, seq, ephX]);
  return {
    leaf: C.H([T.CAPST, capId, params, winStart, total, seq, blind]),
    nul: C.H([T.CAPNUL, capId, capKey, seq]),
  };
}

/** The agent-mode change note's blinding: `seq` is the state the same call writes, `ephX` that call's eph_x. */
export const changeBlind = (C, capKey, seq, ephX) => C.H([T.CAPCB, capKey, seq, ephX]);

export function stepOf(limits, old, now, spend) {
  const roll = old.winStart + limits.winLen <= now;
  const total = (roll ? 0n : old.total) + spend;
  const ok =
    old.winStart <= now &&
    spend > 0n &&
    spend <= limits.capAct &&
    total <= limits.capWin &&
    now + NOW_LAG_S <= limits.expiry;
  return { roll, ok, winStart: roll ? now : old.winStart, total };
}

/** `at` is { capId, capKey, seq, ephX }: the state the rows describe and the call's ephemeral x. */
const ctPad = (C, at, i) => C.H([T.CAPCT, at.capId, at.capKey, at.seq, at.ephX, i]);

export function capCt(C, at, { total, change, winStart, params }) {
  const pad = (i) => ctPad(C, at, i);
  return [mod(total + (change << 64n) + (winStart << 128n) + pad(0n)), mod(params + pad(1n))];
}

export function openCapCt(C, at, [ct0, ct1]) {
  const pad = (i) => ctPad(C, at, i);
  const row = mod(ct0 - pad(0n));
  const limb = (v, at, bits) => (v >> at) & ((1n << bits) - 1n);
  const params = mod(ct1 - pad(1n));
  return {
    total: limb(row, 0n, 64n),
    change: limb(row, 64n, 64n),
    winStart: limb(row, 128n, 64n),
    params,
    limits: {
      capAct: limb(params, 0n, 64n),
      capWin: limb(params, 64n, 64n),
      winLen: limb(params, 128n, 32n),
      expiry: limb(params, 160n, 64n),
    },
  };
}

/** R2: the two rows a call sends when the pad slot is not a state. */
export function plainCapCt(C, r) {
  return [C.H([T.CAPCT, r, 0n]), C.H([T.CAPCT, r, 1n])];
}

export function hCtx2(C, rows) {
  return C.H([T.JS2, ...CTX_ROWS.map((name) => rows[name])]);
}

function pairTree(C, leaves) {
  const paths = [[leaves[1]], [leaves[0]]];
  let node = C.H(leaves);
  let zero = ZERO_LEAF;
  for (let k = 1; k < LEVELS; k++) {
    zero = C.H([zero, zero]);
    paths[0].push(zero);
    paths[1].push(zero);
    node = C.H([node, zero]);
  }
  return { root: node, paths };
}

const noteNullifier = (C, commit, key, idx) => C.H([commit, idx, C.H([key, commit, idx])]);

export function plainInput(js4Input, { now, capCt: ct, cap = {} }) {
  return { ...js4Input, ...CAP_OFF, now_s: now, cap_ct0: ct[0], cap_ct1: ct[1], ...cap };
}

export function plainOf(C, js4, { now, capCt: ct, cap }) {
  const input = plainInput(js4.input, { now, capCt: ct, cap });
  const m = js4.move;
  const rows = {
    public_amount: m.public_amount,
    ext_hash: m.ext_hash,
    fee_commit: m.fee_commit,
    eph_x: m.eph_x,
    eph_y: m.eph_y,
    fee_ct: m.fee_ct,
    cfg_version: m.cfg_version,
    relayer_fee: js4.input.relayer_fee,
    now_s: now,
    cap_ct0: ct[0],
    cap_ct1: ct[1],
  };
  return { input, rows, publics: [...js4.publics.slice(0, 4), hCtx2(C, rows)] };
}

/**
 * One JS4C witness in a cap mode. `flags` are { capped: [f, f], stIn, stOut } as field numbers. `old` is the state
 * in the tree with its writer's ephX, `stInEphX` the writer the witness names when it is another, `tree` may replace
 * the two leaves that go into the tree, `swap` puts input 0 at index 1.
 */
export function capCase(C, s) {
  const { keys, ins, out0, pad, now } = s;
  const { wd = 0n, relayerFee = 0n, fee: feeSpec = {}, swap = false } = s;
  const old = { ...NO_STATE, ...s.old };
  const flags = { capped: [0n, 0n], stIn: 0n, stOut: 0n, ...s.flags };
  const cap = capOf(C, keys);
  const oldParams = old.params ?? packParams(old.limits);
  const oldSt = stateOf(C, cap.capId, keys.capKey, { ...old, params: oldParams });

  const commits = ins.map((n, i) => C.H([n.amount, pick(flags.capped[i], cap.cpk, C.H([n.sk])), n.blind]));
  const nkeys = ins.map((n, i) => pick(flags.capped[i], cap.nk, n.sk));
  const leaves = [commits[0], pick(flags.stIn, oldSt.leaf, commits[1])];
  const idx = swap ? [1n, 0n] : [0n, 1n];
  const placed = swap ? [leaves[1], leaves[0]] : leaves;
  const tree = pairTree(C, s.tree ? s.tree(placed) : placed);
  const nuls = commits.map((c, i) => noteNullifier(C, c, nkeys[i], idx[i]));
  const n1 = s.n1 ?? pick(flags.stIn, oldSt.nul, nuls[1]);

  const fee = feeBundle(C, { base: wd, ...feeSpec });
  const sumIns = ins[0].amount + ins[1].amount;
  const outAmount1 = s.out1.amount ?? sumIns - wd - fee.fee - relayerFee - out0.amount;
  const spend = s.mode === 1n ? ins[0].amount - outAmount1 : 0n;
  const limits = s.limits ?? old.limits;
  const params = packParams(limits);
  const step = stepOf(limits, old, now, spend);
  const next = { winStart: step.winStart, total: step.total, ...s.next };
  const newSeq = mod(flags.stIn * (old.seq + 1n));
  const change = {
    pk: s.out1.pk ?? cap.cpk,
    blind: s.out1.blind ?? changeBlind(C, keys.capKey, newSeq, fee.ephX),
  };
  const nextSt = stateOf(C, cap.capId, keys.capKey, { ...next, params, seq: newSeq, ephX: fee.ephX });
  const ctAt = { capId: cap.capId, capKey: keys.capKey, seq: newSeq, ephX: fee.ephX };
  const ct =
    s.capCt ??
    (flags.stOut === 0n
      ? plainCapCt(C, s.r ?? 77n)
      : capCt(C, ctAt, { ...next, change: outAmount1, params }));

  const publicAmount = publicAmountOf(wd);
  const ext = extHash({
    relayerFee,
    recipient: wd === 0n ? NO_ADDRESS : FRESH,
    relayer: relayerFee === 0n ? NO_ADDRESS : RELAYER,
    nonceOrRound: 0n,
    kind: wd === 0n ? EXT_TRANSFER : EXT_WITHDRAW,
  });
  const outs = [
    C.H([out0.amount, out0.pk, out0.blind]),
    C.H([outAmount1, change.pk, change.blind]),
    fee.fee_note,
    pick(flags.stOut, nextSt.leaf, C.H([0n, pad.pk, pad.blind])),
  ];
  const rows = {
    public_amount: publicAmount,
    ext_hash: ext,
    fee_commit: fee.fee_commit,
    eph_x: fee.ephX,
    eph_y: fee.ephY,
    fee_ct: fee.fee_ct,
    cfg_version: fee.cfg,
    relayer_fee: relayerFee,
    now_s: now,
    cap_ct0: ct[0],
    cap_ct1: ct[1],
  };
  const input = {
    root: tree.root,
    n0: nuls[0],
    n1,
    inAmount: ins.map((n) => n.amount),
    inPrivateKey: ins.map((n) => n.sk),
    inBlinding: ins.map((n) => n.blind),
    inPathIndices: idx,
    inPathElements: idx.map((i) => tree.paths[Number(i)]),
    publicAmount,
    extHash: ext,
    withdraw: wd === 0n ? 0n : 1n,
    wd,
    outAmount0: out0.amount,
    outPk0: out0.pk,
    outBlind0: out0.blind,
    outAmount1,
    outPk1: change.pk,
    outBlind1: change.blind,
    padPk: pad.pk,
    padBlind: pad.blind,
    relayer_fee: relayerFee,
    ...fee.inputs,
    now_s: now,
    cap_ct0: ct[0],
    cap_ct1: ct[1],
    mode: s.mode,
    capSk: keys.capSk,
    ownerPk: keys.ownerPk,
    agentPk: keys.agentPk,
    capKey: keys.capKey,
    inCapped: flags.capped,
    stIn: flags.stIn,
    stOut: flags.stOut,
    stParams: oldParams,
    stWinStart_s: old.winStart,
    stTotal: old.total,
    stSeq: old.seq,
    stInEphX: s.stInEphX ?? old.ephX,
    capAct: limits.capAct,
    capWin: limits.capWin,
    winLen_s: limits.winLen,
    expiry_s: limits.expiry,
    newWinStart_s: next.winStart,
    newTotal: next.total,
  };
  return {
    input,
    rows,
    publics: [tree.root, nuls[0], n1, C.H([DOM.JSO, ...outs]), hCtx2(C, rows)],
    outs,
    leaves,
    spend,
    step,
    fee: fee.fee,
    cap,
    change: outAmount1,
    next: { limits, ...next, seq: newSeq, ephX: fee.ephX },
    ct,
    ctAt,
  };
}
