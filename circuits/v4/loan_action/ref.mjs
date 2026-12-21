// Reference for the seven public values of loan_action.circom, written from the circuit source, not its witness code.

import { createRequire } from "node:module";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const require = createRequire(import.meta.url);
const V3 = join(dirname(fileURLToPath(import.meta.url)), "../../v3");
const { buildBabyjub, buildPoseidon } = require(join(V3, "node_modules/circomlibjs"));
const { keccak_256 } = require(join(V3, "node_modules/@noble/hashes/sha3.js"));
const { blake2b } = require(join(V3, "node_modules/@noble/hashes/blake2.js"));

export const R = 21888242871839275222246405745257275088548364400416034343698204186575808495617n;
export const PUBLICS = ["stNull", "stLeaf", "hA", "hB", "hDel", "hCtx", "stRoot", "imtRoot"];
export const ACTIONS = [
  "noop",
  "open",
  "settle",
  "repay",
  "release",
  "heartbeat",
  "topup",
  "liquidate",
  "default",
  "refi_open",
  "refi_settle",
  "refi_cancel",
  "cancel",
  "reclaim_coll",
  "reclaim",
  "keeper_read",
  "fault",
];
export const KEEPER_SLOTS = 32;
const LEVELS = 20;
const TERM_DEN = 315_360_000_000n;

export function tagToField(text) {
  return [...text].reduce((n, ch) => (n << 8n) + BigInt(ch.charCodeAt(0)), 0n);
}

export const TAG_TEXT = {
  ST: "ess4/st",
  STPAD: "ess4/stpad",
  STNULL: "ess4/stnull",
  STOPEN: "ess4/stopen",
  STDUMMY: "ess4/stdummy",
  STCFG: "ess4/stcfg",
  STROUND: "ess4/stround",
  STCOVER: "ess4/stcover",
  V4L: "ess4/v4l",
  V4C: "ess4/v4c",
  V4D: "ess4/v4d",
  V4K: "ess4/v4k",
  V4KMASK: "ess4/kmask",
  V4CTX2: "ess4/v4ctx2",
  V4DIR: "ess4/v4dir",
  V4MASK: "ess4/mask",
  V4PX: "ess4/v4px",
  V4REQ: "ess4/req",
  V4TSALT: "ess4/tsalt",
  V4LBLIND: "ess4/lblind",
  V4KREAD: "ess4/kread",
  V4KRNULL: "ess4/krnull",
  V4LMASK: "ess4/lmask",
  V4ROUND: "ess4/round",
  V4LOCK: "ess4/lock",
  V4LNULL: "ess4/lnull",
  VENUE: "ess4/venue",
  DUMMY: "ess3/dummy",
  FBLIND: "ess3/fblind",
  LOCK_COLL: "ess3/lockcoll",
  BLIND: "ess3/blind",
  LOCKB: "ess3/lockb",
  TERMS: "ess3/terms",
  TREST: "ess3/trest",
};
const T = Object.fromEntries(Object.entries(TAG_TEXT).map(([k, v]) => [k, tagToField(v)]));

let kit;
export async function loadKit() {
  if (kit) return kit;
  const [h, bj] = await Promise.all([buildPoseidon(), buildBabyjub()]);
  const H = (xs) => h.F.toObject(h(xs.map((x) => BigInt(x))));
  const Hx = (xs, n) =>
    h(
      xs.map((x) => BigInt(x)),
      0,
      n,
    ).map((v) => h.F.toObject(v));
  const pt = (p) => [bj.F.toObject(p[0]), bj.F.toObject(p[1])];
  const mul = (e, [x, y]) => pt(bj.mulPointEscalar([bj.F.e(x), bj.F.e(y)], BigInt(e)));
  kit = { H, Hx, mul, base8: pt(bj.Base8) };
  return kit;
}

const parse = (v) => (Array.isArray(v) ? v.map(parse) : BigInt(v));

function selectors(act) {
  const is = (...names) => names.includes(ACTIONS[act]);
  return {
    is,
    noLoan: is("noop", "reclaim"),
    lockLoan: is("settle", "refi_settle"),
    lockOn: is("settle", "refi_settle", "reclaim"),
    laneL: is("settle", "refi_settle", "reclaim", "repay"),
    jsC: is("open", "topup"),
    rel: is("release", "reclaim_coll"),
    priced: is("liquidate", "default"),
    seizing: is("liquidate", "default", "fault"),
    keeping: is("heartbeat", "topup", "release", "reclaim_coll"),
    relock: is("heartbeat", "topup"),
    borrowerSigned: is("settle", "heartbeat", "topup", "refi_open", "refi_settle", "refi_cancel"),
    needsPrice: is(
      "open",
      "settle",
      "refi_settle",
      "liquidate",
      "default",
      "heartbeat",
      "keeper_read",
      "refi_open",
      "refi_cancel",
    ),
    unlockers: is("release", "reclaim_coll", "liquidate", "default", "fault"),
    toStored: is("topup", "repay", "refi_settle", "refi_open"),
    showOld: is("keeper_read"),
    padLeaf: is("noop", "reclaim", "fault"),
    newRound: is("open", "refi_open"),
    clearRound:
      is("settle", "refi_settle", "cancel", "refi_cancel", "repay") || is("liquidate", "default", "fault"),
  };
}

const NEW_STATE = {
  open: 1n,
  settle: 2n,
  repay: 3n,
  release: 6n,
  liquidate: 4n,
  default: 5n,
  fault: 5n,
  refi_open: 8n,
  refi_settle: 2n,
  refi_cancel: 2n,
  cancel: 7n,
};

function owedOf(principal, rate, termMs) {
  const termS = termMs / 1000n;
  return { owed: principal + (principal * rate * termS + TERM_DEN - 1n) / TERM_DEN, termS };
}

function merkleRoot(H, leaf, index, path) {
  return path.reduce((cur, el, i) => ((index >> BigInt(i)) & 1n ? H([el, cur]) : H([cur, el])), leaf);
}

const cfgValues = (x) => [
  x.feeCommitL,
  x.cfgVerL,
  x.feeCommitC,
  x.cfgVerC,
  x.liq_bps,
  x.bonus_bps,
  x.keeper_liq_bps,
  x.keeper_default_bps,
  x.c_dec,
  x.l_dec,
  x.hb_gap_s,
];

function leafHash(H, tag, venue, f, hCfg) {
  return H([
    tag,
    venue,
    f.loanKey,
    f.borrowerPk,
    f.stKey,
    f.st,
    f.round,
    f.nonce,
    f.ltv,
    f.terms,
    f.coll,
    H([T.STROUND, f.req, f.close, f.settleBy]),
    H([T.STCOVER, f.floor, f.floorExpo, f.hbExp, f.hbAt, f.locked]),
    hCfg,
  ]);
}

async function keeperMasks(s3) {
  const { Hx } = await loadKit();
  const pad = Array.from({ length: 13 }, () => 0n);
  return [0n, 1n].flatMap((b) => Hx([T.V4KMASK, s3, b, ...pad], 16));
}

/** `c1` = [e3x, e3y, kct0..kct31]: h1 = Poseidon16(DOM_V4K, e3x, e3y, kct0..12) -> 16 -> 5. */
export async function innerDigest(c1) {
  const { H } = await loadKit();
  const a = H([T.V4K, ...c1.slice(0, 15)]);
  const b = H([a, ...c1.slice(15, 30)]);
  return H([b, ...c1.slice(30, 34)]);
}

/** The keeper's side: the 32 opening values of the inner ciphertext `c1`, under the keeper scalar `ksk`. */
export async function keeperOpen(c1, ksk) {
  const { mul } = await loadKit();
  const s3 = mul(ksk, c1.slice(0, 2))[0];
  const masks = await keeperMasks(s3);
  return c1.slice(2).map((c, i) => (c - masks[i] + R) % R);
}

/**
 * The lender's side of a delivery under its enc scalar: `fromNew` is ct1..ct8 to a settle's new lender (collAmt,
 * collBlind, stKey, loanKey, borrowerPk, nonce, ltv, reqCommit); `fromStored` is ct1 to the stored lender (TOPUP's
 * re-locked amount, REFI_OPEN's request commitment).
 */
export async function lenderOpen(delivery, act, encSk) {
  const { H, Hx, mul } = await loadKit();
  const [, , , e1x, e1y, e2x, e2y, ...cts] = delivery;
  const s1 = mul(encSk, [e1x, e1y])[0];
  const s2 = mul(encSk, [e2x, e2y])[0];
  const a = BigInt(act);
  const masks = [1n, 2n, 3n].map((i) => H([T.V4MASK, a, s1, i]));
  masks.push(...Hx([T.V4LMASK, a, s1, 0n, 0n], 5));
  const open = (c, m) => (c - m + R) % R;
  return {
    fromNew: masks.map((m, i) => open(cts[i], m)),
    fromStored: open(cts[0], H([T.V4MASK, a, s2, 4n])),
  };
}

/** What the SDK Seal-encrypts and move/v4/loan/sources/outer.move reads back: 34 words of 32 bytes, big-endian. */
export function innerBytes(c1) {
  return Uint8Array.from(c1.flatMap((v) => [...Buffer.from(v.toString(16).padStart(64, "0"), "hex")]));
}

/** `outer::keeper_key_id`: blake2b256("ess4/kpr" ‖ bcs(stLeaf)), the Seal identity of the leaf's outer layer. */
export function keeperKeyId(stLeaf) {
  const le = Buffer.from(stLeaf.toString(16).padStart(64, "0"), "hex").reverse();
  return blake2b(Uint8Array.from([...new TextEncoder().encode("ess4/kpr"), ...le]), { dkLen: 32 });
}

/** The live leaf a keeper rebuilds from an opening: terms and collateral note from their openings. */
export async function keeperLeaf(open, venue) {
  const { H } = await loadKit();
  const [
    loanKey,
    borrowerPk,
    stKey,
    st,
    round,
    nonce,
    ltv,
    req,
    close,
    settleBy,
    floor,
    floorExpo,
    hbExp,
    hbAt,
  ] = open;
  const [locked, ...rest] = open.slice(14);
  const cfg = rest.slice(0, 11);
  const [collAmt, collBlind, owed, maturity, lenderPk, hRest] = rest.slice(11);
  const f = {
    loanKey,
    borrowerPk,
    stKey,
    st,
    round,
    nonce,
    ltv,
    terms: H([T.TERMS, owed, maturity, borrowerPk, lenderPk, hRest]),
    coll: H([collAmt, H([T.LOCK_COLL, loanKey, borrowerPk, 0n]), collBlind]),
    req,
    close,
    settleBy,
    floor,
    floorExpo,
    hbExp,
    hbAt,
    locked,
  };
  return leafHash(H, T.ST, venue, f, H([T.STCFG, ...cfg]));
}

/**
 * opts.mutant: "S3" drops `act` from mask m1, the batch's seed (Q2-server/logs/mut/S3-mask-no-act.diff). "R3" puts
 * the lock field back under ess3/round, "K3" the lock key back under ess3/lock, "R3K3" both (batch.sh lock_tags).
 */
export async function publicsOf(input, opts = {}) {
  const { H, Hx, mul, base8 } = await loadKit();
  const x = Object.fromEntries(Object.entries(input).map(([k, v]) => [k, parse(v)]));
  const act = Number(x.act);
  if (!(act >= 0 && act < ACTIONS.length)) throw new Error(`act ${x.act} is no action`);
  const s = selectors(act);
  const note = (amount, pk, blind) => H([amount, pk, blind]);
  const pad = (i) => H([0n, x.outPk[i], x.outBlind[i]]);

  const hCfg = H([T.STCFG, ...cfgValues(x)]);
  const oldLeaf = leafHash(
    H,
    T.ST,
    x.venue,
    {
      loanKey: x.loanKey,
      borrowerPk: x.borrowerPk,
      stKey: x.stKey,
      st: x.st,
      round: x.round,
      nonce: x.nonce,
      ltv: x.ltv_bps,
      terms: x.termsCommit,
      coll: x.collNote,
      req: x.reqCommit,
      close: x.close_s,
      settleBy: x.settle_by_s,
      floor: x.floor_price,
      floorExpo: x.floor_expo,
      hbExp: x.hb_expiry_s,
      hbAt: x.hb_at_s,
      locked: x.locked,
    },
    hCfg,
  );

  let stNull = H([T.STNULL, x.stKey, oldLeaf]);
  if (s.is("keeper_read")) stNull = H([T.V4KRNULL, x.stKey, oldLeaf]);
  if (s.is("open")) stNull = H([T.STOPEN, x.loanKey, 0n]);
  if (s.noLoan) stNull = H([T.STDUMMY, x.dummySeedSt, 0n]);

  if (s.needsPrice && x.pUpSpot === 0n) throw new Error(`${ACTIONS[act]} needs a price`);
  const authPk = H([x.authSk]);
  if (s.borrowerSigned && authPk !== x.borrowerPk)
    throw new Error(`${ACTIONS[act]} needs the borrower's key`);
  const collLockPk = H([T.LOCK_COLL, x.loanKey, x.borrowerPk, 0n]);
  const collNoteNow = note(x.collAmt, collLockPk, x.collBlind);
  const roundNew = s.is("open") ? 0n : x.round + (s.is("refi_open") ? 1n : 0n);
  const req = H([
    T.V4REQ,
    roundNew,
    x.principal,
    x.max_rate_bps,
    x.term_ms,
    x.borrowerPk,
    collNoteNow,
    x.salt_req,
  ]);
  const { owed: owedNew, termS } = owedOf(x.principal, x.max_rate_bps, x.term_ms);
  const fieldTag = opts.mutant?.includes("R3") ? tagToField("ess3/round") : T.V4ROUND;
  const roundField = s.is("reclaim")
    ? H([fieldTag, x.reclaimKey, x.reclaimRound])
    : H([fieldTag, x.loanKey, x.round]);
  const saltT = H([T.V4TSALT, x.act, roundField, x.ns]);
  const restNew = H([T.TREST, x.principal, x.max_rate_bps, H([x.encX, x.encY]), saltT]);
  const termsNew = H([T.TERMS, owedNew, x.now_s + termS, x.borrowerPk, x.lenderPkNew, restNew]);

  const lockTag = opts.mutant?.includes("K3") ? tagToField("ess3/lock") : T.V4LOCK;
  const lockKey = H([lockTag, roundField, s.lockLoan ? x.lenderPkNew : authPk, H([x.ns]), x.unlock_s]);
  const lockLeaf = H([x.lockAmt, lockKey, x.lockB]);
  const lockN = H([T.V4LNULL, x.ns, lockLeaf]);
  if (s.lockOn && merkleRoot(H, lockLeaf, x.lockIndex, x.lockPath) !== x.rootL)
    throw new Error(`${ACTIONS[act]}: the lock is not in pool L`);

  const feeOn = s.lockLoan || s.is("repay") || (s.is("reclaim") && x.now_s < x.unlock_s);
  const fee = feeOn && x.fee_bps !== 0n ? x.fee_min : 0n;
  const feeS = mul(x.eph, [x.tX, x.tY])[0];
  const [ephX, ephY] = mul(x.eph, base8);
  const feeNote = H([fee, x.fee_pk, H([T.FBLIND, feeS])]);
  const feeCt = (fee + H([T.FBLIND, feeS, 1n])) % R;

  const pub1 = s.lockLoan ? [x.encX, x.encY] : base8;
  const pub2 = s.toStored ? [x.encXOld, x.encYOld] : base8;
  const [e1x, e1y] = mul(x.e1, base8);
  const [e2x, e2y] = mul(x.e2, base8);
  const s1 = mul(x.e1, pub1)[0];
  const s2 = mul(x.e2, pub2)[0];
  const mask = (sx, i) => H([T.V4MASK, x.act, sx, i]);
  const m1 = opts.mutant === "S3" ? H([T.V4MASK, s1, 1n]) : mask(s1, 1n);
  const rL = H([T.V4LBLIND, x.act, s2]);

  let keeperBps = 0n;
  if (s.is("liquidate", "fault")) keeperBps = x.keeper_liq_bps;
  if (s.is("default")) keeperBps = x.keeper_default_bps;
  const added = s.is("topup") ? x.addAmt : 0n;
  const avail = x.collAmt + added;
  let seize = 0n;
  if (s.priced) seize = x.q_seize < x.collAmt ? x.q_seize : x.collAmt;
  if (s.is("fault")) seize = x.collAmt;
  const keeperFee = (seize * keeperBps) / 10_000n;
  const out0Amt = (s.keeping ? avail : 0n) + seize - keeperFee;
  let out0Pk = 0n;
  if (s.relock) out0Pk = collLockPk;
  if (s.rel) out0Pk = x.borrowerPk;
  if (s.seizing) out0Pk = x.lenderPk;
  const outBlind = (i) => H([T.BLIND, x.collBlind, i, x.nonce]);
  const out0 = note(out0Amt, out0Pk, outBlind(0n));
  const out1 = s.seizing
    ? note(avail - seize, x.borrowerPk, outBlind(1n))
    : note(0n, x.outPk[6], x.outBlind[6]);
  const out2 = note(keeperFee, x.outPk[7], x.outBlind[7]);

  const dummy = (i) => H([T.DUMMY, x.dummySeed[i]]);
  let nL0 = dummy(0);
  if (s.is("repay")) nL0 = x.jsNull[0];
  if (s.lockOn) nL0 = lockN;
  const nL1 = s.is("repay") ? x.jsNull[1] : dummy(1);
  const nC0 = s.jsC ? x.jsNull[0] : dummy(2);
  const nC1 = s.jsC ? x.jsNull[1] : dummy(3);

  let l0Amt = 0n;
  if (s.lockOn) l0Amt = x.lockAmt - fee;
  if (s.is("refi_settle")) l0Amt -= x.owed;
  if (s.is("repay")) l0Amt = x.owed;
  const l0 = s.is("repay") ? note(l0Amt, x.lenderPk, rL) : note(l0Amt, x.outPk[0], x.outBlind[0]);
  const l1 = s.laneL ? feeNote : pad(1);
  const changeL = s.is("repay") ? x.cAmt : 0n;
  const l2 = s.is("refi_settle")
    ? note(x.owed + changeL, x.lenderPk, rL)
    : note(changeL, x.outPk[2], x.outBlind[2]);
  const leavesL = [l0, l1, l2, pad(3)];
  const c0 = s.unlockers ? out0 : note(s.jsC ? x.cAmt : 0n, x.outPk[4], x.outBlind[4]);
  const leavesC = [c0, s.laneL ? pad(5) : feeNote, out1, out2];

  const stKeyOut = s.lockLoan ? x.stKeyNew : x.stKey;
  let ct1 = x.fill[0];
  if (s.lockLoan) ct1 = (x.collAmt + m1) % R;
  if (s.is("topup")) ct1 = (out0Amt + mask(s2, 4n)) % R;
  if (s.is("refi_open")) ct1 = (x.reqNew + mask(s2, 4n)) % R;
  const ct2 = s.lockLoan ? (x.collBlind + mask(s1, 2n)) % R : x.fill[1];
  const ct3 = s.lockLoan ? (stKeyOut + mask(s1, 3n)) % R : x.fill[2];

  const floorSel = [1n, 4n, 8n].includes(x.hbK) ? x.floorPub[[1n, 4n, 8n].indexOf(x.hbK)] : 0n;
  const coverKeep = !(s.is("heartbeat", "open", "repay") || s.lockLoan || s.unlockers);
  const keepOr = (keep, v) => (keep ? v : 0n);
  const isHb = s.is("heartbeat");
  let ltvNew = x.ltv_bps;
  if (s.is("open")) ltvNew = x.ltvNow;
  if (s.lockLoan && x.ltvNow < x.ltv_bps) ltvNew = x.ltvNow;
  let collNew = x.collNote;
  if (s.is("open")) collNew = collNoteNow;
  if (s.relock) collNew = out0;
  if (s.unlockers) collNew = 0n;
  let reqNew = x.reqCommit;
  if (s.is("open")) reqNew = req;
  if (s.is("refi_open")) reqNew = x.reqNew;
  const closeNew = x.gridStart_s + 300n * x.kWin;
  const keepRound = !s.newRound && !s.clearRound;
  let hbExp = keepOr(coverKeep, x.hb_expiry_s);
  if (isHb) hbExp = 300n * x.expQ;
  if (s.lockLoan) hbExp = x.now_s + 600n;
  let terms = s.is("open") ? 0n : x.termsCommit;
  if (s.lockLoan) terms = termsNew;
  let locked = x.locked;
  if (s.is("open")) locked = 1n;
  if (s.unlockers) locked = 0n;

  const next = {
    loanKey: x.loanKey,
    borrowerPk: x.borrowerPk,
    stKey: stKeyOut,
    st: NEW_STATE[ACTIONS[act]] ?? x.st,
    round: roundNew,
    nonce: s.is("open") ? 0n : x.nonce + 1n,
    ltv: ltvNew,
    terms,
    coll: collNew,
    req: reqNew,
    close: s.newRound ? closeNew : keepOr(keepRound, x.close_s),
    settleBy: s.newRound ? closeNew + 86_400n : keepOr(keepRound, x.settle_by_s),
    floor: isHb ? floorSel : keepOr(coverKeep, x.floor_price),
    floorExpo: isHb ? x.expo : keepOr(coverKeep, x.floor_expo),
    hbExp,
    hbAt: isHb ? x.now_s : keepOr(coverKeep, x.hb_at_s),
    locked,
  };
  const newLeaf = leafHash(H, s.padLeaf ? T.STPAD : T.ST, x.venue, next, hCfg);
  const stLeaf = s.showOld ? oldLeaf : newLeaf;

  const kOpen = [
    next.loanKey,
    next.borrowerPk,
    next.stKey,
    next.st,
    next.round,
    next.nonce,
    next.ltv,
    next.req,
    next.close,
    next.settleBy,
    next.floor,
    next.floorExpo,
    next.hbExp,
    next.hbAt,
    next.locked,
    ...cfgValues(x),
    s.relock ? out0Amt : x.collAmt,
    s.relock ? outBlind(0n) : x.collBlind,
    s.lockLoan ? owedNew : x.owed,
    s.lockLoan ? x.now_s + termS : x.maturity_s,
    s.lockLoan ? x.lenderPkNew : x.lenderPk,
    s.lockLoan ? restNew : x.hRest,
  ];
  const [e3x, e3y] = mul(x.e3, base8);
  const masks = await keeperMasks(mul(x.e3, [x.kX, x.kY])[0]);
  const c1 = [e3x, e3y, ...kOpen.map((v, i) => (v + masks[i]) % R)];
  const lm = Hx([T.V4LMASK, x.act, s1, 0n, 0n], 5);
  const view = [x.loanKey, x.borrowerPk, next.nonce, next.ltv, x.reqCommit];
  const cts = view.map((v, i) => (s.lockLoan ? (v + lm[i]) % R : x.fill[3 + i]));
  const delivery = [ephX, ephY, feeCt, e1x, e1y, e2x, e2y, ct1, ct2, ct3, ...cts];
  const h1 = await innerDigest(c1);

  const prices = [x.pDown, x.pUpSpot, x.pUpEma, ...x.floorPub, x.expo];
  const hPx = H([T.V4PX, ...prices]);
  const hDir = H([T.V4DIR, x.venue, hPx, x.hMarket, x.ltvNow]);
  if (x.dir !== 0n && x.dir !== 1n) throw new Error(`dir ${x.dir} is not a bit`);
  const [hDirAB, hDirBA] = x.dir === 1n ? [x.hDirOther, hDir] : [hDir, x.hDirOther];
  if (s.is("fault") && merkleRoot(H, oldLeaf, x.faultIndex, x.faultPath) !== x.faultRoot)
    throw new Error("fault: the old leaf is not in the fault tree");
  const rowsL = [x.rootL, nL0, nL1, ...leavesL];
  const rowsC = [x.rootC, nC0, nC1, ...leavesC];
  const [rowsA, rowsB] = x.dir === 1n ? [rowsL, rowsC] : [rowsC, rowsL];
  const ctx = [
    hDirAB,
    hDirBA,
    x.now_s,
    x.gridStart_s,
    x.extHash,
    x.relayerField,
    x.kX,
    x.kY,
    h1,
    x.faultRoot,
  ];
  const hasOld = !s.is("open") && !s.noLoan;
  return {
    publics: {
      stNull,
      stLeaf,
      hA: H([T.V4L, ...rowsA]),
      hB: H([T.V4C, ...rowsB]),
      hDel: H([T.V4D, ...delivery]),
      hCtx: H([T.V4CTX2, ...ctx, 0n]),
      stRoot: x.stRoot,
      imtRoot: x.imtRoot ?? 0n,
    },
    oldLeaf,
    stRootFromPath: hasOld ? merkleRoot(H, oldLeaf, x.stIndex, x.stPath) : null,
    call: {
      nullsL: [nL0, nL1],
      leavesL,
      nullsC: [nC0, nC1],
      leavesC,
      delivery,
      c1,
      h1,
      hCfg,
      hDir,
    },
  };
}

function bcsBytesVec(vs) {
  const uleb = (n) => {
    const out = [];
    do {
      let b = n & 0x7f;
      n >>= 7;
      if (n) b |= 0x80;
      out.push(b);
    } while (n);
    return out;
  };
  return Uint8Array.from([...uleb(vs.length), ...vs.flatMap((v) => [...uleb(v.length), ...v])]);
}

const fieldOfDigest = (bytes) => BigInt(`0x${Buffer.from(keccak_256(bytes)).toString("hex")}`) % R;

export function extOf(encsL, encsC, blobs) {
  const parts = [
    new TextEncoder().encode("ess4/ext/"),
    bcsBytesVec(encsL),
    bcsBytesVec(encsC),
    bcsBytesVec(blobs),
  ];
  return fieldOfDigest(Uint8Array.from(parts.flatMap((p) => [...p])));
}

export async function stateTreeZeros() {
  const { H } = await loadKit();
  const zeros = [fieldOfDigest(new TextEncoder().encode("tornado"))];
  for (let i = 1; i < LEVELS; i++) zeros.push(H([zeros[i - 1], zeros[i - 1]]));
  return zeros;
}

/** Root of a depth-20 tree holding `leaves` from index 0, the rest empty: the Move state book's and pool's rule. */
export async function stateTreeRoot(leaves) {
  const { H } = await loadKit();
  const zeros = await stateTreeZeros();
  let level = leaves.length ? leaves : [zeros[0]];
  for (let i = 0; i < LEVELS; i++) {
    const next = [];
    for (let j = 0; j < level.length; j += 2) next.push(H([level[j], level[j + 1] ?? zeros[i]]));
    level = next;
  }
  return level[0];
}

/** A V4 lender lock's field, the circuit's `lf`: what the lender builds its lock leaf over. */
export async function v4LockField(loanKey, round) {
  const { H } = await loadKit();
  return H([T.V4ROUND, loanKey, round]);
}

/** ../lib/lock_v4.circom LockV4. */
export async function lockV4({ field, ownerPk, ns, amount, b, unlockS }) {
  const { H } = await loadKit();
  const lockPk = H([T.V4LOCK, field, ownerPk, H([ns]), unlockS]);
  const lock = H([amount, lockPk, b]);
  return { lockPk, lock, N: H([T.V4LNULL, ns, lock]) };
}

export async function venueOf(market, poolL, poolC) {
  const { H } = await loadKit();
  return H([T.VENUE, BigInt(market) % R, BigInt(poolL) % R, BigInt(poolC) % R]);
}

export { merkleRoot };

// node ref.mjs <inputs dir> <dir of la.public.<action>.json> [S3]: one line per action and digest, exit 1 on a mismatch.
async function main([inputsDir, publicDir, mutant]) {
  const { readFileSync } = await import("node:fs");
  let bad = 0;
  for (const action of ACTIONS) {
    const input = JSON.parse(readFileSync(join(inputsDir, `${action}.json`), "utf8"));
    const got = JSON.parse(readFileSync(join(publicDir, `la.public.${action}.json`), "utf8"));
    const { publics } = await publicsOf(input, { mutant });
    const row = PUBLICS.map((k, i) => (publics[k].toString() === got[i] ? `${k}=ok` : `${k}=MISMATCH`));
    bad += row.filter((r) => r.endsWith("MISMATCH")).length;
    console.log(`${action.padEnd(13)} ${row.join(" ")}`);
  }
  console.log(`${bad} mismatches over ${ACTIONS.length * PUBLICS.length} values`);
  process.exitCode = bad ? 1 : 0;
}

if (process.argv[1] === fileURLToPath(import.meta.url)) await main(process.argv.slice(2));
