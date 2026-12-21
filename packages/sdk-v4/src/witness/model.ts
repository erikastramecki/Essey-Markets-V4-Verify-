import { refuse } from "../errors.ts";

import * as v3 from "../v3/index.ts";
import { R, loadKit, type Kit, type Point } from "./kit.ts";

// A port of circuits/v4/loan_action/ref.mjs `publicsOf`, the model the batch checked against the circuit and Move.
// test/model.test.ts holds it equal to ref.mjs on every action of gen-inputs.mjs.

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
] as const;
export type Action = (typeof ACTIONS)[number];

export const LEVELS = 20;
/** `spent_imt.move` LEVELS, `spent_imt.circom` IMT_LEVELS. */
export const IMT_LEVELS = 32;

/** `loan_action.circom` scalar inputs (lines 47-196, then section 19), in declaration order. */
export const SCALARS = [
  "act",
  "venue",
  "loanKey",
  "borrowerPk",
  "stKey",
  "st",
  "round",
  "nonce",
  "ltv_bps",
  "termsCommit",
  "collNote",
  "reqCommit",
  "close_s",
  "settle_by_s",
  "floor_price",
  "floor_expo",
  "hb_expiry_s",
  "hb_at_s",
  "locked",
  "feeCommitL",
  "cfgVerL",
  "feeCommitC",
  "cfgVerC",
  "liq_bps",
  "bonus_bps",
  "keeper_liq_bps",
  "keeper_default_bps",
  "c_dec",
  "l_dec",
  "hb_gap_s",
  "stIndex",
  "stRoot",
  "dummySeedSt",
  "stKeyNew",
  "now_s",
  "gridStart_s",
  "pDown",
  "pUpSpot",
  "pUpEma",
  "expo",
  "hMarket",
  "ltvNow",
  "extHash",
  "relayerField",
  "dir",
  "hDirOther",
  "faultRoot",
  "faultIndex",
  "rootL",
  "rootC",
  "cAmt",
  "reclaimKey",
  "reclaimRound",
  "lockAmt",
  "ns",
  "lockB",
  "unlock_s",
  "lockIndex",
  "lenderPkNew",
  "encX",
  "encY",
  "authSk",
  "principal",
  "max_rate_bps",
  "term_ms",
  "salt_req",
  "q_term",
  "r_term",
  "q_intr",
  "r_intr",
  "reqNew",
  "kWin",
  "collAmt",
  "collBlind",
  "owed",
  "maturity_s",
  "lenderPk",
  "hRest",
  "principalOld",
  "rateOld",
  "encXOld",
  "encYOld",
  "saltOld",
  "addAmt",
  "expQ",
  "hbK",
  "q_spot",
  "r_spot",
  "q_ema",
  "r_ema",
  "q_target",
  "r_target",
  "q_seize",
  "r_seize",
  "q_kf",
  "r_kf",
  "fee_bps",
  "fee_min",
  "fee_max",
  "fee_pk",
  "tX",
  "tY",
  "fee_salt",
  "eph",
  "e1",
  "e2",
  "kX",
  "kY",
  "e3",
  "imtRoot",
  "imtLowValue",
  "imtLowNextIndex",
  "imtLowNextValue",
  "imtLowIndex",
] as const;

export const VECTORS = {
  stPath: LEVELS,
  faultPath: LEVELS,
  floorPub: 3,
  dummySeed: 4,
  outPk: 8,
  outBlind: 8,
  inAmount: 2,
  inPrivateKey: 2,
  inBlinding: 2,
  inPathIndices: 2,
  jsNull: 2,
  lockPath: LEVELS,
  fill: 8,
  imtPath: IMT_LEVELS,
} as const;

type Scalar = (typeof SCALARS)[number];
type Vector = keyof typeof VECTORS;

/** The inputs that open the old leaf (`loan_action.circom` StateLeaf), in leaf order. */
export const LEAF_INPUTS = [
  "loanKey",
  "borrowerPk",
  "stKey",
  "st",
  "round",
  "nonce",
  "ltv_bps",
  "termsCommit",
  "collNote",
  "reqCommit",
  "close_s",
  "settle_by_s",
  "floor_price",
  "floor_expo",
  "hb_expiry_s",
  "hb_at_s",
  "locked",
] as const;

export type LoanActionInput = Record<Scalar, bigint> &
  Record<Vector, bigint[]> & { inPathElements: [bigint[], bigint[]] };

/** `hA`, `hB`: public slots 2 and 3, pool L's and pool C's rows when `dir` is 1 (every one-market entry). */
export type Publics = {
  stNull: bigint;
  stLeaf: bigint;
  hA: bigint;
  hB: bigint;
  hDel: bigint;
  hCtx: bigint;
  stRoot: bigint;
  /** KEEPER_READ's spent-IMT root, one of the book's ring (`state_book::is_known_imt_root`); 0 on every other action. */
  imtRoot: bigint;
};

/** `action.move` `act` order (81-110): what Move rebuilds the publics from, beside the context it reads itself. */
export type CallRows = {
  nullsL: bigint[];
  leavesL: bigint[];
  nullsC: bigint[];
  leavesC: bigint[];
  delivery: bigint[];
  c1: bigint[];
  h1: bigint;
  hCfg: bigint;
  /** This loan's market direction digest, which `act_pair` folds beside the pair's other one. */
  hDir: bigint;
};

/** One output leaf's opening: the leaf is `H([amount, pk, blinding])`. */
export type NoteOpening = { amount: bigint; pk: bigint; blinding: bigint };

export type ActionModel = {
  publics: Publics;
  oldLeaf: bigint;
  /** The root the old leaf's path gives, for the actions that open an old leaf; null for OPEN, NOOP and RECLAIM. */
  stRootFromPath: bigint | null;
  call: CallRows;
  /** Each output leaf's opening, in `call.leavesL` and `call.leavesC` order: the leaves are hashed from these. */
  openings: { L: NoteOpening[]; C: NoteOpening[] };
  /** The new leaf's own fields, named as the old opening's inputs are. */
  next: Record<(typeof LEAF_INPUTS)[number], bigint>;
  /** The new leaf's opening as the keeper reads it from `c1` (`loan_action.circom` kOpen, 32 values). */
  kOpen: bigint[];
  /** The terms rest a SETTLE or REFI_SETTLE writes, which REPAY opens later; the old one for every other action. */
  restNew: { principalOld: bigint; rateOld: bigint; encXOld: bigint; encYOld: bigint; saltOld: bigint };
};

const TAG = Object.fromEntries(
  Object.entries({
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
    V4KRNULL: "ess4/krnull",
    V4KREAD: "ess4/kread",
    V4IMT: "ess4/imt",
    V4LMASK: "ess4/lmask",
    V4ROUND: "ess4/round",
    V4LOCK: "ess4/lock",
    V4LNULL: "ess4/lnull",
    LOCKB: "ess3/lockb",
    VENUE: "ess4/venue",
    DUMMY: "ess3/dummy",
    FBLIND: "ess3/fblind",
    LOCK_COLL: "ess3/lockcoll",
    BLIND: "ess3/blind",
    TERMS: "ess3/terms",
    TREST: "ess3/trest",
  }).map(([k, v]) => [k, v3.tagToField(v)]),
) as Record<string, bigint>;
export { TAG };

const TERM_DEN = 315_360_000_000n;

function selectors(act: number) {
  const is = (...names: Action[]) => names.includes(ACTIONS[act]);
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
    /** `loan_action.circom:421`: these need knowledge of the key behind `borrowerPk`. */
    borrowerSigned: is("settle", "heartbeat", "topup", "refi_open", "refi_settle", "refi_cancel"),
    /** `loan_action.circom:264-267`: refused at a zero price. */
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

const NEW_STATE: Partial<Record<Action, bigint>> = {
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

/** `circuits/v3/lib/interest.circom`: whole seconds, interest rounded up. */
export function owedOf(principal: bigint, rate: bigint, termMs: bigint) {
  const termS = termMs / 1000n;
  return { owed: principal + (principal * rate * termS + TERM_DEN - 1n) / TERM_DEN, termS };
}

export function merkleRoot(H: Kit["H"], leaf: bigint, index: bigint, path: readonly bigint[]): bigint {
  return path.reduce((cur, el, i) => ((index >> BigInt(i)) & 1n ? H([el, cur]) : H([cur, el])), leaf);
}

export const CFG_INPUTS = [
  "feeCommitL",
  "cfgVerL",
  "feeCommitC",
  "cfgVerC",
  "liq_bps",
  "bonus_bps",
  "keeper_liq_bps",
  "keeper_default_bps",
  "c_dec",
  "l_dec",
  "hb_gap_s",
] as const;

export const cfgValues = (x: Record<(typeof CFG_INPUTS)[number], bigint>) => [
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

type LeafFields = {
  loanKey: bigint;
  borrowerPk: bigint;
  stKey: bigint;
  st: bigint;
  round: bigint;
  nonce: bigint;
  ltv: bigint;
  terms: bigint;
  coll: bigint;
  req: bigint;
  close: bigint;
  settleBy: bigint;
  floor: bigint;
  floorExpo: bigint;
  hbExp: bigint;
  hbAt: bigint;
  locked: bigint;
};

function leafHash(H: Kit["H"], tag: bigint, venue: bigint, f: LeafFields, hCfg: bigint): bigint {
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
    H([TAG.STROUND, f.req, f.close, f.settleBy]),
    H([TAG.STCOVER, f.floor, f.floorExpo, f.hbExp, f.hbAt, f.locked]),
    hCfg,
  ]);
}

const fieldsOf = (x: Record<(typeof LEAF_INPUTS)[number], bigint>): LeafFields => ({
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
});

/** A live loan's state leaf, as `Acted.st_leaf` holds it: the opening under its venue and snapshot config. */
export async function stateLeaf(
  venue: bigint,
  leaf: Record<(typeof LEAF_INPUTS)[number], bigint>,
  cfg: Record<(typeof CFG_INPUTS)[number], bigint>,
): Promise<bigint> {
  const { H } = await loadKit();
  return leafHash(H, TAG.ST, venue, fieldsOf(leaf), H([TAG.STCFG, ...cfgValues(cfg)]));
}

function keeperMasks(k: Kit, s3: bigint): bigint[] {
  const pad = Array.from({ length: 13 }, () => 0n);
  return [0n, 1n].flatMap((b) => k.Hx([TAG.V4KMASK, s3, b, ...pad], 16));
}

/** The 32-value opening `c1` hides, given `shared` = k·e3 for the keeper scalar k (ref.mjs `keeperOpen`). */
export async function keeperOpen(c1: readonly bigint[], shared: Point): Promise<bigint[]> {
  const masks = keeperMasks(await loadKit(), shared[0]);
  return c1.slice(2).map((c, i) => (c - masks[i] + R) % R);
}

/** `c1` = [e3x, e3y, kct0..kct31]: Poseidon16(DOM_V4K, e3x, e3y, kct0..12) -> 16 -> 5 (`outer.move` inner_digest). */
export function innerDigest(H: Kit["H"], c1: readonly bigint[]): bigint {
  const a = H([TAG.V4K, ...c1.slice(0, 15)]);
  const b = H([a, ...c1.slice(15, 30)]);
  return H([b, ...c1.slice(30, 34)]);
}

/** `digests::venue`: the market and its two pools, each id reduced into the field. */
export async function venueOf(market: string, poolL: string, poolC: string): Promise<bigint> {
  const { H } = await loadKit();
  return H([TAG.VENUE, BigInt(market) % R, BigInt(poolL) % R, BigInt(poolC) % R]);
}

/** `spent_imt.circom` SpentGap: `spend` lies strictly inside the gap of a leaf in the spent IMT under `imtRoot`. */
function assertImtGap(H: Kit["H"], spend: bigint, x: LoanActionInput) {
  const gapLeaf = H([TAG.V4IMT, x.imtLowValue, x.imtLowNextIndex, x.imtLowNextValue]);
  if (merkleRoot(H, gapLeaf, x.imtLowIndex, x.imtPath) !== x.imtRoot) refuse("IMT_NOT_IN_TREE");
  const inGap = x.imtLowValue < spend && (x.imtLowNextValue === 0n || spend < x.imtLowNextValue);
  if (!inGap) refuse("IMT_GAP");
}

/** The eight publics of `loan_action.circom` and the rows Move takes, or a refusal where the circuit has no witness. */
export async function actionModel(x: LoanActionInput): Promise<ActionModel> {
  const k = await loadKit();
  const { H, Hx, mul, base8 } = k;
  const act = Number(x.act);
  if (!(Number.isInteger(act) && act >= 0 && act < ACTIONS.length)) refuse("ACT_UNKNOWN");
  const s = selectors(act);
  const note = (amount: bigint, pk: bigint, blinding: bigint): NoteOpening => ({ amount, pk, blinding });
  const leafOf = (o: NoteOpening) => H([o.amount, o.pk, o.blinding]);
  const pad = (i: number) => note(0n, x.outPk[i], x.outBlind[i]);

  const hCfg = H([TAG.STCFG, ...cfgValues(x)]);
  const oldLeaf = leafHash(H, TAG.ST, x.venue, fieldsOf(x), hCfg);

  let stNull = H([TAG.STNULL, x.stKey, oldLeaf]);
  if (s.is("keeper_read")) stNull = H([TAG.V4KRNULL, x.stKey, oldLeaf]);
  if (s.is("open")) stNull = H([TAG.STOPEN, x.loanKey, 0n]);
  if (s.noLoan) stNull = H([TAG.STDUMMY, x.dummySeedSt, 0n]);

  if (s.needsPrice && x.pUpSpot === 0n) refuse("NEEDS_PRICE");
  const authPk = H([x.authSk]);
  if (s.borrowerSigned && authPk !== x.borrowerPk) refuse("NOT_BORROWER");
  const collLockPk = H([TAG.LOCK_COLL, x.loanKey, x.borrowerPk, 0n]);
  const collNoteNow = leafOf(note(x.collAmt, collLockPk, x.collBlind));
  const roundNew = s.is("open") ? 0n : x.round + (s.is("refi_open") ? 1n : 0n);
  const req = H([
    TAG.V4REQ,
    roundNew,
    x.principal,
    x.max_rate_bps,
    x.term_ms,
    x.borrowerPk,
    collNoteNow,
    x.salt_req,
  ]);
  const { owed: owedNew, termS } = owedOf(x.principal, x.max_rate_bps, x.term_ms);
  const roundField = s.is("reclaim")
    ? H([TAG.V4ROUND, x.reclaimKey, x.reclaimRound])
    : H([TAG.V4ROUND, x.loanKey, x.round]);
  const saltT = H([TAG.V4TSALT, x.act, roundField, x.ns]);
  const restNew = H([TAG.TREST, x.principal, x.max_rate_bps, H([x.encX, x.encY]), saltT]);
  const termsNew = H([TAG.TERMS, owedNew, x.now_s + termS, x.borrowerPk, x.lenderPkNew, restNew]);

  const lockKey = H([TAG.V4LOCK, roundField, s.lockLoan ? x.lenderPkNew : authPk, H([x.ns]), x.unlock_s]);
  const lockLeaf = H([x.lockAmt, lockKey, x.lockB]);
  const lockN = H([TAG.V4LNULL, x.ns, lockLeaf]);
  if (s.lockOn && merkleRoot(H, lockLeaf, x.lockIndex, x.lockPath) !== x.rootL) refuse("LOCK_NOT_IN_POOL");
  // `loan_action.circom:518-527`: without this a lock whose blind is off fails only inside the witness.
  if (s.lockLoan && x.lockB !== H([TAG.LOCKB, x.ns, H([x.encX, x.encY])])) refuse("LOCK_BLIND");

  const feeOn = s.lockLoan || s.is("repay") || (s.is("reclaim") && x.now_s < x.unlock_s);
  const fee = feeOn && x.fee_bps !== 0n ? x.fee_min : 0n;
  const feeS = mul(x.eph, [x.tX, x.tY])[0];
  const [ephX, ephY] = mul(x.eph, base8);
  const feeNote = note(fee, x.fee_pk, H([TAG.FBLIND, feeS]));
  const feeCt = (fee + H([TAG.FBLIND, feeS, 1n])) % R;

  const pub1: readonly [bigint, bigint] = s.lockLoan ? [x.encX, x.encY] : base8;
  const pub2: readonly [bigint, bigint] = s.toStored ? [x.encXOld, x.encYOld] : base8;
  const [e1x, e1y] = mul(x.e1, base8);
  const [e2x, e2y] = mul(x.e2, base8);
  const s1 = mul(x.e1, pub1)[0];
  const s2 = mul(x.e2, pub2)[0];
  const mask = (sx: bigint, i: bigint) => H([TAG.V4MASK, x.act, sx, i]);
  const rL = H([TAG.V4LBLIND, x.act, s2]);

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
  const outBlind = (i: bigint) => H([TAG.BLIND, x.collBlind, i, x.nonce]);
  const out0 = note(out0Amt, out0Pk, outBlind(0n));
  const out1 = s.seizing
    ? note(avail - seize, x.borrowerPk, outBlind(1n))
    : note(0n, x.outPk[6], x.outBlind[6]);
  const out2 = note(keeperFee, x.outPk[7], x.outBlind[7]);

  const dummy = (i: number) => H([TAG.DUMMY, x.dummySeed[i]]);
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
  const openingsL = [l0, l1, l2, pad(3)];
  const c0 = s.unlockers ? out0 : note(s.jsC ? x.cAmt : 0n, x.outPk[4], x.outBlind[4]);
  const openingsC = [c0, s.laneL ? pad(5) : feeNote, out1, out2];
  const leavesL = openingsL.map(leafOf);
  const leavesC = openingsC.map(leafOf);

  const stKeyOut = s.lockLoan ? x.stKeyNew : x.stKey;
  let ct1 = x.fill[0];
  if (s.lockLoan) ct1 = (x.collAmt + mask(s1, 1n)) % R;
  if (s.is("topup")) ct1 = (out0Amt + mask(s2, 4n)) % R;
  if (s.is("refi_open")) ct1 = (x.reqNew + mask(s2, 4n)) % R;
  const ct2 = s.lockLoan ? (x.collBlind + mask(s1, 2n)) % R : x.fill[1];
  const ct3 = s.lockLoan ? (stKeyOut + mask(s1, 3n)) % R : x.fill[2];

  const hbRungs = [1n, 4n, 8n];
  const floorSel = hbRungs.includes(x.hbK) ? x.floorPub[hbRungs.indexOf(x.hbK)] : 0n;
  const coverKeep = !(s.is("heartbeat", "open", "repay") || s.lockLoan || s.unlockers);
  const keepOr = (keep: boolean, v: bigint) => (keep ? v : 0n);
  const isHb = s.is("heartbeat");
  let ltvNew = x.ltv_bps;
  if (s.is("open")) ltvNew = x.ltvNow;
  if (s.lockLoan && x.ltvNow < x.ltv_bps) ltvNew = x.ltvNow;
  let collNew = x.collNote;
  if (s.is("open")) collNew = collNoteNow;
  if (s.relock) collNew = leafOf(out0);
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

  const next: LeafFields = {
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
  const newLeaf = leafHash(H, s.padLeaf ? TAG.STPAD : TAG.ST, x.venue, next, hCfg);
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
  const masks = keeperMasks(k, mul(x.e3, [x.kX, x.kY])[0]);
  const c1 = [e3x, e3y, ...kOpen.map((v, i) => (v + masks[i]) % R)];
  const lm = Hx([TAG.V4LMASK, x.act, s1, 0n, 0n], 5);
  const view = [x.loanKey, x.borrowerPk, next.nonce, next.ltv, x.reqCommit];
  const cts = view.map((v, i) => (s.lockLoan ? (v + lm[i]) % R : x.fill[3 + i]));
  const delivery = [ephX, ephY, feeCt, e1x, e1y, e2x, e2y, ct1, ct2, ct3, ...cts];
  const h1 = innerDigest(H, c1);

  const hPx = H([TAG.V4PX, x.pDown, x.pUpSpot, x.pUpEma, ...x.floorPub, x.expo]);
  const hDir = H([TAG.V4DIR, x.venue, hPx, x.hMarket, x.ltvNow]);
  if (x.dir !== 0n && x.dir !== 1n) refuse("DIR_NOT_BIT");
  const [hDirAB, hDirBA] = x.dir === 1n ? [x.hDirOther, hDir] : [hDir, x.hDirOther];
  if (s.is("fault") && merkleRoot(H, oldLeaf, x.faultIndex, x.faultPath) !== x.faultRoot)
    refuse("NOT_FAULTED");
  if (!s.is("keeper_read") && x.imtRoot !== 0n) refuse("IMT_ROOT_OFF_READ");
  if (s.is("keeper_read")) assertImtGap(H, H([TAG.STNULL, x.stKey, oldLeaf]), x);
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
      hA: H([TAG.V4L, ...rowsA]),
      hB: H([TAG.V4C, ...rowsB]),
      hDel: H([TAG.V4D, ...delivery]),
      hCtx: H([TAG.V4CTX2, ...ctx, 0n]),
      stRoot: x.stRoot,
      imtRoot: x.imtRoot,
    },
    oldLeaf,
    stRootFromPath: hasOld ? merkleRoot(H, oldLeaf, x.stIndex, x.stPath) : null,
    call: { nullsL: [nL0, nL1], leavesL, nullsC: [nC0, nC1], leavesC, delivery, c1, h1, hCfg, hDir },
    openings: { L: openingsL, C: openingsC },
    next: {
      loanKey: next.loanKey,
      borrowerPk: next.borrowerPk,
      stKey: next.stKey,
      st: next.st,
      round: next.round,
      nonce: next.nonce,
      ltv_bps: next.ltv,
      termsCommit: next.terms,
      collNote: next.coll,
      reqCommit: next.req,
      close_s: next.close,
      settle_by_s: next.settleBy,
      floor_price: next.floor,
      floor_expo: next.floorExpo,
      hb_expiry_s: next.hbExp,
      hb_at_s: next.hbAt,
      locked: next.locked,
    },
    kOpen,
    restNew: s.lockLoan
      ? {
          principalOld: x.principal,
          rateOld: x.max_rate_bps,
          encXOld: x.encX,
          encYOld: x.encY,
          saltOld: saltT,
        }
      : {
          principalOld: x.principalOld,
          rateOld: x.rateOld,
          encXOld: x.encXOld,
          encYOld: x.encYOld,
          saltOld: x.saltOld,
        },
  };
}

export type Text = string | Text[];

const text = (v: unknown): Text => (Array.isArray(v) ? v.map(text) : String(v));

/** Every value as the decimal text snarkjs reads. */
export const circuitInput = (x: LoanActionInput): Record<string, Text> =>
  Object.fromEntries(Object.entries(x).map(([key, v]) => [key, text(v)]));
