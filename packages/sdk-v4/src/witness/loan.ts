import { refuse } from "../errors.ts";
import { SpentImt } from "../imt.ts";
import { NOW_STEP_S } from "../time.ts";

import * as v3 from "../v3/index.ts";
import {
  EMPTY_FAULT_ROOT,
  idle,
  interestRow,
  KEEPER_FEE_SLOT,
  padOpening,
  paidTo,
  spendOf,
  valueAt,
  type Built,
  type Draw,
  type MarketContext,
  type Moment,
  type Receive,
  type SpendNote,
} from "./build.ts";
import { loadKit } from "./kit.ts";
import {
  ACTIONS,
  TAG,
  actionModel,
  owedOf,
  stateLeaf,
  venueOf,
  type Action,
  type LoanActionInput,
} from "./model.ts";

/** The leaf's own fields, as the action that wrote it left them (`loan_action.circom` StateLeaf). */
export type LeafOpening = {
  loanKey: bigint;
  borrowerPk: bigint;
  stKey: bigint;
  st: bigint;
  round: bigint;
  nonce: bigint;
  ltv_bps: bigint;
  termsCommit: bigint;
  collNote: bigint;
  reqCommit: bigint;
  close_s: bigint;
  settle_by_s: bigint;
  floor_price: bigint;
  floor_expo: bigint;
  hb_expiry_s: bigint;
  hb_at_s: bigint;
  locked: bigint;
};

/** The market config OPEN snapshotted into the leaf (`StateCfg`); later actions pay fees under it, not the live one. */
export type StateCfg = {
  feeCommitL: bigint;
  cfgVerL: bigint;
  feeCommitC: bigint;
  cfgVerC: bigint;
  liq_bps: bigint;
  bonus_bps: bigint;
  keeper_liq_bps: bigint;
  keeper_default_bps: bigint;
  c_dec: bigint;
  l_dec: bigint;
  hb_gap_s: bigint;
};

export type Terms = { owed: bigint; maturity_s: bigint; lenderPk: bigint; hRest: bigint };
export type TermsRest = {
  principalOld: bigint;
  rateOld: bigint;
  encXOld: bigint;
  encYOld: bigint;
  saltOld: bigint;
};

/** A loan's current leaf as the follower keeps it: the opening, its place in the book, and the snapshot's fee openings. */
export type LoanView = {
  leaf: LeafOpening;
  cfg: StateCfg;
  stIndex: bigint;
  stPath: bigint[];
  /** Openings of `cfg.feeCommitL` and `cfg.feeCommitC`. */
  fees: { L: v3.FeeCommitInput; C: v3.FeeCommitInput };
  coll: { collAmt: bigint; collBlind: bigint };
  terms?: Terms;
  rest?: TermsRest;
  /** The loan's own key (`buildOpen` `authSk`), for the acts `loan_action.circom:421` signs. */
  authSk?: bigint;
  /** The open round's request, which SETTLE proves it opens (`loan_action.circom:465`). */
  request?: LoanRequest;
  /** A seized loan's two payouts (`loan_action.circom:728-737`): the lender's note and the borrower's remainder. */
  seized?: { lender: bigint; remainder: bigint };
  /** The leaf's place in the book's fault tree once `prove_fault` marked it, under `Moment.faultRoot`. */
  fault?: { index: bigint; path: bigint[] };
};

export type LoanRequest = { principal: bigint; maxRateBps: bigint; termMs: bigint; saltReq: bigint };

/** A LockV4 leaf of pool L: its amount, nullifier secret, blind, unlock second, and place in the pool's tree. */
export type LockOpening = {
  amount: bigint;
  ns: bigint;
  b: bigint;
  unlockS: bigint;
  index: bigint;
  path: bigint[];
};

/** `loan_action.circom:399-404`: the old state each action opens. */
const STATES: Partial<Record<Action, bigint[]>> = {
  settle: [1n],
  cancel: [1n],
  heartbeat: [2n],
  topup: [2n],
  refi_open: [2n],
  repay: [2n, 8n],
  liquidate: [2n, 8n],
  default: [2n, 8n],
  fault: [2n, 8n],
  keeper_read: [2n, 8n],
  refi_settle: [8n],
  refi_cancel: [8n],
  release: [3n],
  reclaim_coll: [7n],
};

/** True when `act` can open a leaf in state `st`: what a caller checks from its record before any fee is asked. */
export const opensFrom = (act: Action, st: bigint) => STATES[act]?.includes(st) ?? false;

const LANE_L: Action[] = ["settle", "refi_settle", "reclaim", "repay"];
const HB_RUNGS = [1n, 4n, 8n];
const NO_TERMS: Terms = { owed: 0n, maturity_s: 0n, lenderPk: 0n, hRest: 0n };
const TERMS_ACTS: Action[] = ["heartbeat", "repay", "liquidate", "default", "fault"];

/**
 * run 5 item 4: 57 fee asks went to refusals that sent nothing. These are the refusals a `build*` makes from the
 * loan's own record, for a caller to make before any fee or chain read: the rung, then the state (an unsettled loan
 * reads WRONG_STATE, as the settle pre-check answers it), then the terms opening a loan in that state must hold.
 */
export function assertActRecord(
  act: Action,
  loan: Pick<LoanView, "leaf" | "terms" | "rest">,
  p: { hbK?: bigint } = {},
): void {
  if (act === "heartbeat" && (p.hbK === undefined || !HB_RUNGS.includes(p.hbK))) refuse("HB_RUNG");
  if (!opensFrom(act, loan.leaf.st)) refuse("WRONG_STATE");
  if (TERMS_ACTS.includes(act) && !loan.terms) refuse("NO_TERMS");
  if (act === "repay" && !loan.rest) refuse("NO_TERMS");
}

/**
 * Every action that opens an old leaf: the leaf, its path and its snapshot config replace the idle values; the fee
 * lane runs on the snapshot's opening. Refused before any proof: a leaf whose state the action cannot open, fee
 * openings that are not the snapshot's, and a leaf whose path does not reach the book root the proof names.
 */
async function fromLeaf(
  act: Action,
  ctx: MarketContext,
  at: Moment,
  loan: LoanView,
  extra: Partial<LoanActionInput>,
  draw: Draw,
  to?: { receive: Receive; slot: number },
): Promise<Built> {
  if (!opensFrom(act, loan.leaf.st)) refuse("WRONG_STATE");
  if (v3.feeCommit(loan.fees.L) !== loan.cfg.feeCommitL || v3.feeCommit(loan.fees.C) !== loan.cfg.feeCommitC)
    refuse("FEE_OPENING");
  const lane = LANE_L.includes(act) ? loan.fees.L : loan.fees.C;
  const base = await idle(ACTIONS.indexOf(act), ctx, at, draw);
  const input: LoanActionInput = {
    ...base,
    ...loan.leaf,
    ...loan.cfg,
    stIndex: loan.stIndex,
    stPath: loan.stPath,
    ...loan.coll,
    ...(loan.terms ?? NO_TERMS),
    ...(loan.rest ?? {}),
    ...(loan.authSk === undefined ? {} : { authSk: loan.authSk }),
    fee_bps: lane.bps,
    fee_min: lane.min,
    fee_max: lane.max,
    fee_pk: lane.pk,
    tX: lane.tx,
    tY: lane.ty,
    fee_salt: lane.salt,
    ...(to ? paidTo(base, to.receive, to.slot) : {}),
    ...extra,
  };
  const model = await actionModel(input);
  if (model.stRootFromPath !== at.stRoot) refuse("LEAF_NOT_IN_BOOK");
  return { input, model, ...(to ? { paidPk: to.receive.pk } : {}) };
}

const needTerms = (loan: LoanView): Terms => loan.terms ?? refuse("NO_TERMS");

/** RELEASE (act 4): a repaid loan's collateral back to the borrower. */
export const buildRelease = (ctx: MarketContext, at: Moment, loan: LoanView, draw: Draw) =>
  fromLeaf("release", ctx, at, loan, {}, draw);

/** CANCEL (act 12): a request no lender settled. */
export const buildCancel = (ctx: MarketContext, at: Moment, loan: LoanView, draw: Draw) =>
  fromLeaf("cancel", ctx, at, loan, {}, draw);

/** RECLAIM_COLL (act 13): a cancelled request's collateral back to the borrower. */
export const buildReclaimColl = (ctx: MarketContext, at: Moment, loan: LoanView, draw: Draw) =>
  fromLeaf("reclaim_coll", ctx, at, loan, {}, draw);

/**
 * HEARTBEAT (act 5): the borrower re-proves cover at rung `hbK` of the published floors (`floor::floors`) and sets
 * the next expiry to `300 * expQ`.
 */
export async function buildHeartbeat(
  ctx: MarketContext,
  at: Moment,
  loan: LoanView,
  p: { hbK: bigint; expQ: bigint },
  draw: Draw,
): Promise<Built> {
  if (!HB_RUNGS.includes(p.hbK)) refuse("HB_RUNG");
  const floor = at.prices.floorPub[HB_RUNGS.indexOf(p.hbK)];
  needTerms(loan);
  return fromLeaf(
    "heartbeat",
    ctx,
    at,
    loan,
    { hbK: p.hbK, expQ: p.expQ, ...valueAt(loan.coll.collAmt, floor, loan.cfg, at.prices.expo) },
    draw,
  );
}

/** REPAY (act 3): two loan-pool notes holding exactly the owed amount, the flat fee and the change, paid to `receive`. */
export async function buildRepay(
  ctx: MarketContext,
  at: Moment,
  loan: LoanView,
  p: { notes: [SpendNote, SpendNote]; change: bigint; receive: Receive },
  draw: Draw,
): Promise<Built> {
  const { owed } = needTerms(loan);
  if (!loan.rest) refuse("NO_TERMS");
  const fee = loan.fees.L.bps === 0n ? 0n : loan.fees.L.min;
  if (p.notes[0].amount + p.notes[1].amount !== owed + fee + p.change) refuse("SPEND_SUM");
  const extra = { ...(await spendOf(p.notes)), cAmt: p.change };
  return fromLeaf("repay", ctx, at, loan, extra, draw, { receive: p.receive, slot: 2 });
}

/**
 * `gen-inputs.mjs:235-254` seizure: the owed plus bonus in collateral at `price`, capped at the collateral. The
 * scale sits on the numerator when `l_dec <= c_dec + expo`, else on the denominator (`value.circom:180-207` CollFor).
 */
function seizure(loan: LoanView, owed: bigint, price: bigint, expo: bigint, keeperBps: bigint) {
  const prodT = owed * (10_000n + loan.cfg.bonus_bps);
  const q_target = prodT / 10_000n;
  const shift = loan.cfg.c_dec + expo - loan.cfg.l_dec;
  const num = shift >= 0n ? q_target * 10n ** shift : q_target;
  const den = shift >= 0n ? price : price * 10n ** -shift;
  const seize = num / den > loan.coll.collAmt ? loan.coll.collAmt : num / den;
  return {
    q_target,
    r_target: prodT % 10_000n,
    q_seize: num / den,
    r_seize: num % den,
    q_kf: (seize * keeperBps) / 10_000n,
    r_kf: (seize * keeperBps) % 10_000n,
  };
}

/** `OverLine`: the debt is over `bps` of the collateral's worth. */
const overLine = (worth: bigint, debt: bigint, bps: bigint) => debt * 10_000n > worth * bps;

/** The caller of a seizure is its keeper: the note `receive` names takes the keeper's share (`loan_action.circom:738-741`). */
export type Seizer = { receive: Receive };

const toKeeper = (p: Seizer) => ({ receive: p.receive, slot: KEEPER_FEE_SLOT });

/** LIQUIDATE (act 7): over the liquidation line at both the spot and the EMA price (`loan_action.circom:659-661`). */
export async function buildLiquidate(
  ctx: MarketContext,
  at: Moment,
  loan: LoanView,
  p: Seizer,
  draw: Draw,
): Promise<Built> {
  const { owed } = needTerms(loan);
  const { pUpSpot, pUpEma, expo } = at.prices;
  const spot = valueAt(loan.coll.collAmt, pUpSpot, loan.cfg, expo);
  const ema = valueAt(loan.coll.collAmt, pUpEma, loan.cfg, expo);
  if (!overLine(spot.q_spot, owed, loan.cfg.liq_bps) || !overLine(ema.q_spot, owed, loan.cfg.liq_bps))
    refuse("NOT_UNDERWATER");
  const extra = {
    ...spot,
    q_ema: ema.q_spot,
    r_ema: ema.r_spot,
    ...seizure(loan, owed, pUpSpot, expo, loan.cfg.keeper_liq_bps),
  };
  return fromLeaf("liquidate", ctx, at, loan, extra, draw, toKeeper(p));
}

const DEFAULT_GRACE_S = 300n;

/**
 * Run 9 R-2: DEFAULT proves `now_s >= maturity_s + 300` (`loan_action.circom:666-672`, `health_parts.circom:54-73`);
 * earlier, the witness failed. `notBeforeMs` is the first clock second whose 15 s grid point reaches that second.
 */
export function assertDefaultDue(maturityS: bigint, nowS: bigint): void {
  const dueS = maturityS + DEFAULT_GRACE_S;
  if (nowS >= dueS) return;
  const step = BigInt(NOW_STEP_S);
  refuse("DEFAULT_EARLY", { notBeforeMs: Number(((dueS + step - 1n) / step) * step) * 1000 });
}

/** DEFAULT (act 8): the loan is past maturity; the seizure is priced at the up-window spot. */
export async function buildDefault(
  ctx: MarketContext,
  at: Moment,
  loan: LoanView,
  p: Seizer,
  draw: Draw,
): Promise<Built> {
  const { owed, maturity_s } = needTerms(loan);
  assertDefaultDue(maturity_s, at.nowS);
  const { pUpSpot, expo } = at.prices;
  const extra = {
    ...valueAt(loan.coll.collAmt, pUpSpot, loan.cfg, expo),
    ...seizure(loan, owed, pUpSpot, expo, loan.cfg.keeper_default_bps),
  };
  return fromLeaf("default", ctx, at, loan, extra, draw, toKeeper(p));
}

/** `loan_action.circom` req: the request commit of the leaf's round, over its collateral note. */
async function requestCommit(loan: LoanView, r: LoanRequest): Promise<bigint> {
  const { H } = await loadKit();
  const { loanKey, borrowerPk, round } = loan.leaf;
  const coll = H([loan.coll.collAmt, H([TAG.LOCK_COLL, loanKey, borrowerPk, 0n]), loan.coll.collBlind]);
  return H([TAG.V4REQ, round, r.principal, r.maxRateBps, r.termMs, borrowerPk, coll, r.saltReq]);
}

const lockInputs = (lock: LockOpening) => ({
  lockAmt: lock.amount,
  ns: lock.ns,
  lockB: lock.b,
  unlock_s: lock.unlockS,
  lockIndex: lock.index,
  lockPath: lock.path,
});

/**
 * SETTLE (act 2): the borrower takes a lender's LockV4 for the open request; the principal less the flat fee is paid
 * to `receive`. Refused before any proof: a request opening that is not the leaf's, a moment outside
 * `[close_s, settle_by_s]`, and an owed amount over the LTV line at the open price (`loan_action.circom:646-662,872`).
 * The new leaf's heartbeat expires 600 s after `now_s`.
 */
export async function buildSettle(
  ctx: MarketContext,
  at: Moment,
  loan: LoanView,
  p: { lock: LockOpening; lender: { pk: bigint; encX: bigint; encY: bigint }; receive: Receive },
  draw: Draw,
): Promise<Built> {
  const req = loan.request ?? refuse("REQUEST_OPENING");
  if ((await requestCommit(loan, req)) !== loan.leaf.reqCommit) refuse("REQUEST_OPENING");
  if (at.nowS < loan.leaf.close_s || at.nowS > loan.leaf.settle_by_s) refuse("SETTLE_WINDOW");
  const spot = valueAt(loan.coll.collAmt, at.prices.pDown, loan.cfg, at.prices.expo);
  if (overLine(spot.q_spot, owedOf(req.principal, req.maxRateBps, req.termMs).owed, ctx.ltvNow))
    refuse("OVER_LTV");
  const extra = {
    principal: req.principal,
    max_rate_bps: req.maxRateBps,
    term_ms: req.termMs,
    salt_req: req.saltReq,
    ...interestRow(req.principal, req.maxRateBps, req.termMs),
    ...lockInputs(p.lock),
    lenderPkNew: p.lender.pk,
    encX: p.lender.encX,
    encY: p.lender.encY,
    ...spot,
  };
  return fromLeaf("settle", ctx, at, loan, extra, draw, { receive: p.receive, slot: 0 });
}

/**
 * RECLAIM (act 14): the owner of a LockV4 takes it back, less the flat fee before `unlockS`, paid to `receive`. It
 * opens no loan, so its old opening is drawn as NOOP's and its fee lane is the live loan pool's.
 */
export async function buildReclaim(
  ctx: MarketContext,
  at: Moment,
  p: { lock: LockOpening; round: { loanKey: bigint; round: bigint }; ownerSk: bigint; receive: Receive },
  draw: Draw,
): Promise<Built> {
  const base = await idle(ACTIONS.indexOf("reclaim"), ctx, at, draw);
  const lane = ctx.feeL;
  const input: LoanActionInput = {
    ...base,
    ...padOpening(draw),
    authSk: p.ownerSk,
    reclaimKey: p.round.loanKey,
    reclaimRound: p.round.round,
    ...lockInputs(p.lock),
    fee_bps: lane.bps,
    fee_min: lane.min,
    fee_max: lane.max,
    fee_pk: lane.pk,
    tX: lane.tx,
    tY: lane.ty,
    fee_salt: lane.salt,
    ...paidTo(base, p.receive, 0),
  };
  return { input, model: await actionModel(input), paidPk: p.receive.pk };
}

/**
 * FAULT (act 16): a leaf `prove_fault` marked faulted is closed, all its collateral seized to the lender less the
 * keeper's share. Since P2.1 an ordinary action: the old leaf is shown at `loan.fault` in the fault tree whose root
 * (`at.faultRoot`) Move folds into hCtx, and a fresh pad leaf is written.
 */
export async function buildFault(
  ctx: MarketContext,
  at: Moment,
  loan: LoanView,
  p: Seizer,
  draw: Draw,
): Promise<Built> {
  needTerms(loan);
  const { index, path } = loan.fault ?? refuse("NOT_FAULTED");
  const kf = loan.coll.collAmt * loan.cfg.keeper_liq_bps;
  const extra = { faultIndex: index, faultPath: path, q_kf: kf / 10_000n, r_kf: kf % 10_000n };
  return fromLeaf("fault", ctx, at, loan, extra, draw, toKeeper(p));
}

/**
 * `loan_action.circom:915-935`: the cover has lapsed, or the floor is set, at the price's exponent, and the lower of
 * spot and EMA is under it.
 */
export function coverLapsed(leaf: LeafOpening, at: Pick<Moment, "nowS" | "prices">): boolean {
  if (leaf.hb_expiry_s <= at.nowS) return true;
  const { pUpSpot, pUpEma, expo } = at.prices;
  const low = pUpSpot < pUpEma ? pUpSpot : pUpEma;
  return leaf.floor_price !== 0n && leaf.floor_expo === expo && low < leaf.floor_price;
}

/**
 * KEEPER_READ (act 15): proves the leaf for `seal_policy::seal_approve_keeper_read*`, which puts DOM_V4KREAD in the
 * relayer slot and folds the empty fault root (`action.move` checked_publics). Writes nothing; refused COVER_LIVE
 * before any proof while the loan is covered. The leaf's own spend nullifier is shown to lie in a gap of the moment's
 * spent IMT, so a leaf a later action spent is refused LEAF_SUPERSEDED.
 */
export async function buildKeeperRead(
  ctx: MarketContext,
  at: Moment,
  loan: LoanView,
  draw: Draw,
): Promise<Built> {
  if (!opensFrom("keeper_read", loan.leaf.st)) refuse("WRONG_STATE");
  if (!coverLapsed(loan.leaf, at)) refuse("COVER_LIVE");
  const { H } = await loadKit();
  const venue = await venueOf(ctx.market.id, ctx.market.poolL, ctx.market.poolC);
  const spend = H([TAG.STNULL, loan.leaf.stKey, await stateLeaf(venue, loan.leaf, loan.cfg)]);
  const imt = at.imt ?? (await SpentImt.empty());
  const extra = { relayerField: TAG.V4KREAD, faultRoot: EMPTY_FAULT_ROOT, ...imt.opening(spend) };
  return fromLeaf("keeper_read", ctx, at, loan, extra, draw);
}
