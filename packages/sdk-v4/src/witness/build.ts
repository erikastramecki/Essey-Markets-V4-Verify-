import { randomBytes } from "node:crypto";

import { blake2b } from "@noble/hashes/blake2.js";
import { keccak_256 } from "@noble/hashes/sha3.js";

import { refuse } from "../errors.ts";
import type { SpentImt } from "../imt.ts";
import type { V4Market } from "../record.ts";
import type { V4Op, SnarkProof } from "../relay.ts";

import * as v3 from "../v3/index.ts";
import { R, loadKit } from "./kit.ts";
import {
  IMT_LEVELS,
  LEVELS,
  TAG,
  actionModel,
  venueOf,
  type ActionModel,
  type LoanActionInput,
} from "./model.ts";

/** `action.move` BLOB_LENS: sealed request, memo, keeper outer layer under Seal set v1. */
export const BLOB_LENS = [1024, 384, 1550] as const;
/** `action.move` OUTER_V2_LEN: the outer layer under `seal_set_v2`, whose two more servers add 65 bytes each. */
export const OUTER_V2_LEN = 1680;
export const ENC_BYTES = 128;

/** `action.move` assert_blobs: each slot at its length, the outer slot at v1's or v2's. */
export const blobsShaped = (blobs: readonly Uint8Array[]) =>
  blobs.length === BLOB_LENS.length &&
  blobs.every((b, i) => b.length === BLOB_LENS[i] || (i === 2 && b.length === OUTER_V2_LEN));
const U64_MAX = (1n << 64n) - 1n;
const WINDOW_STEPS = [1n, 6n, 24n, 72n];

/** What the chain says of a market when an action is built: its fee openings, rates, decimals and LTV line. */
export type MarketContext = {
  market: V4Market;
  /** The pools' live fee config openings (`FeeConfig` commit and version), loan pool then collateral pool. */
  feeL: v3.FeeCommitInput;
  feeC: v3.FeeCommitInput;
  feeCommitL: bigint;
  feeCommitC: bigint;
  /** `market::params` rates, `market::decimals` and `floor::hb_gap_s` (`action.move` market_cfg). */
  liq_bps: bigint;
  bonus_bps: bigint;
  keeper_liq_bps: bigint;
  keeper_default_bps: bigint;
  c_dec: bigint;
  l_dec: bigint;
  hb_gap_s: bigint;
  ltvNow: bigint;
  keeper: { x: bigint; y: bigint };
};

/** The moment an action is proved at: book and pool roots, and the prices `checked_publics` will accept. */
export type Moment = {
  nowS: bigint;
  gridStartS: bigint;
  stRoot: bigint;
  rootL: bigint;
  rootC: bigint;
  /** An `act_pair` call's fault root, any of the fault ring's; absent is `EMPTY_FAULT_ROOT`, what `act` folds. */
  faultRoot?: bigint;
  /** The book's spent IMT, which KEEPER_READ proves its leaf's gap in; absent is the empty tree. */
  imt?: SpentImt;
  prices: {
    pDown: bigint;
    pUpSpot: bigint;
    pUpEma: bigint;
    floorPub: [bigint, bigint, bigint];
    expo: bigint;
  };
};

/** `state_book.move` EMPTY_FAULT_ROOT: the empty depth-20 tree's root, the book's fault root before any fault. */
export const EMPTY_FAULT_ROOT =
  19476726467694243150694636071195943429153087843379888650723427850220480216251n;

export type Draw = { field(): bigint; scalar(): bigint };

/** Uniform field elements, and Baby Jubjub scalars in [1, subOrder) for every ECDH ephemeral. */
export async function cryptoDraw(): Promise<Draw> {
  const { subOrder } = await loadKit();
  const wide = () => BigInt(`0x${randomBytes(64).toString("hex")}`);
  return { field: () => wide() % R, scalar: () => (wide() % (subOrder - 1n)) + 1n };
}

const zeros = (n: number) => Array.from({ length: n }, () => 0n);
const many = (n: number, f: () => bigint) => Array.from({ length: n }, f);

function assertU64(...values: bigint[]) {
  if (values.some((v) => v < 0n || v > U64_MAX)) refuse("NOT_U64");
}

function assertFeeOpenings(ctx: MarketContext) {
  if (v3.feeCommit(ctx.feeL) !== ctx.feeCommitL || v3.feeCommit(ctx.feeC) !== ctx.feeCommitC)
    refuse("FEE_OPENING");
}

/** A note spend the circuit can read: two notes, amount, key and blinding each, at their pool indices and paths. */
export type SpendNote = { amount: bigint; sk: bigint; blinding: bigint; index: bigint; path: bigint[] };

export async function spendOf(notes: [SpendNote, SpendNote]) {
  const { H } = await loadKit();
  const commits = notes.map((n) => H([n.amount, H([n.sk]), n.blinding]));
  return {
    inAmount: notes.map((n) => n.amount),
    inPrivateKey: notes.map((n) => n.sk),
    inBlinding: notes.map((n) => n.blinding),
    inPathIndices: notes.map((n) => n.index),
    inPathElements: [notes[0].path, notes[1].path] as [bigint[], bigint[]],
    jsNull: notes.map((n, i) => H([commits[i], n.index, H([n.sk, commits[i], n.index])])),
  };
}

/** `action.move` market_cfg: what `hMarket` hashes of the market and both pools' fee configs. */
const marketDigest = (H: (xs: bigint[]) => bigint, ctx: MarketContext) =>
  H([
    TAG.STCFG,
    ctx.feeCommitL,
    ctx.feeL.version,
    ctx.feeCommitC,
    ctx.feeC.version,
    ctx.liq_bps,
    ctx.bonus_bps,
    ctx.keeper_liq_bps,
    ctx.keeper_default_bps,
    ctx.c_dec,
    ctx.l_dec,
    ctx.hb_gap_s,
  ]);

/** `digests::dir` of one market at `prices`: what `act_pair` folds for the direction a proof does not open. */
export async function dirDigest(ctx: MarketContext, prices: Moment["prices"]): Promise<bigint> {
  assertFeeOpenings(ctx);
  const { H } = await loadKit();
  const venue = await venueOf(ctx.market.id, ctx.market.poolL, ctx.market.poolC);
  const hPx = H([TAG.V4PX, prices.pDown, prices.pUpSpot, prices.pUpEma, ...prices.floorPub, prices.expo]);
  return H([TAG.V4DIR, venue, hPx, marketDigest(H, ctx), ctx.ltvNow]);
}

/**
 * The same action proved for `act_pair`: `dir` 0 is a loan on the pair's `Market<A, B>`, 1 on `Market<B, A>`, and
 * `hDirOther` the other market's `dirDigest`. Only the publics that name pools and markets move; the leaf does not.
 */
export async function paired(built: Built, dir: 0n | 1n, hDirOther: bigint): Promise<Built> {
  const input = { ...built.input, dir, hDirOther };
  return { ...built, input, model: await actionModel(input) };
}

/**
 * Every signal at the value no action of this kind reads, the rule of `gen-inputs.mjs` `base()`, with each free value
 * drawn fresh: the pads, dummy nullifiers, delivery fill and every ECDH ephemeral look the same in every action.
 */
export async function idle(
  act: number,
  ctx: MarketContext,
  at: Moment,
  draw: Draw,
): Promise<LoanActionInput> {
  assertFeeOpenings(ctx);
  const { H, base8 } = await loadKit();
  const lane = ctx.feeC;
  const idleNote = (index: bigint): SpendNote => ({
    amount: 0n,
    sk: draw.field(),
    blinding: draw.field(),
    index,
    path: zeros(LEVELS),
  });
  const spend = await spendOf([idleNote(0n), idleNote(1n)]);
  return {
    act: BigInt(act),
    venue: await venueOf(ctx.market.id, ctx.market.poolL, ctx.market.poolC),
    loanKey: 0n,
    borrowerPk: 0n,
    stKey: 0n,
    st: 0n,
    round: 0n,
    nonce: 0n,
    ltv_bps: 0n,
    termsCommit: 0n,
    collNote: 0n,
    reqCommit: 0n,
    close_s: 0n,
    settle_by_s: 0n,
    floor_price: 0n,
    floor_expo: 0n,
    hb_expiry_s: 0n,
    hb_at_s: 0n,
    locked: 0n,
    feeCommitL: ctx.feeCommitL,
    cfgVerL: ctx.feeL.version,
    feeCommitC: ctx.feeCommitC,
    cfgVerC: ctx.feeC.version,
    liq_bps: ctx.liq_bps,
    bonus_bps: ctx.bonus_bps,
    keeper_liq_bps: ctx.keeper_liq_bps,
    keeper_default_bps: ctx.keeper_default_bps,
    c_dec: ctx.c_dec,
    l_dec: ctx.l_dec,
    hb_gap_s: ctx.hb_gap_s,
    stIndex: 0n,
    stPath: zeros(LEVELS),
    stRoot: at.stRoot,
    dummySeedSt: draw.field(),
    stKeyNew: draw.field(),
    now_s: at.nowS,
    gridStart_s: at.gridStartS,
    pDown: at.prices.pDown,
    pUpSpot: at.prices.pUpSpot,
    pUpEma: at.prices.pUpEma,
    floorPub: [...at.prices.floorPub],
    expo: at.prices.expo,
    hMarket: marketDigest(H, ctx),
    ltvNow: ctx.ltvNow,
    extHash: 0n,
    relayerField: 0n,
    // The one-market `act` folds 0 as hDirAB; an `act_pair` call sets dir and the pair's other hDir instead.
    dir: 1n,
    hDirOther: 0n,
    faultRoot: at.faultRoot ?? EMPTY_FAULT_ROOT,
    faultIndex: 0n,
    faultPath: zeros(LEVELS),
    rootL: at.rootL,
    rootC: at.rootC,
    dummySeed: many(4, draw.field),
    outPk: many(8, draw.field),
    outBlind: many(8, draw.field),
    ...spend,
    cAmt: 0n,
    reclaimKey: 0n,
    reclaimRound: 0n,
    lockAmt: 0n,
    ns: draw.field(),
    lockB: 0n,
    unlock_s: 0n,
    lockIndex: 0n,
    lockPath: zeros(LEVELS),
    lenderPkNew: 0n,
    encX: base8[0],
    encY: base8[1],
    authSk: 1n,
    principal: 0n,
    max_rate_bps: 0n,
    term_ms: 0n,
    salt_req: 0n,
    ...interestRow(0n, 0n, 0n),
    reqNew: 0n,
    kWin: 0n,
    collAmt: 0n,
    collBlind: 0n,
    owed: 0n,
    maturity_s: 0n,
    lenderPk: 0n,
    hRest: 0n,
    principalOld: 0n,
    rateOld: 0n,
    encXOld: 0n,
    encYOld: 0n,
    saltOld: 0n,
    addAmt: 0n,
    expQ: 0n,
    hbK: 1n,
    q_spot: 0n,
    r_spot: 0n,
    q_ema: 0n,
    r_ema: 0n,
    q_target: 0n,
    r_target: 0n,
    q_seize: 0n,
    r_seize: 0n,
    q_kf: 0n,
    r_kf: 0n,
    fee_bps: lane.bps,
    fee_min: lane.min,
    fee_max: lane.max,
    fee_pk: lane.pk,
    tX: lane.tx,
    tY: lane.ty,
    fee_salt: lane.salt,
    eph: draw.scalar(),
    e1: draw.scalar(),
    e2: draw.scalar(),
    fill: many(8, draw.field),
    kX: ctx.keeper.x,
    kY: ctx.keeper.y,
    e3: draw.scalar(),
    imtRoot: 0n,
    imtLowValue: 0n,
    imtLowNextIndex: 0n,
    imtLowNextValue: 0n,
    imtLowIndex: 0n,
    imtPath: zeros(IMT_LEVELS),
  };
}

/** `paidPk` is the key of the `Receive` a builder was given: `noteSealer` refuses to leave its note without a box. */
export type Built = { input: LoanActionInput; model: ActionModel; paidPk?: bigint };

/** The note an action pays out to its caller: the key half `H(sk)` and the blinding, both the caller's own. */
export type Receive = { pk: bigint; blinding: bigint };

/**
 * `model.ts:503` out2, the keeper's share of a seizure. Left on idle's random key it is burned: no key spends it and
 * no box opens it.
 */
export const KEEPER_FEE_SLOT = 7;

/** Output `slot` (`model.ts:517,520,524,503`: l0 0, l2 2, c0 4, out2 7) is written to the caller's key, not idle's random one. */
export const paidTo = (base: LoanActionInput, to: Receive, slot: number) => ({
  outPk: base.outPk.with(slot, to.pk),
  outBlind: base.outBlind.with(slot, to.blinding),
});

/**
 * NOOP (act 0): a filler that spends a fresh dummy nullifier and writes a pad leaf. Its old opening is never checked
 * (`loan_action.circom` hasOld), so its hashed fields are drawn at random and its ranged fields are 0.
 */
export async function buildNoop(ctx: MarketContext, at: Moment, draw: Draw): Promise<Built> {
  const input = { ...(await idle(0, ctx, at, draw)), ...padOpening(draw) };
  return { input, model: await actionModel(input) };
}

/** The hashed fields of an opening no proof checks (NOOP, RECLAIM): random, so the pad leaf they hash to links nothing. */
export const padOpening = (draw: Draw) => ({
  loanKey: draw.field(),
  borrowerPk: draw.field(),
  stKey: draw.field(),
  termsCommit: draw.field(),
  collNote: draw.field(),
  reqCommit: draw.field(),
});

export type OpenParams = {
  /** The borrower's two collateral-pool notes; they must hold exactly `collAmt + change`. */
  notes: [SpendNote, SpendNote];
  collAmt: bigint;
  change: bigint;
  principal: bigint;
  maxRateBps: bigint;
  termMs: bigint;
  /** Bidding closes `kWin` steps of 300 s after `gridStart_s` (`loan_action.circom:860-864`). */
  kWin: bigint;
  /** The loan's own key, drawn fresh by the caller and kept: SETTLE, HEARTBEAT, TOPUP and the REFI steps need it. */
  authSk: bigint;
  /** Every `borrowerPk` an earlier loan of this state used. */
  usedBorrowerPks: ReadonlySet<bigint>;
  /** Where the `change` note is written. */
  receive: Receive;
};

/** `gen-inputs.mjs:226-230` valueAt: the collateral's worth in loan-coin units at `price`, floor and remainder. */
export function valueAt(collAmt: bigint, price: bigint, ctx: { c_dec: bigint; l_dec: bigint }, expo: bigint) {
  const n = collAmt * price * 10n ** ctx.l_dec;
  const den = 10n ** (ctx.c_dec + expo);
  return { q_spot: n / den, r_spot: n % den };
}

/** `circuits/v3/lib/interest.circom:33-52`: the rate and term every request's interest row takes. */
export const MAX_RATE_BPS = 10_000n;
export const MAX_TERM_MS = 7_776_000_000n;

const ceilDiv = (a: bigint, b: bigint) => (a + b - 1n) / b;

/**
 * The least collateral OPEN proves against `principal` (`loan_action.circom:645-656`: over when
 * `principal * 10000 > valueAt(collAmt, pDown) * ltvNow`), from the inverse of `valueAt`.
 */
export function minCollateral(
  principal: bigint,
  line: { ltvBps: bigint; c_dec: bigint; l_dec: bigint },
  price: { pDown: bigint; expo: bigint },
): bigint {
  const worth = ceilDiv(principal * 10_000n, line.ltvBps);
  return ceilDiv(worth * 10n ** (line.c_dec + price.expo), price.pDown * 10n ** line.l_dec);
}

/** Refused COLLATERAL_BELOW_LTV, naming the least collateral and the price, when OPEN's proof could not hold. */
export function assertOpenLine(
  p: { collAmt: bigint; principal: bigint },
  line: { ltvBps: bigint; c_dec: bigint; l_dec: bigint },
  price: { pDown: bigint; expo: bigint },
): void {
  if (price.pDown === 0n) refuse("NEEDS_PRICE");
  if (line.ltvBps === 0n) refuse("COLLATERAL_BELOW_LTV");
  const minCollAmt = minCollateral(p.principal, line, price);
  if (p.collAmt >= minCollAmt) return;
  const { pDown, expo } = price;
  refuse("COLLATERAL_BELOW_LTV", {
    line: { minCollAmt, collAmt: p.collAmt, decimals: line.c_dec, price: pDown, expo, ltvBps: line.ltvBps },
  });
}

export function assertOpenTerms(p: { principal: bigint; maxRateBps: bigint; termMs: bigint; kWin: bigint }) {
  if (p.principal === 0n) refuse("PRINCIPAL_ZERO");
  if (p.maxRateBps > MAX_RATE_BPS) refuse("RATE_RANGE");
  if (p.termMs > MAX_TERM_MS) refuse("TERM_RANGE");
  if (!WINDOW_STEPS.includes(p.kWin)) refuse("WINDOW_STEPS");
}

/** The floor is 10 times the loan pool's flat fee `feeL` (`minHiddenBase`), named in the refusal. */
export function assertFloor(principal: bigint, feeL: v3.FeeCommitInput, lDec: bigint) {
  const amount = v3.minHiddenBase(feeL);
  if (principal < amount) refuse("PRINCIPAL_BELOW_FLOOR", { floor: { amount, decimals: lDec } });
}

/**
 * OPEN (act 1): a new loan's first leaf, its collateral taken from two notes of the collateral pool. Refused before
 * any proof: a borrower key an earlier loan used (§7 step A), a principal no settle could prove, under 10
 * times the loan coin's flat fee (`fee_flat.circom` rate cap; sdk-v3 0.4.21 `PRINCIPAL_BELOW_FLOOR`), a rate or term
 * the interest row refuses, and collateral under the LTV line at this moment's `pDown`.
 */
export async function buildOpen(ctx: MarketContext, at: Moment, p: OpenParams, draw: Draw): Promise<Built> {
  const { H } = await loadKit();
  assertU64(p.collAmt, p.change, p.principal, p.maxRateBps, p.termMs, ...p.notes.map((n) => n.amount));
  assertOpenTerms(p);
  assertFloor(p.principal, ctx.feeL, ctx.l_dec);
  assertOpenLine(p, { ltvBps: ctx.ltvNow, c_dec: ctx.c_dec, l_dec: ctx.l_dec }, at.prices);
  if (p.notes[0].amount + p.notes[1].amount !== p.collAmt + p.change) refuse("SPEND_SUM");
  if (p.authSk <= 0n || p.authSk >= R) refuse("NOT_FIELD");
  const borrowerPk = H([p.authSk]);
  if (p.usedBorrowerPks.has(borrowerPk)) refuse("BORROWER_KEY_REUSED");
  const spend = await spendOf(p.notes);
  const row = interestRow(p.principal, p.maxRateBps, p.termMs);
  const base = await idle(1, ctx, at, draw);
  const input = {
    ...base,
    ...paidTo(base, p.receive, 4),
    loanKey: draw.field(),
    borrowerPk,
    stKey: draw.field(),
    authSk: p.authSk,
    ...spend,
    cAmt: p.change,
    collAmt: p.collAmt,
    collBlind: draw.field(),
    principal: p.principal,
    max_rate_bps: p.maxRateBps,
    term_ms: p.termMs,
    salt_req: draw.field(),
    ...row,
    kWin: p.kWin,
    ...valueAt(p.collAmt, at.prices.pDown, ctx, at.prices.expo),
  };
  return { input, model: await actionModel(input), paidPk: p.receive.pk };
}

/** `circuits/v3/ref/interest.mjs` interestCircuit: whole seconds, then the interest rounded up. */
export function interestRow(principal: bigint, rateBps: bigint, termMs: bigint) {
  const den = 315_360_000_000n;
  const numAdj = principal * rateBps * (termMs / 1000n) + den - 1n;
  return { q_term: termMs / 1000n, r_term: termMs % 1000n, q_intr: numAdj / den, r_intr: numAdj % den };
}

/** The ciphertexts an action carries: four notes per pool and the three blobs, the third its keeper outer layer. */
export type Sealed = { encsL: Uint8Array[]; encsC: Uint8Array[]; blobs: Uint8Array[] };

function bcsBytesVec(vs: Uint8Array[]): number[] {
  const uleb = (n: number) => {
    const out: number[] = [];
    do {
      let b = n & 0x7f;
      n >>>= 7;
      if (n) b |= 0x80;
      out.push(b);
    } while (n);
    return out;
  };
  return [...uleb(vs.length), ...vs.flatMap((v) => [...uleb(v.length), ...v])];
}

/**
 * `digests::ext` (ref.mjs extOf): keccak256("ess4/ext/" ‖ bcs(encsX) ‖ bcs(encsY) ‖ bcs(blobs)) mod R, X and Y the
 * pools of public slots 2 and 3: L then C, except an `act_pair` loan on `Market<A, B>` (`dir` 0), whose A is C.
 */
export function extOf(s: Sealed, dir = 1n): bigint {
  const [x, y] = dir === 0n ? [s.encsC, s.encsL] : [s.encsL, s.encsC];
  const bytes = Uint8Array.from([
    ...new TextEncoder().encode("ess4/ext/"),
    ...bcsBytesVec(x),
    ...bcsBytesVec(y),
    ...bcsBytesVec(s.blobs),
  ]);
  return BigInt(`0x${Buffer.from(keccak_256(bytes)).toString("hex")}`) % R;
}

/** `outer::keeper_key_id` (`outer.move:33`): blake2b256("ess4/kpr" ‖ bcs(stLeaf)), the Seal id of the outer layer. */
export function keeperKeyId(stLeaf: bigint): Uint8Array {
  const le = Buffer.from(stLeaf.toString(16).padStart(64, "0"), "hex").reverse();
  return blake2b(Uint8Array.from([...new TextEncoder().encode("ess4/kpr"), ...le]), { dkLen: 32 });
}

/** The outer layer is keyed by the leaf, which `extHash` does not change, so the ext is bound after sealing. */
export async function bindExt(built: Built, sealed: Sealed): Promise<Built> {
  const shaped =
    sealed.encsL.length === 4 &&
    sealed.encsC.length === 4 &&
    [...sealed.encsL, ...sealed.encsC].every((e) => e.length === ENC_BYTES) &&
    blobsShaped(sealed.blobs);
  if (!shaped) refuse("BODY_SHAPE");
  const input = { ...built.input, extHash: extOf(sealed, built.input.dir) };
  const model = await actionModel(input);
  if (model.publics.stLeaf !== built.model.publics.stLeaf) refuse("BODY_SHAPE");
  return { input, model };
}

const hex = (b: Uint8Array) => `0x${Buffer.from(b).toString("hex")}`;
const dec = (vs: bigint[]) => vs.map(String);

/** The rows of `action.move` `act`, the relayer's ROWS (`payload.ts:39-74` at fb3b3e7a6). */
function rowsOf(built: Built, sealed: Sealed) {
  const { input: x, model: m } = built;
  return {
    stRoot: String(m.publics.stRoot),
    stNull: String(m.publics.stNull),
    stLeaf: String(m.publics.stLeaf),
    rootL: String(x.rootL),
    nullsL: dec(m.call.nullsL),
    leavesL: dec(m.call.leavesL),
    encsL: sealed.encsL.map(hex),
    rootC: String(x.rootC),
    nullsC: dec(m.call.nullsC),
    leavesC: dec(m.call.leavesC),
    encsC: sealed.encsC.map(hex),
    delivery: dec(m.call.delivery),
    h1: String(m.call.h1),
    pDown: String(x.pDown),
    pUpSpot: String(x.pUpSpot),
    pUpEma: String(x.pUpEma),
    nowS: String(x.now_s),
    blobs: sealed.blobs.map(hex),
  };
}

/** `imtLow`: the `state_book::imt_hint` index the relayer calls before the act, for the `apply` that spends `stNull`. */
const hinted = (imtLow: number | undefined): Record<string, string> =>
  imtLow === undefined ? {} : { imtLow: String(imtLow) };

/** A `v4_act` op: the member pass and the action proof, and the pass tag. */
export const actOp = (
  market: V4Market,
  built: Built,
  sealed: Sealed,
  proofs: { pass: SnarkProof; action: SnarkProof },
  tag: bigint,
  imtLow?: number,
): V4Op => ({
  kind: "v4_act",
  market: market.id,
  proofs,
  args: { tag: String(tag), ...rowsOf(built, sealed), ...hinted(imtLow) },
  gridStartS: String(built.input.gridStart_s),
});

/**
 * A `v4_act` op for `action.move` `act_pair`: pool A's rows, then pool B's, and both markets' prices in that order;
 * `market` is the pair's `Market<A, B>` whichever side the loan is on, so the body names no direction. `paired` set the
 * build's `dir`; `other` are the prices of the market it does not open.
 */
export function pairOp(
  ab: V4Market,
  built: Built,
  sealed: Sealed,
  proofs: { pass: SnarkProof; action: SnarkProof },
  tag: bigint,
  other: Moment["prices"],
  imtLow?: number,
): V4Op {
  const { input: x, model: m } = built;
  const L = [String(x.rootL), dec(m.call.nullsL), dec(m.call.leavesL), sealed.encsL.map(hex)] as const;
  const C = [String(x.rootC), dec(m.call.nullsC), dec(m.call.leavesC), sealed.encsC.map(hex)] as const;
  const onAB = x.dir === 0n;
  const [A, B] = onAB ? [C, L] : [L, C];
  const own = [x.pDown, x.pUpSpot, x.pUpEma].map(String);
  const theirs = [other.pDown, other.pUpSpot, other.pUpEma].map(String);
  return {
    kind: "v4_act",
    market: ab.id,
    proofs,
    args: {
      tag: String(tag),
      stRoot: String(m.publics.stRoot),
      stNull: String(m.publics.stNull),
      stLeaf: String(m.publics.stLeaf),
      rootA: A[0],
      nullsA: A[1],
      leavesA: A[2],
      encsA: A[3],
      rootB: B[0],
      nullsB: B[1],
      leavesB: B[2],
      encsB: B[3],
      delivery: dec(m.call.delivery),
      h1: String(m.call.h1),
      faultRoot: String(x.faultRoot),
      pricesAB: onAB ? own : theirs,
      pricesBA: onAB ? theirs : own,
      nowS: String(x.now_s),
      blobs: sealed.blobs.map(hex),
      ...hinted(imtLow),
    },
    gridStartS: String(x.gridStart_s),
  };
}

/** `outer.move` `responder_keys`: each server answers one 48-byte derived key. */
const G1_BYTES = 48;

/**
 * A `v4_prove_fault` op: the derived keys of the leaf's Seal outer layer, each with its server's slot in `set`, the
 * `SEAL_SETS` entry that layer names (Move holds a v1 leaf to v1's three). It marks the leaf faulted only if the layer
 * does not open to the `c1` its `h1` binds (`outer.move:56-72`).
 */
export function proveFaultOp(
  leaf: bigint,
  keys: { index: number; key: Uint8Array }[],
  set: { servers: readonly string[] },
): V4Op {
  const indices = keys.map((k) => k.index);
  const shaped =
    keys.length >= 1 &&
    new Set(indices).size === keys.length &&
    indices.every((i) => Number.isInteger(i) && i >= 0 && i < set.servers.length) &&
    keys.every((k) => k.key.length === G1_BYTES);
  if (!shaped) refuse("FAULT_KEYS");
  return {
    kind: "v4_prove_fault",
    proofs: {},
    args: { leaf: String(leaf), keyIndices: indices.map(String), derivedKeys: keys.map((k) => hex(k.key)) },
  };
}
