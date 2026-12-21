// node circuits/v4/loan_action/gen-inputs.mjs <out dir>
// One witness input per action of loan_action.circom, each one the Move entry accepts in the world that
// gen-move-kat.mjs writes into move/v4/loan/tests/digest_kat_tests.move. Every scalar is a fixed test constant.

import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { feeCommit } from "../../v3/ref/fee-flat.mjs";
import { interestCircuit } from "../../v3/ref/interest.mjs";
import { lock5, lockField as v3LockField, offerBlind } from "../../v3/ref/lock5.mjs";
import { termsOuter, termsRest } from "../../v3/ref/terms2.mjs";
import { poseidon, tagToField } from "../../v3/ref/z1-domains.mjs";
import { IMT_LEVELS, spentImt } from "./imt.mjs";
import {
  ACTIONS,
  R,
  extOf,
  keeperKeyId,
  keeperOpen,
  loadKit,
  lockV4,
  publicsOf,
  stateTreeRoot,
  stateTreeZeros,
  v4LockField,
  venueOf,
} from "./ref.mjs";

const H = await poseidon();
const { mul, base8: BASE8 } = await loadKit();
const ZEROS = await stateTreeZeros();
const EMPTY_ROOT = await stateTreeRoot([]);

const ST = { bidding: 1n, active: 2n, repaid: 3n, cancelled: 7n, refiBidding: 8n };
const V4 = Object.fromEntries(
  ["st", "stcfg", "stround", "stcover", "req", "kread", "v4dir"].map((t) => [t, tagToField(`ess4/${t}`)]),
);
const DOM_LOCK_COLL = tagToField("ess3/lockcoll");

/** Object ids test_scenario gives the world of digest_kat_tests.move (its `world_ids` test pins them). */
export const WORLD_IDS = {
  market: "0xe43201b3970d05a67cf8d7178f1db0c8d7290de65af4534a6c8e2c9c601df5fd",
  poolL: "0xdba72804cc9504a82bbaa13ed4a83a0e2c6219d7e45125cf57fd10cbab957a97",
  poolC: "0xb6d2ab0253927f724cb33c7641ee60b89ee15056df84f442f1396b40139a44d6",
  /** Market<TLOAN, TCOLL>, the pair's other direction: pool C is the TLOAN pool, pool L the TCOLL pool. */
  marketBA: "0xab6f8a66f157158bda33e248d13a845377b1fb781259ff551a34ea97863018d3",
};

/**
 * `outer::package_id`: under `sui move test` the original-id of move/v4/loan/Published.toml (KAT-DRIFT, BATCH-NOTES
 * 2026-12-13), the id the fixture's outer layer must name.
 */
export const LOAN_ORIGINAL_ID = (() => {
  const toml = readFileSync(
    join(dirname(fileURLToPath(import.meta.url)), "../../../move/v4/loan/Published.toml"),
    "utf8",
  );
  const id = toml.match(/^original-id = "0x([0-9a-f]{64})"$/m);
  if (!id) throw new Error("Published.toml has no original-id");
  return id[1];
})();
export const KEEPER_TEST_SK = 4_040_404n;
export const [KEEPER_X, KEEPER_Y] = mul(KEEPER_TEST_SK, BASE8);
export const NOW = 1_796_860_815n;
export const CLOCK_S = NOW + 5n;
export const GRID_START = ((CLOCK_S + 299n) / 300n) * 300n;
export const MARKET = {
  ltv_bps: 5000n,
  liq_bps: 8000n,
  bonus_bps: 500n,
  keeper_liq_bps: 100n,
  keeper_default_bps: 100n,
};
export const DECIMALS = { c_dec: 9n, l_dec: 6n };
export const EXPO = 8n;
export const READINGS = {
  normal: { spot: 200_000_000n, ema: 200_000_000n },
  crash: { spot: 60_000_000n, ema: 61_000_000n },
};
export const ENC_FILL = {
  l: [0x11, 0x12, 0x13, 0x14],
  c: [0x21, 0x22, 0x23, 0x24],
  blobs: [0x31, 0x32],
};
export const BLOB_LENS = [1024, 384, 1550];

/** move/v3/config/sources/seal_servers.move, slot order. */
const SEAL_SERVERS = [
  "b012378c9f3799fb5b1a7083da74a4069e3c3f1c93de0b27212a5799ce1e1e98",
  "5466b7df5c15b508678d51496ada8afab0d6f70a01c10613123382b1b8131007",
  "6068c0acb197dddbacd4746a9de7f025b2ed5a5b6c1b1ab44dade4426d141da2",
];
const G2_GENERATOR =
  "93e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8";

/** move/v4/loan/sources/outer.move `fixture_for_testing`: the outer layer's shape, filler where Seal's bytes go. */
export function outerFixture(stLeaf) {
  const id = [...keeperKeyId(stLeaf)];
  const hex = (h) => [...Buffer.from(h, "hex")];
  const bytes = (n, b) => new Array(n).fill(b);
  return Uint8Array.from([
    0,
    ...hex(LOAN_ORIGINAL_ID),
    32,
    ...id,
    3,
    ...SEAL_SERVERS.flatMap((s, i) => [...hex(s), i + 1]),
    2,
    0,
    ...hex(G2_GENERATOR),
    3,
    ...[0, 1, 2].flatMap((i) => bytes(32, 0x61 + i)),
    ...bytes(32, 0x64),
    1,
    0xc0,
    0x08,
    ...bytes(1088, 0x65),
    1,
    32,
    ...id,
    ...bytes(32, 0x66),
  ]);
}

const blobsFor = (stLeaf) => [...ENC_FILL.blobs.map((b, i) => fill(BLOB_LENS[i])(b)), outerFixture(stLeaf)];

/** The ext hash over this action's ciphertexts: its outer layer is keyed by the leaf it writes. */
async function bindExt(made, { pair = false } = {}) {
  const { publics } = await publicsOf(made.input);
  const [l, c] = [ENC_FILL.l.map(fill(128)), ENC_FILL.c.map(fill(128))];
  const extHash = pair ? extOf(c, l, blobsFor(publics.stLeaf)) : extOf(l, c, blobsFor(publics.stLeaf));
  return { ...made, input: { ...made.input, extHash } };
}

const FLOOR_RUNGS = [
  100, 106, 112, 118, 125, 132, 140, 150, 160, 170, 180, 190, 200, 212, 224, 236, 250, 265, 280, 300, 315,
  335, 355, 375, 400, 425, 450, 475, 500, 530, 560, 600, 630, 670, 710, 750, 800, 850, 900, 950,
].map(BigInt);

/** move/v4/loan/sources/floor.move `heartbeat_floor`. */
function heartbeatFloor(low, k) {
  let scale = 1n;
  while (low / scale >= 1000n) scale *= 10n;
  const digits = low / scale;
  let i = FLOOR_RUNGS.length;
  while (i > 0 && FLOOR_RUNGS[i - 1] > digits) i -= 1;
  const rung = i === 0 ? digits : FLOOR_RUNGS[i - 1];
  return (rung * scale * (10_000n - k * 500n)) / 10_000n;
}
const floorsOf = ({ spot, ema }) => [1n, 4n, 8n].map((k) => heartbeatFloor(spot < ema ? spot : ema, k));

const fill = (len) => (b) => new Uint8Array(len).fill(b);

const feeParams = {
  fee_bps: 1n,
  fee_min: 1_000_000n,
  fee_max: 1_000_000n,
  fee_pk: H([777n]),
  tX: BASE8[0],
  tY: BASE8[1],
};
const FEE_SALT = { l: 11n, c: 12n };
const commitOf = (salt, over = {}) =>
  feeCommit({
    feeBps: over.fee_bps ?? feeParams.fee_bps,
    feeMin: over.fee_min ?? feeParams.fee_min,
    feeMax: over.fee_max ?? feeParams.fee_max,
    feePk: feeParams.fee_pk,
    tX: feeParams.tX,
    tY: feeParams.tY,
    feeSalt: salt,
    cfgVersion: 1n,
  });
export const FEE_COMMITS = { l: await commitOf(FEE_SALT.l), c: await commitOf(FEE_SALT.c) };
const cfg = {
  feeCommitL: FEE_COMMITS.l,
  cfgVerL: 1n,
  feeCommitC: FEE_COMMITS.c,
  cfgVerC: 1n,
  liq_bps: MARKET.liq_bps,
  bonus_bps: MARKET.bonus_bps,
  keeper_liq_bps: MARKET.keeper_liq_bps,
  keeper_default_bps: MARKET.keeper_default_bps,
  ...DECIMALS,
  hb_gap_s: 3000n,
};
const hCfg = cfgHash(cfg);
const venue = await venueOf(WORLD_IDS.market, WORLD_IDS.poolL, WORLD_IDS.poolC);

/** OPEN's price at min(spot, ema) and both liquidation prices at the live values: inside every Move window. */
const pricesAt = (reading) => ({
  pDown: reading.spot < reading.ema ? reading.spot : reading.ema,
  pUpSpot: reading.spot,
  pUpEma: reading.ema,
  floorPub: floorsOf(reading),
});
// 0.5% and 0.25% above the live price: the top of the up window and a point inside it (market.move:273-277).
const PRICES = { ...pricesAt(READINGS.normal), pUpSpot: 201_000_000n, pUpEma: 200_500_000n };
const CRASH = pricesAt(READINGS.crash);

const authSk = 5555n;
const borrowerPk = H([authSk]);
const loanKey = 987_654_321n;
const collAmt = 2_000_000_000_000n;
const collBlind = 808_080n;
const collNote = H([collAmt, H([DOM_LOCK_COLL, loanKey, borrowerPk, 0n]), collBlind]);
const request = { principal: 1_000_000_000n, max_rate_bps: 500n, term_ms: 2_592_000_000n, salt_req: 31_337n };
const refi = { principal: 1_100_000_000n, max_rate_bps: 400n, term_ms: 2_592_000_000n, salt_req: 42_424n };
const reqCommit = (round, r) =>
  H([V4.req, round, r.principal, r.max_rate_bps, r.term_ms, borrowerPk, collNote, r.salt_req]);

function withRequest(r) {
  const row = interestCircuit(r.principal, r.max_rate_bps, r.term_ms);
  return { ...r, q_term: row.q_term, r_term: row.r_term, q_intr: row.q_intr, r_intr: row.r_intr };
}
const owedOf = (r) => interestCircuit(r.principal, r.max_rate_bps, r.term_ms).owed;

export const LENDER_ENC_SK = 1n;
const lender = { pk: H([6666n]), ns: 4242n, encX: BASE8[0], encY: BASE8[1] };
const rest = {
  principalOld: request.principal,
  rateOld: request.max_rate_bps,
  encXOld: lender.encX,
  encYOld: lender.encY,
  saltOld: 919n,
};
const hRest = await termsRest({
  principal: rest.principalOld,
  rateBps: rest.rateOld,
  encX: rest.encXOld,
  encY: rest.encYOld,
  saltT: rest.saltOld,
});
const owed = owedOf(request);
const MATURITY = NOW + 2_000_000n;
const termsAt = (maturityS) => termsOuter({ owed, maturityS, borrowerPk, lenderPk: lender.pk, hRest });
const outerTerms = {
  owed,
  maturity_s: MATURITY,
  lenderPk: lender.pk,
  hRest,
  principalOld: 0n,
  rateOld: 0n,
  encXOld: 0n,
  encYOld: 0n,
  saltOld: 0n,
};
const fullTerms = { ...outerTerms, ...rest };
const noTerms = { ...outerTerms, owed: 0n, maturity_s: 0n, lenderPk: 0n, hRest: 0n };

function valueAt(price) {
  const n = collAmt * price * 10n ** cfg.l_dec;
  const den = 10n ** (cfg.c_dec + EXPO);
  return { q: n / den, r: n % den };
}
const spotAt = (price) => ({ q_spot: valueAt(price).q, r_spot: valueAt(price).r });
const overLine = (price, debt, bps) => debt * 10_000n > valueAt(price).q * bps;

/** `value.circom:135-219` CollFor: the scale sits on the numerator when `l_dec <= c_dec + expo`, else on the denominator. */
export function seizureOf({ c_dec, l_dec, bonus_bps, expo, owed, collAmt, price, keeperBps }) {
  const prodT = owed * (10_000n + bonus_bps);
  const q_target = prodT / 10_000n;
  const shift = c_dec + expo - l_dec;
  const num = shift >= 0n ? q_target * 10n ** shift : q_target;
  const den = shift >= 0n ? price : price * 10n ** -shift;
  const seize = num / den > collAmt ? collAmt : num / den;
  return {
    seize,
    witness: {
      q_target,
      r_target: prodT % 10_000n,
      q_seize: num / den,
      r_seize: num % den,
      q_kf: (seize * keeperBps) / 10_000n,
      r_kf: (seize * keeperBps) % 10_000n,
    },
  };
}
const seizure = (price, keeperBps, bonusBps = cfg.bonus_bps, debt = owed) =>
  seizureOf({ ...cfg, bonus_bps: bonusBps, expo: EXPO, owed: debt, collAmt, price, keeperBps });

const zeroPath = () => ZEROS.slice();
const pairPath = (sibling) => [sibling, ...ZEROS.slice(1)];

/** Two notes at indices 0 and 1 of an otherwise empty pool tree. */
async function spendNotes(amounts, salt) {
  const sks = [BigInt(salt * 10 + 1), BigInt(salt * 10 + 2)];
  const blinds = [BigInt(salt * 10 + 3), BigInt(salt * 10 + 4)];
  const commits = amounts.map((a, i) => H([a, H([sks[i]]), blinds[i]]));
  const idx = [0n, 1n];
  return {
    pair: commits,
    root: await stateTreeRoot(commits),
    spend: {
      inAmount: amounts,
      inPrivateKey: sks,
      inBlinding: blinds,
      inPathIndices: idx,
      inPathElements: [pairPath(commits[1]), pairPath(commits[0])],
      jsNull: commits.map((c, i) => H([c, idx[i], H([sks[i], c, idx[i]])])),
    },
  };
}

function cfgHash(c) {
  return H([V4.stcfg, ...Object.values(c)]);
}

async function state(over = {}, cfgOf = cfg) {
  const s = {
    venue,
    loanKey,
    borrowerPk,
    stKey: 424_242_424_242n,
    st: ST.active,
    round: 0n,
    nonce: 3n,
    ltv_bps: 5000n,
    termsCommit: await termsAt(MATURITY),
    collNote,
    reqCommit: reqCommit(0n, request),
    close_s: 0n,
    settle_by_s: 0n,
    floor_price: 0n,
    floor_expo: 0n,
    hb_expiry_s: NOW - 6_000n,
    hb_at_s: 0n,
    locked: 1n,
    ...over,
  };
  const hRound = H([V4.stround, s.reqCommit, s.close_s, s.settle_by_s]);
  const hCover = H([V4.stcover, s.floor_price, s.floor_expo, s.hb_expiry_s, s.hb_at_s, s.locked]);
  const leaf = H([
    V4.st,
    s.venue,
    s.loanKey,
    s.borrowerPk,
    s.stKey,
    s.st,
    s.round,
    s.nonce,
    s.ltv_bps,
    s.termsCommit,
    s.collNote,
    hRound,
    hCover,
    cfgHash(cfgOf),
  ]);
  return { opening: { ...s, stIndex: 0n, stPath: zeroPath(), stRoot: await stateTreeRoot([leaf]) }, leaf };
}

const idle = (await spendNotes([0n, 0n], 10)).spend;
const zeros = (n) => Array.from({ length: n }, () => 0n);
/** `action::act` and the unpriced lane fold 0 as hDirAB, so a one-market proof takes dir = 1, pool L in slot 2. */
const ONE_MARKET = { dir: 1n, hDirOther: 0n };
const laneIsL = (act) => ["settle", "refi_settle", "reclaim", "repay"].includes(act);

/** The circuit input, plus what the Move test needs to stand up the same world: reading, pool pairs, old leaf. */
function base(act, st, over = {}, scene = {}) {
  const input = {
    act: BigInt(ACTIONS.indexOf(act)),
    ...st.opening,
    ...cfg,
    dummySeedSt: 9001n,
    stKeyNew: 515_151n,
    now_s: NOW,
    gridStart_s: GRID_START,
    ...PRICES,
    expo: EXPO,
    hMarket: hCfg,
    ltvNow: MARKET.ltv_bps,
    extHash: 0n,
    relayerField: 0n,
    ...ONE_MARKET,
    faultRoot: EMPTY_ROOT,
    faultIndex: 0n,
    faultPath: zeros(20),
    rootL: EMPTY_ROOT,
    rootC: EMPTY_ROOT,
    dummySeed: [9002n, 9003n, 9004n, 9005n],
    outPk: Array.from({ length: 8 }, (_, i) => H([BigInt(7000 + i)])),
    outBlind: Array.from({ length: 8 }, (_, i) => BigInt(7100 + i)),
    ...idle,
    inPathElements: [zeros(20), zeros(20)],
    cAmt: 0n,
    reclaimKey: 0n,
    reclaimRound: 0n,
    lockAmt: 0n,
    ns: lender.ns,
    lockB: 0n,
    unlock_s: 0n,
    lockIndex: 0n,
    lockPath: zeros(20),
    lenderPkNew: 0n,
    encX: lender.encX,
    encY: lender.encY,
    authSk: 1n,
    ...withRequest({ principal: 0n, max_rate_bps: 0n, term_ms: 0n, salt_req: 0n }),
    reqNew: 0n,
    kWin: 0n,
    collAmt: 0n,
    collBlind: 0n,
    ...noTerms,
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
    ...feeParams,
    fee_salt: laneIsL(act) ? FEE_SALT.l : FEE_SALT.c,
    eph: 2468n,
    e1: 1_234_567n,
    e2: 7_654_321n,
    fill: Array.from({ length: 8 }, (_, i) => BigInt(3001 + i)),
    kX: KEEPER_X,
    kY: KEEPER_Y,
    e3: 3_141_592n,
    imtRoot: 0n,
    imtLowValue: 0n,
    imtLowNextIndex: 0n,
    imtLowNextValue: 0n,
    imtLowIndex: 0n,
    imtPath: zeros(IMT_LEVELS),
    ...over,
  };
  return { input, scene: { reading: READINGS.normal, pairL: [], pairC: [], oldLeaf: st.leaf, ...scene } };
}

const coll = { collAmt, collBlind };
const LOCK_FILLER = H([5n, 5n]);

async function offerLock(round, principal, { fieldOf = v4LockField, make = lockV4 } = {}) {
  const lockB = await offerBlind(lender.ns, lender.encX, lender.encY);
  const unlock_s = NOW + 3600n;
  const leaf = await make({
    field: await fieldOf(loanKey, round),
    ownerPk: lender.pk,
    ns: lender.ns,
    amount: principal,
    b: lockB,
    unlockS: unlock_s,
  });
  const pair = [leaf.lock, LOCK_FILLER];
  return {
    over: {
      rootL: await stateTreeRoot(pair),
      lockAmt: principal,
      lockB,
      unlock_s,
      lockIndex: 0n,
      lockPath: pairPath(LOCK_FILLER),
      lenderPkNew: lender.pk,
    },
    pair,
  };
}

const [RECLAIM_KEY, RECLAIM_ROUND] = [77_777n, 3n];

async function reclaimLock(make = lockV4) {
  const own = {
    field: await v4LockField(RECLAIM_KEY, RECLAIM_ROUND),
    ownerPk: borrowerPk,
    ns: 8181n,
    amount: 1_000_000_000n,
    b: 9191n,
    unlockS: NOW + 3600n,
  };
  return { own, pair: [(await make(own)).lock, LOCK_FILLER] };
}

function must(ok, what) {
  if (!ok) throw new Error(`scenario broken: ${what}`);
}

async function liquidateAt(pUpSpot) {
  const { seize, witness } = seizure(pUpSpot, cfg.keeper_liq_bps);
  must(seize < collAmt, "liquidation leaves a surplus");
  const ema = valueAt(CRASH.pUpEma);
  return base(
    "liquidate",
    await state(),
    { ...CRASH, pUpSpot, ...coll, ...outerTerms, ...spotAt(pUpSpot), q_ema: ema.q, r_ema: ema.r, ...witness },
    { reading: READINGS.crash },
  );
}

async function defaultAt(maturity_s) {
  const st = await state({ termsCommit: await termsAt(maturity_s) });
  return base("default", st, {
    ...coll,
    ...outerTerms,
    maturity_s,
    ...spotAt(PRICES.pUpSpot),
    ...seizure(PRICES.pUpSpot, cfg.keeper_default_bps).witness,
  });
}

const cases = {
  noop: async () => base("noop", await state()),

  open: async () => {
    const notes = await spendNotes([1_500_000_000_000n, 600_000_000_000n], 20);
    must(!overLine(PRICES.pDown, request.principal, MARKET.ltv_bps), "open under the LTV line");
    return base(
      "open",
      await state(),
      {
        ...notes.spend,
        rootC: notes.root,
        cAmt: 100_000_000_000n,
        ...coll,
        ...withRequest(request),
        kWin: 6n,
        ...spotAt(PRICES.pDown),
      },
      { pairC: notes.pair },
    );
  },

  settle: async () => {
    const st = await state({
      st: ST.bidding,
      nonce: 0n,
      termsCommit: 0n,
      close_s: NOW - 300n,
      settle_by_s: NOW + 86_100n,
      hb_expiry_s: 0n,
    });
    must(!overLine(PRICES.pDown, owed, MARKET.ltv_bps), "settle under the LTV line");
    const lock = await offerLock(0n, request.principal);
    return base(
      "settle",
      st,
      { ...lock.over, authSk, ...withRequest(request), ...coll, ...spotAt(PRICES.pDown) },
      { pairL: lock.pair },
    );
  },

  repay: async () => {
    const change = 7_000_000n;
    const notes = await spendNotes([owed, feeParams.fee_min + change], 30);
    return base(
      "repay",
      await state(),
      { ...notes.spend, rootL: notes.root, cAmt: change, ...fullTerms },
      { pairL: notes.pair },
    );
  },

  release: async () => base("release", await state({ st: ST.repaid }), coll),

  heartbeat: async () => {
    const floor = PRICES.floorPub[1];
    must(!overLine(floor, owed, cfg.liq_bps), "heartbeat floor covers the debt");
    return base("heartbeat", await state(), {
      authSk,
      ...coll,
      ...outerTerms,
      hbK: 4n,
      expQ: (NOW + 3600n) / 300n,
      ...spotAt(floor),
    });
  },

  topup: async () => {
    const notes = await spendNotes([150_000_000_000n, 0n], 40);
    return base(
      "topup",
      await state(),
      {
        ...notes.spend,
        rootC: notes.root,
        authSk,
        cAmt: 50_000_000_000n,
        addAmt: 100_000_000_000n,
        ...coll,
        ...fullTerms,
      },
      { pairC: notes.pair },
    );
  },

  liquidate: async () => {
    must(
      overLine(CRASH.pUpSpot, owed, cfg.liq_bps) && overLine(CRASH.pUpEma, owed, cfg.liq_bps),
      "liquidate over both lines",
    );
    return liquidateAt(CRASH.pUpSpot);
  },

  default: async () => defaultAt(NOW - 300n),

  refi_open: async () =>
    base("refi_open", await state(), {
      authSk,
      ...coll,
      ...fullTerms,
      kWin: 24n,
      reqNew: reqCommit(1n, refi),
    }),

  refi_settle: async () => {
    const st = await state({
      st: ST.refiBidding,
      round: 1n,
      reqCommit: reqCommit(1n, refi),
      close_s: NOW - 600n,
      settle_by_s: NOW + 85_800n,
    });
    must(!overLine(PRICES.pDown, owedOf(refi), MARKET.ltv_bps), "refi under the LTV line");
    must(refi.principal >= owed + feeParams.fee_min, "refi pays the stored lender and the fee");
    const lock = await offerLock(1n, refi.principal);
    return base(
      "refi_settle",
      st,
      { ...lock.over, authSk, ...withRequest(refi), ...coll, ...fullTerms, ...spotAt(PRICES.pDown) },
      { pairL: lock.pair },
    );
  },

  refi_cancel: async () =>
    base(
      "refi_cancel",
      await state({ st: ST.refiBidding, round: 1n, close_s: NOW + 300n, settle_by_s: NOW + 86_700n }),
      { authSk, ...coll, ...outerTerms },
    ),

  cancel: async () => {
    const st = await state({
      st: ST.bidding,
      nonce: 0n,
      termsCommit: 0n,
      close_s: NOW + 300n,
      settle_by_s: NOW + 86_700n,
      hb_expiry_s: 0n,
    });
    return base("cancel", st, { authSk });
  },

  reclaim_coll: async () =>
    base("reclaim_coll", await state({ st: ST.cancelled, termsCommit: 0n, hb_expiry_s: 0n }), coll),

  reclaim: async () => {
    const { own, pair } = await reclaimLock();
    return base(
      "reclaim",
      await state(),
      {
        authSk,
        rootL: await stateTreeRoot(pair),
        reclaimKey: RECLAIM_KEY,
        reclaimRound: RECLAIM_ROUND,
        lockAmt: own.amount,
        ns: own.ns,
        lockB: own.b,
        unlock_s: own.unlockS,
        lockIndex: 0n,
        lockPath: pairPath(LOCK_FILLER),
      },
      { pairL: pair },
    );
  },

  keeper_read: async () => keeperRead(false),

  fault: async () => settledFault(),
};

/** Nullifiers other actions spent before the read: the spent IMT the keeper proves its leaf's gap in. */
export const OTHER_SPENT = [11n, 2n ** 200n, R - 5n, 7_777_777n];

/**
 * KEEPER_READ of the state leaf. `superseded` puts that leaf's own spend nullifier in the IMT; `gap` opens another
 * leaf (`at`) or widens the opened one to the open top gap (`widened`).
 */
async function keeperRead(superseded, gap = {}) {
  const st = await state();
  const spend = H([tagToField("ess4/stnull"), st.opening.stKey, st.leaf]);
  const imt = await spentImt(superseded ? [...OTHER_SPENT, spend] : OTHER_SPENT);
  const opened = imt.opening(spend, gap.at);
  if (gap.widened) opened.imtLowNextValue = 0n;
  return base("keeper_read", st, { relayerField: V4.kread, ...opened });
}

/**
 * FAULT on the leaf the settle case writes, in the world after that settle (old leaf at 0, settled leaf at 1) and
 * after `outer::prove_fault` marked it (fault tree: that leaf alone). The opening is the settled leaf's;
 * circuits/v4/test/loan-action-ref.test.mjs shows the lender rebuilds it.
 */
async function settledFault() {
  const settle = await bindExt(await cases.settle());
  const { publics, call } = await publicsOf(settle.input);
  const open = await keeperOpen(call.c1, KEEPER_TEST_SK);
  const [loanKeyF, borrowerPkF, stKey, st, round, nonce, ltv_bps, reqC, close_s, settle_by_s] = open;
  const [floor_price, floor_expo, hb_expiry_s, hb_at_s, locked] = open.slice(10, 15);
  const [collAmtF, collBlindF, owedF, maturity_s, lenderPk, hRestF] = open.slice(26);
  const prior = settle.scene.oldLeaf;
  const terms = { owed: owedF, maturityS: maturity_s, borrowerPk: borrowerPkF, lenderPk, hRest: hRestF };
  const opening = {
    venue,
    loanKey: loanKeyF,
    borrowerPk: borrowerPkF,
    stKey,
    st,
    round,
    nonce,
    ltv_bps,
    termsCommit: await termsOuter(terms),
    collNote: H([collAmtF, H([DOM_LOCK_COLL, loanKeyF, borrowerPkF, 0n]), collBlindF]),
    reqCommit: reqC,
    close_s,
    settle_by_s,
    floor_price,
    floor_expo,
    hb_expiry_s,
    hb_at_s,
    locked,
    stIndex: 1n,
    stPath: pairPath(prior),
    stRoot: await stateTreeRoot([prior, publics.stLeaf]),
  };
  const kf = collAmtF * cfg.keeper_liq_bps;
  return base(
    "fault",
    { opening, leaf: publics.stLeaf },
    {
      faultRoot: await stateTreeRoot([publics.stLeaf]),
      faultPath: zeroPath(),
      rootL: settle.input.rootL,
      rootC: settle.input.rootC,
      dummySeed: [9102n, 9103n, 9104n, 9105n],
      outBlind: Array.from({ length: 8 }, (_, i) => BigInt(7200 + i)),
      collAmt: collAmtF,
      collBlind: collBlindF,
      owed: owedF,
      maturity_s,
      lenderPk,
      hRest: hRestF,
      q_kf: kf / 10_000n,
      r_kf: kf % 10_000n,
    },
    { pairL: settle.scene.pairL },
  );
}

// Negatives whose old leaf is honestly in the state tree, so the refusal is the named rule and not the root check.
const negatives = {
  N11: async () => base("release", await state(), coll),
  N13: async () => {
    must(
      !overLine(PRICES.pUpSpot, owed, cfg.liq_bps) && overLine(CRASH.pUpEma, owed, cfg.liq_bps),
      "spot under the line, ema over it",
    );
    return liquidateAt(PRICES.pUpSpot);
  },
  N14: async () => defaultAt(NOW - 299n),
  N25: async () =>
    base(
      "refi_cancel",
      await state({ st: ST.refiBidding, round: 1n, close_s: NOW - 87_000n, settle_by_s: NOW - 300n }),
      { authSk, ...coll, ...outerTerms },
    ),
  N37: async () => cases.settle(),
  N38: async () => cases.settle(),
  N39: async () => cases.refi_settle(),
  N40: async () => cases.reclaim(),
  N41: async () => keeperRead(true),
  N42: async () => base("noop", await state(), { imtRoot: (await spentImt()).root() }),
  N43: async () => keeperRead(false, { at: 0 }),
  N44: async () => keeperRead(false, { widened: true }),
};
// Bound under the borrower's key, which the model requires, then signed by another key.
const STRANGER_SIGNS = ["N25"];
// Bound with the V4 lock, which the model requires, then shown a pool L holding the same opening as a V3 Lock5 leaf:
// under V3's `lock_field` (N37, HIGH-1) or under the V4 field (N38-N40). No V4 action may open either.
const V3_FORMAT_ROOT_L = {
  N37: async () => (await offerLock(0n, request.principal, { fieldOf: v3LockField, make: lock5 })).over.rootL,
  N38: async () => (await offerLock(0n, request.principal, { make: lock5 })).over.rootL,
  N39: async () => (await offerLock(1n, refi.principal, { make: lock5 })).over.rootL,
  N40: async () => stateTreeRoot((await reclaimLock(lock5)).pair),
};

/** `made`'s input over the same old leaf with `over` and the config `cfgOver` in it, alone in the state tree. */
async function restated(made, over, cfgOver = {}) {
  const { input } = await made;
  const old = Object.fromEntries(Object.keys((await state()).opening).map((k) => [k, input[k]]));
  const st = await state({ ...old, ...over }, { ...cfg, ...cfgOver });
  return { ...input, ...st.opening, ...cfgOver };
}

/**
 * Inputs LoanAction refuses at the line in the key and nowhere else, for the R3 deletions that need their own leaf,
 * lock or config (formal/circuits/R3-DELETIONS.md; checks.mjs `r3Gaps` holds the rest).
 */
export async function r3Refused() {
  const { input: settle } = await cases.settle();
  const [encX, encY] = mul(2n, BASE8);
  const ema = valueAt(PRICES.pUpEma);
  const unpaid = { ...request, principal: 0n };
  const leanBonus = { bonus_bps: cfg.keeper_default_bps };
  return {
    L418: await restated(cases.cancel(), { st: ST.active }),
    L419: await restated(cases.refi_open(), { st: ST.refiBidding }),
    L420: await restated(cases.repay(), { st: ST.repaid }),
    L421: await restated(cases.refi_cancel(), { st: ST.active }),
    L423: await restated(cases.reclaim_coll(), { st: ST.active }),
    L451: await restated(cases.reclaim_coll(), { locked: 0n }),
    L535: { ...settle, ...(await offerLock(0n, request.principal / 2n)).over },
    L546: { ...settle, encX, encY },
    L677: {
      ...(await liquidateAt(CRASH.pUpSpot)).input,
      pUpEma: PRICES.pUpEma,
      q_ema: ema.q,
      r_ema: ema.r,
    },
    // A zero principal under a zero fee is the one settle whose owed is not over a zero LTV line.
    L681: {
      ...(await restated(
        cases.settle(),
        { reqCommit: reqCommit(0n, unpaid) },
        { feeCommitL: await commitOf(FEE_SALT.l, { fee_bps: 0n }) },
      )),
      ...(await offerLock(0n, 0n)).over,
      ...withRequest(unpaid),
      fee_bps: 0n,
      ltvNow: 0n,
    },
    L690: {
      ...(await restated(cases.heartbeat(), { termsCommit: await termsAt(NOW + 600n) })),
      maturity_s: NOW + 600n,
    },
    L700: {
      ...(await restated(cases.default(), {}, leanBonus)),
      ...seizure(PRICES.pUpSpot, cfg.keeper_default_bps, leanBonus.bonus_bps).witness,
    },
  };
}

/** NOOP under the pool C fee config `over`, whose commitment opens, so the refusal is FeeFlat's own check. */
async function noopUnderFee(over) {
  return { ...(await cases.noop()).input, ...over, feeCommitC: await commitOf(FEE_SALT.c, over) };
}

/** RECLAIM before unlock_s, so the fee is live, under the pool L fee config `over` in the live market. */
async function reclaimUnderFee(over) {
  const feeCommitL = await commitOf(FEE_SALT.l, over);
  return { ...(await cases.reclaim()).input, ...over, feeCommitL, hMarket: cfgHash({ ...cfg, feeCommitL }) };
}

/**
 * Inputs LoanAction refuses at the library line in the key and nowhere else, for the R3 deletions in FeeFlat and
 * CollFor that need their own fee config, debt or decimals (checks.mjs `r3LibGaps` holds the field edits).
 */
export async function r3LibRefused() {
  const maxDebt = (1n << 64n) - 1n;
  const termsCommit = await termsOuter({
    owed: maxDebt,
    maturityS: NOW - 300n,
    borrowerPk,
    lenderPk: lender.pk,
    hRest,
  });
  const capped = seizure(PRICES.pUpSpot, cfg.keeper_default_bps, cfg.bonus_bps, maxDebt);
  must(
    capped.witness.q_target > maxDebt && capped.seize === collAmt,
    "the target leaves u64, the seizure caps",
  );
  // 18 loan decimals over a 0-decimal collateral at expo 0: CollFor divides by pUpSpot * 10^18, and the quotient
  // of q_target + R by it stays under 2^184.
  const coarse = { c_dec: 0n, l_dec: 18n };
  const den = PRICES.pUpSpot * 10n ** 18n;
  const { q_target } = seizure(PRICES.pUpSpot, cfg.keeper_default_bps).witness;
  const wrapped = { q_seize: (q_target + R) / den, r_seize: (q_target + R) % den };
  must(
    q_target < den && wrapped.q_seize < 1n << 184n,
    "the honest quotient is 0, the wrapped one fits 184 bits",
  );
  const all = collAmt * cfg.keeper_default_bps;
  return {
    "v3-lib-fee_flat-FeeFlat-L55": await noopUnderFee({ fee_bps: 1001n }),
    "v3-lib-fee_flat-FeeFlat-L60": await reclaimUnderFee({ fee_max: 2n * feeParams.fee_min }),
    "v3-lib-fee_flat-FeeFlat-L72": await reclaimUnderFee({ fee_min: 200_000_000n, fee_max: 200_000_000n }),
    "v3-lib-fee_flat-FeeFlat-L43": await noopUnderFee({ fee_min: 1n << 64n }),
    "v3-lib-fee_flat-FeeFlat-L45": await noopUnderFee({ fee_max: 1n << 64n }),
    "v3-lib-value-CollFor-L195": {
      ...(await restated(cases.default(), { termsCommit })),
      owed: maxDebt,
      ...capped.witness,
    },
    "v3-lib-value-CollFor-L203": {
      ...(await restated(cases.default(), {}, coarse)),
      expo: 0n,
      q_spot: collAmt * PRICES.pUpSpot * 10n ** 18n,
      r_spot: 0n,
      ...wrapped,
      q_kf: all / 10_000n,
      r_kf: all % 10_000n,
    },
  };
}

/** The unpriced lane's zero price (move/v4/loan/sources/action.move `act_unpriced`). */
export const ZERO_PRICES = { pDown: 0n, pUpSpot: 0n, pUpEma: 0n, floorPub: [0n, 0n, 0n], expo: 0n };
/** The actions the unpriced lane carries (2026-12-06 §2), each its own case at the zero price. */
export const ZP_ACTIONS = ["noop", "repay", "release", "topup", "cancel", "reclaim_coll", "reclaim"];

/** The pair's other market, Market<TLOAN, TCOLL>: its snapshot swaps the two pools' fee lanes and decimals. */
const hMarketBA = H([
  V4.stcfg,
  FEE_COMMITS.c,
  1n,
  FEE_COMMITS.l,
  1n,
  MARKET.liq_bps,
  MARKET.bonus_bps,
  MARKET.keeper_liq_bps,
  MARKET.keeper_default_bps,
  DECIMALS.l_dec,
  DECIMALS.c_dec,
  cfg.hb_gap_s,
]);
const venueBA = await venueOf(WORLD_IDS.marketBA, WORLD_IDS.poolC, WORLD_IDS.poolL);

/** The world's market is Market<TCOLL, TLOAN> and TCOLL sorts first, so it is the pair's m_ab: its loans take dir 0. */
export const PAIR_ACTIONS = ["open", "settle", "repay", "fault"];

async function pairOf(made) {
  const x = made.input;
  const hPx = H([tagToField("ess4/v4px"), x.pDown, x.pUpSpot, x.pUpEma, ...x.floorPub, x.expo]);
  const hDirOther = H([V4.v4dir, venueBA, hPx, hMarketBA, MARKET.ltv_bps]);
  return bindExt({ ...made, input: { ...x, dir: 0n, hDirOther } }, { pair: true });
}

/**
 * P2 input mutants (WAVE-P2 §P2.1 E, §P2.2 D): `refused` at the constraint whose source holds that text, or accepted
 * with the named publics `moved` off those of the case `from`, which Move builds (checks.mjs, test/loan-action-ref).
 */
async function p2Mutants(all) {
  const { input: fault } = all.cases.fault;
  const { input: settlePair } = all.pair.settle;
  const garbage = Array.from({ length: 20 }, (_, i) => H([BigInt(90_000 + i)]));
  return {
    F1: { from: "fault", input: { ...fault, faultRoot: EMPTY_ROOT }, want: { refused: "faultRootOk" } },
    F2: { from: "fault", input: { ...fault, faultIndex: 1n }, want: { refused: "faultRootOk" } },
    F3: {
      from: "noop",
      input: { ...all.cases.noop.input, faultIndex: 7n, faultPath: garbage },
      want: { moved: [] },
    },
    F4: { from: "settle", input: { ...all.cases.settle.input, faultPath: garbage }, want: { moved: [] } },
    F5: { from: "keeper_read", input: all.cases.keeper_read.input, want: { moved: [], showsOld: true } },
    D1: { from: "pair/settle", input: { ...settlePair, dir: 1n }, want: { moved: ["hA", "hB", "hCtx"] } },
    D2: { from: "repay", input: { ...all.cases.repay.input, venue: venueBA }, want: { refused: "stRootOk" } },
    D3: {
      from: "open",
      input: { ...all.cases.open.input, venue: venueBA },
      want: { moved: ["stLeaf", "hCtx"] },
    },
    D4: {
      from: "settle",
      input: { ...all.cases.settle.input, dir: 0n },
      want: { moved: ["hA", "hB", "hCtx"] },
    },
    D5: { from: "pair/settle", input: { ...settlePair, dir: 2n }, want: { refused: "dir * (1 - dir)" } },
  };
}

export async function buildAll() {
  const out = { cases: {}, negatives: {}, zp: {}, pair: {} };
  for (const name of ACTIONS) out.cases[name] = await bindExt(await cases[name]());
  for (const name of PAIR_ACTIONS) out.pair[name] = await pairOf(await cases[name]());
  for (const name of ZP_ACTIONS) out.zp[name] = { ...out.cases[name].input, ...ZERO_PRICES };
  out.mutants = await p2Mutants(out);
  for (const [name, make] of Object.entries(negatives)) {
    const { input } = await bindExt(await make());
    out.negatives[name] = STRANGER_SIGNS.includes(name) ? { ...input, authSk: 1n } : input;
    if (name in V3_FORMAT_ROOT_L) out.negatives[name].rootL = await V3_FORMAT_ROOT_L[name]();
  }
  return out;
}

const asText = (v) => (Array.isArray(v) ? v.map(asText) : v.toString());
function write(dir, name, input) {
  const doc = Object.fromEntries(Object.entries(input).map(([k, v]) => [k, asText(v)]));
  writeFileSync(join(dir, `${name}.json`), `${JSON.stringify(doc, null, 2)}\n`);
  console.log(`${name}.json act=${input.act} signals=${Object.keys(input).length}`);
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const outDir = resolve(process.argv[2] ?? "inputs");
  mkdirSync(join(outDir, "neg"), { recursive: true });
  mkdirSync(join(outDir, "zp"), { recursive: true });
  mkdirSync(join(outDir, "pair"), { recursive: true });
  const all = await buildAll();
  for (const name of ACTIONS) write(outDir, name, all.cases[name].input);
  for (const name of PAIR_ACTIONS) write(join(outDir, "pair"), name, all.pair[name].input);
  for (const name of ZP_ACTIONS) write(join(outDir, "zp"), name, all.zp[name]);
  for (const [name, input] of Object.entries(all.negatives)) write(join(outDir, "neg"), name, input);
}
