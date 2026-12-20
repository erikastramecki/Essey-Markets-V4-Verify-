// Writes move/v3/loan/sources/coll_lock_vk.move (the kind 16 key) and
// move/v3/loan/tests/liquidation_fixtures.move: real CollLock proofs and real Health OPEN,
// HEARTBEAT, TOPUP, RELEASE, LIQUIDATE and DEFAULT proofs for the loan `liquidation_tests.move` opens with move/v3/loan/tests/entry_kit.move.
//   COLL_LOCK_KEY_DIR=/srv/essey/keys/coll-lock-testonly HEALTH_KEY_DIR=/srv/essey/keys/health-testonly \
//     node circuits/v3/coll_lock/gen-move-fixtures.mjs
// plus one real ReclaimColl proof that takes the locked collateral back out.
// RECLAIM_COLL_KEY_DIR=/srv/essey/keys/reclaim-coll-testonly is needed as well.
//   ESSEY_V3_MANIFEST_KEY_DIR=<key directory of ceremony-keys.ts> instead: its three keys, never written.
// Every zkey stays in its key directory, outside the repo. The Health and ReclaimColl keys are
// never made here: each must be the one whose hash the Move package already holds.

import { blake2b } from "@noble/hashes/blake2.js";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { createHash, randomBytes } from "node:crypto";
import { chmodSync, existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { R, commitmentOf, loadCrypto, nullifierOf, pkOf } from "../../../scripts/v3/spikes/crypto.mjs";
import { toSuiBytes } from "../../../scripts/v3/spikes/to-sui.mjs";
import { BASE, GRACE_S, MODE, healthCase } from "../health/ref.mjs";
import { rowsOf } from "../health/fixtures/gen-fixtures.mjs";
import { snarkjs } from "../joinsplit/harness.mjs";
import { LEVELS, NO_ADDRESS, ZERO_LEAF, extHash } from "../joinsplit/ref.mjs";
import { manifestKey, manifestKeyDir } from "../manifest-key.mjs";
import { reclaimCollCase } from "../reclaim_coll/ref.mjs";
import { BUILD, CIR, REPO, compile, ensurePtau, ser, verifyProof } from "../test/kit.mjs";
import { PUBLIC_ORDER, collLockCase, collLockCtx, collLockOut, collLockPk } from "./ref.mjs";

const MANIFEST_DIR = manifestKeyDir(["COLL_LOCK_KEY_DIR", "HEALTH_KEY_DIR", "RECLAIM_COLL_KEY_DIR"]);
const LOCK_KEY_DIR = MANIFEST_DIR ?? process.env.COLL_LOCK_KEY_DIR;
const HEALTH_KEY_DIR = MANIFEST_DIR ?? process.env.HEALTH_KEY_DIR;
const EXIT_KEY_DIR = MANIFEST_DIR ?? process.env.RECLAIM_COLL_KEY_DIR;
if (!LOCK_KEY_DIR || !HEALTH_KEY_DIR || !EXIT_KEY_DIR)
  throw new Error("set COLL_LOCK_KEY_DIR, HEALTH_KEY_DIR and RECLAIM_COLL_KEY_DIR");
if ([LOCK_KEY_DIR, HEALTH_KEY_DIR, EXIT_KEY_DIR].some((d) => d.startsWith(REPO)))
  throw new Error("a key directory is inside the repo");

// essey_v3::collateral::keeper_key_id: blake2b256("ess3/kpr" ‖ bcs(u256 loan_key) ‖ bcs(u64 version)).
function keeperKeyId(loanKey, version) {
  const le = (n, len) => Buffer.from(n.toString(16).padStart(len * 2, "0"), "hex").reverse();
  const b = Buffer.concat([Buffer.from("ess3/kpr", "ascii"), le(loanKey, 32), le(version, 8)]);
  return Buffer.from(blake2b(b, { dkLen: 32 })).toString("hex");
}
// The pinned keeper ciphertext at `version`: the v0 bytes with the key id, which is also the AAD, moved.
function keeperCtAt(v0, loanKey, version) {
  const parts = v0.split(keeperKeyId(loanKey, 0n));
  if (parts.length !== 3) throw new Error("the v0 keeper ciphertext does not hold its key id twice");
  return parts.join(keeperKeyId(loanKey, version));
}

const BANNER = "TESTNET-DEV single-party. NOT A CEREMONY. NOT FOR VALUE.";
const KIND = 16;
// The constant `pool::ext_hash(0, @0x0, @0x0, 0, 3)` every lock folded before 0065 §4.
const OLD_LOCK_EXT_KIND = 3n;
const HEXT_TAG = "ess3/hext/";

// What move/v3/loan/tests/z1_proof_tests.move `locked_active` leaves behind. The test
// `the_liquidation_generators_kit_values_are_the_locked_loans` compares each one with the real object or bytes.
const KIT = {
  loanKey: 0x1234n,
  loan: "0x9a0e57f118b817d7f60599157cad12d788a8562ee5dd1b098b7c25b25bd83f56",
  poolC: "0xb6d2ab0253927f724cb33c7641ee60b89ee15056df84f442f1396b40139a44d6",
  market: "0xe43201b3970d05a67cf8d7178f1db0c8d7290de65af4534a6c8e2c9c601df5fd",
  // entry_kit.move RELAYER (@0xE1A7): the sender a relayed lock is paid as (design decision 0094 §3).
  relayer: `0x${"e1a7".padStart(64, "0")}`,
  // The pinned v0 keeper ciphertext move/v3/loan/tests/collateral_tests.move builds for key 0x1234. Its package id
  // is the loan package's original testnet id, which `collateral::package_id` reads from the published address.
  keeperCt:
    "00cbe0314d1d34a5d56b37f4ef8bab9e3ef449aba3cf487df789bfc08854d229a820ac6795a64e9f3e2e763e9999404be7f013880101d1ece6f9998c8b56efec720d03b012378c9f3799fb5b1a7083da74a4069e3c3f1c93de0b27212a5799ce1e1e98015466b7df5c15b508678d51496ada8afab0d6f70a01c10613123382b1b8131007026068c0acb197dddbacd4746a9de7f025b2ed5a5b6c1b1ab44dade4426d141da2030200c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707080808080808080808080808080808080808080808080808080808080808080801a0020505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050505050120ac6795a64e9f3e2e763e9999404be7f013880101d1ece6f9998c8b56efec720d0909090909090909090909090909090909090909090909090909090909090909",
  // The two 128-byte note ciphertexts of move/v3/loan/tests/entry_kit.move: 0x11 and 0x33.
  encChange: "11".repeat(128),
  encFee: "33".repeat(128),
  // The borrower and keeper note ciphertexts `liquidation_tests` hands a seizure: 0x44 and 0x55.
  encBorrower: "44".repeat(128),
  encKeeper: "55".repeat(128),
};
// What a top-up of the walked loan writes: keeper ciphertext v1 of loan key 0x1234.
KIT.keeperCtV1 = keeperCtAt(KIT.keeperCt, KIT.loanKey, 1n);
// The market entry_kit.move creates: 8 and 6 decimals, rates 7_000, 9_000 and 500. OPEN has keeper rate 0.
const MARKET = { c_dec: 8n, l_dec: 6n, ltv_bps: 7_000n, liq_bps: 9_000n, bonus_bps: 500n, keeper_bps: 0n };
// The collateral config the test moves to before the loan opens: version 2 (create is 1, one update).
const FEE = { bps: 37n, feeMin: 0n, feeMax: 50_000n, cfg: 2n };
const OTHER_FEE = { bps: 50n, feeMin: 0n, feeMax: 50_000n, cfg: 2n };
// The keeper rates entry_kit.move's market stores on the loan: 100 for LIQUIDATE and FAULT, 50 for DEFAULT.
const KEEPER = { liq: 100n, dflt: 50n };
// The reading the test hands the entry, and two claims inside its 0.5% window.
const READING = { spot: 6_000_000_000_000n, ema: 6_010_000_000_000n, expo: 8n };
const P_CLAIM = 5_990_000_000_000n;
const P_OTHER = 5_980_000_000_000n;
// liquidation::heartbeat_floor: min(spot, ema) * (10_000 - k * 500) / 10_000.
const floorAt = (k) =>
  ((READING.spot < READING.ema ? READING.spot : READING.ema) * (10_000n - k * 500n)) / 10_000n;
// entry_kit.move NOW plus one hour, in seconds: the expiry `liquidation_tests` passes.
const HB_EXPIRY_S = 1_794_003_600n;
// The latest expiry the entry takes: the kit clock plus H_MAX_MS (one day).
const HB_MAX_EXPIRY_S = 1_794_086_400n;

const BORROWER_SK = 302n;
const COLL = { collAmt: 100_000_000n, collBlind: 301n };
const INS = [
  { amount: 70_000_000n, sk: 8n, blind: 9n },
  { amount: 50_000_000n, sk: 10n, blind: 11n },
];

const bytesOf = (hex) => Uint8Array.from(Buffer.from(hex.replace(/^0x/i, ""), "hex"));
function uleb(n) {
  const out = [];
  for (; n >= 0x80; n >>>= 7) out.push((n & 0x7f) | 0x80);
  out.push(n);
  return out;
}
const bcsBytes = (hex) => [...uleb(hex.length / 2), ...bytesOf(hex)];
// essey_v3::liquidation::health_ext.
function healthExt(mode, k, cts) {
  const bytes = Uint8Array.from([
    ...Buffer.from(HEXT_TAG, "ascii"),
    Number(mode),
    ...bytesOf(k.loan),
    ...bytesOf(k.poolC),
    ...bytesOf(k.market),
    ...cts.flatMap(bcsBytes),
  ]);
  return BigInt(`0x${Buffer.from(keccak_256(bytes)).toString("hex")}`) % R;
}
// OPEN binds `loan::id_of_key(loan_key)`: the loan's object id comes from the digest of the transaction that
// carries the proof (liquidation.move lock_collateral).
const keyed = (k) => ({ ...k, loan: `0x${k.loanKey.toString(16).padStart(64, "0")}` });
// Lane L's `liquidation::open_ext`: the keeper ciphertext, then the four the lock inserts for
// [change, fee_note, pad0, pad1] (0x11, 0x33, 0x44, 0x55).
const openExt = (k) => healthExt(MODE.OPEN, keyed(k), [k.keeperCt, ...seizeCts(k)]);
// Lane L: a release and a heartbeat insert four notes, so their ext hashes the four ciphertexts in insert order.
const releaseExt = (k) => healthExt(MODE.RELEASE, k, seizeCts(k));
const heartbeatExt = (k) => healthExt(MODE.HEARTBEAT, k, seizeCts(k));
// A seizure inserts [out0, fee_note, out1, out2] (liquidation::seize), ciphertexts in that order.
const seizeCts = (k) => [k.encChange, k.encFee, k.encBorrower, k.encKeeper];
const seizeExt = (mode, k, cts = seizeCts(k)) => healthExt(mode, k, cts);
// liquidation::topup_ext: the new keeper ciphertext, then the spend's [change, fee_note] and the
// re-locked pair [out0, fee_note], in insert order. The test hands the pair 0x44 and 0x55.
const topupCts = (k) => [k.keeperCtV1, k.encChange, k.encFee, k.encBorrower, k.encKeeper];
const topupExt = (k, cts = topupCts(k)) => healthExt(MODE.TOPUP, k, cts);
// liquidation::topup_by_borrower_ext: the same ciphertexts under mode byte 0x83 (design decision 0235).
const HEXT_TOPUP_BY_BORROWER = 0x83;
const topupByBorrowerExt = (k) => healthExt(HEXT_TOPUP_BY_BORROWER, k, topupCts(k));
const oldLockExt = extHash({
  relayerFee: 0n,
  recipient: NO_ADDRESS,
  relayer: NO_ADDRESS,
  nonceOrRound: 0n,
  kind: OLD_LOCK_EXT_KIND,
});
// essey_v3::liquidation::open_lock_ext (over the relayer's 32 bytes) and topup_lock_ext (over none).
const lockExt = (mode, k, relayer) =>
  mode === MODE.OPEN ? healthExt(mode, keyed(k), [relayer.replace(/^0x/, "")]) : healthExt(mode, k, []);
const OTHER_LOAN = { ...KIT, loan: `0x${"5a".repeat(32)}`, loanKey: 0x5a5an };

function keyFor(name, dir, built, pinned, make) {
  const zkey = join(dir, `${name}_final.zkey`);
  const vkeyPath = join(dir, "verification_key.json");
  const pinPath = join(dir, `${name}.r1cs.sha256`);
  const r1csHash = createHash("sha256").update(readFileSync(built.r1cs)).digest("hex");
  if (pinned && r1csHash !== pinned) throw new Error(`${name}: r1cs ${r1csHash} is not the pinned ${pinned}`);
  if (MANIFEST_DIR) return { ...manifestKey(name, built, MANIFEST_DIR), r1csHash, current: true };
  const current =
    existsSync(zkey) && existsSync(pinPath) && readFileSync(pinPath, "utf8").trim() === r1csHash;
  if (!current && !make) throw new Error(`${name}: no key for r1cs ${r1csHash} in ${dir}`);
  return { zkey, vkeyPath, pinPath, r1csHash, current };
}

const C = await loadCrypto();
const same = (a, b) => JSON.stringify(ser(a)) === JSON.stringify(ser(b));

// Kind 16. A key belongs to one r1cs: the one the manifest records for coll_lock.
const manifest = JSON.parse(readFileSync(join(CIR, "manifest.testnet-dev.json"), "utf8"));
const lockBuilt = compile(join(CIR, "coll_lock/coll_lock.circom"), join(BUILD, "b13-coll-lock"));
const lockKey = keyFor("coll_lock", LOCK_KEY_DIR, lockBuilt, manifest.circuits.coll_lock.r1csSha256, true);
if (!lockKey.current) {
  mkdirSync(LOCK_KEY_DIR, { recursive: true });
  chmodSync(LOCK_KEY_DIR, 0o700);
  const zkey0 = join(LOCK_KEY_DIR, "coll_lock_0000.zkey");
  const entropy = randomBytes(32).toString("hex");
  snarkjs(["groth16", "setup", lockBuilt.r1cs, await ensurePtau(16), zkey0]);
  snarkjs(["zkey", "contribute", zkey0, lockKey.zkey, "--name=coll-lock-testonly", `-e=${entropy}`]);
  snarkjs(["zkey", "export", "verificationkey", lockKey.zkey, lockKey.vkeyPath]);
  writeFileSync(lockKey.pinPath, `${lockKey.r1csHash}\n`);
  console.error(`new TEST-ONLY CollLock key for r1cs ${lockKey.r1csHash}`);
}
const lockVk = JSON.parse(readFileSync(lockKey.vkeyPath, "utf8"));
if (lockVk.nPublic !== PUBLIC_ORDER.length)
  throw new Error(`CollLock key has ${lockVk.nPublic} public inputs`);

// Kind 20. Reused, and it must be the key health.move holds.
const healthBuilt = compile(join(CIR, "health/health.circom"), join(BUILD, "b12-health"));
const healthKey = keyFor("health", HEALTH_KEY_DIR, healthBuilt, null, false);
const healthVk = JSON.parse(readFileSync(healthKey.vkeyPath, "utf8"));
const healthMove = readFileSync(join(REPO, "move/v3/loan/sources/health.move"), "utf8");
const heldHash = healthMove.match(/^const VK_HASH: vector<u8> = x"([0-9a-f]{64})";$/m);
if (!heldHash) throw new Error("health.move: no VK_HASH line");

function prove(built, key, vk, name, input, publics) {
  const inputPath = join(built.dir, `b13-${name}-input.json`);
  const proofPath = join(built.dir, `b13-${name}-proof.json`);
  const publicPath = join(built.dir, `b13-${name}-public.json`);
  writeFileSync(inputPath, JSON.stringify(ser(input)));
  snarkjs(["groth16", "fullprove", inputPath, built.wasm, key.zkey, proofPath, publicPath]);
  const signals = JSON.parse(readFileSync(publicPath, "utf8"));
  if (!same(signals, publics)) throw new Error(`${name}: public signals`);
  const sui = toSuiBytes(vk, JSON.parse(readFileSync(proofPath, "utf8")), signals);
  return { proofPath, proof: sui.proof, vk: sui.vk };
}
function verifies(built, key, name, proofPath, publics) {
  const path = join(built.dir, `b13-${name}-try.json`);
  writeFileSync(path, JSON.stringify(ser(publics)));
  return verifyProof(key.vkeyPath, path, proofPath);
}

// The two input notes as the first pair of the pool tree, the shape one pool::deposit leaves.
const inNotes = INS.map((n) => commitmentOf(C, n.amount, n.sk, n.blind));
function poolTree() {
  const paths = [[inNotes[1]], [inNotes[0]]];
  let node = C.H(inNotes);
  let zero = ZERO_LEAF;
  for (let k = 1; k < LEVELS; k++) {
    zero = C.H([zero, zero]);
    paths[0].push(zero);
    paths[1].push(zero);
    node = C.H([node, zero]);
  }
  return { root: node, paths };
}
const tree = poolTree();
const borrowerPk = pkOf(C, BORROWER_SK);

const LOCK_BASE = {
  in0: INS[0].amount,
  sk0: INS[0].sk,
  blind0: INS[0].blind,
  in1: INS[1].amount,
  sk1: INS[1].sk,
  blind1: INS[1].blind,
  amt: COLL.collAmt,
  b: COLL.collBlind,
  cAmt: 20_000_000n,
  cPk: 33n,
  cBlind: 34n,
  relayer_fee: 0n,
  loanKey: KIT.loanKey,
  lockPk: collLockPk(C, KIT.loanKey, borrowerPk),
  extHash: lockExt(MODE.OPEN, KIT, NO_ADDRESS),
  ...FEE,
};
const LOCK_CASES = {
  lock_main: {},
  lock_fee7: {
    relayer_fee: 7n,
    cAmt: 20_000_000n - 7n,
    extHash: lockExt(MODE.OPEN, KIT, KIT.relayer),
    eph: 5n,
  },
  lock_const_ext: { extHash: oldLockExt, eph: 6n },
  lock_topup_mode: { extHash: lockExt(MODE.TOPUP, KIT), eph: 10n },
  lock_other_loan: { extHash: lockExt(MODE.OPEN, OTHER_LOAN, NO_ADDRESS), eph: 11n },
  lock_other_key: { loanKey: KIT.loanKey + 1n, eph: 7n },
  lock_other_cfg: { ...OTHER_FEE, eph: 8n },
  lock_other_amt: { amt: 90_000_000n, cAmt: 30_000_000n, eph: 9n },
};
// Pads as the SDK draws them: a fresh pair per proof (Z1 freeze §6.7), so no two cases insert one leaf.
let padCount = 0n;
const freshPads = () => {
  const k = 4n * padCount++;
  return { padPk0: 500n + k, padBlind0: 501n + k, padPk1: 502n + k, padBlind1: 503n + k };
};
// Health's pads and dummy seeds as packages/sdk-v3/test/collateral-kit.ts `kit` hands them to `health`
// (packages/sdk-v3/src/v3/collateral/health.ts:243-244, 275-278): out1 under pad sk 310, out2 under pad sk 320
// outside a seizure and under the keeper (sk 305, blind 306) in one, dummy seeds 312 and 313, in every case.
// A Move test walks one Health-only step per world, so no dummy nullifier is spent twice.
const KIT_PADS = {
  padSk1: 310n,
  padBlind1: 311n,
  keeperSk: 320n,
  keeperBlind: 321n,
  dummySeed0: 312n,
  dummySeed1: 313n,
};
const SEIZE_OUT2 = { keeperSk: 305n, keeperBlind: 306n };
const locks = {};
for (const [name, over] of Object.entries(LOCK_CASES)) {
  const c = collLockCase(C, { ...LOCK_BASE, ...freshPads(), ...over });
  const input = { ...c.input, root: tree.root, inPathElements: tree.paths };
  const publics = [...c.publics.slice(0, 3), tree.root, c.publics[4], c.publics[5]];
  const p = prove(lockBuilt, lockKey, lockVk, name, input, publics);
  if (!verifies(lockBuilt, lockKey, name, p.proofPath, publics)) throw new Error(`${name}: does not verify`);
  locks[name] = { c, publics, ...p };
}
const lockMain = locks.lock_main;
// What liquidation.move rebuilds from a caller's ephX, ephY, fee_ct, relayer and relayer_fee: this
// loan's key, the fee commit the loan stored, the OPEN lock ext of this loan and that relayer, and the fee.
const moveCtx = (fee, relayer = NO_ADDRESS, paid = 0n) =>
  collLockCtx(
    C,
    { loanKey: KIT.loanKey, extHash: lockExt(MODE.OPEN, KIT, relayer) },
    { ...fee, fee_commit: lockMain.c.fee.fee_commit },
    paid,
  );
if (moveCtx(lockMain.c.fee) !== lockMain.c.row.hCtx)
  throw new Error("lock_main: Move would not rebuild hCtx");
for (const [name, l] of Object.entries(locks))
  if (collLockOut(C, l.c.leaves) !== l.c.row.hOut) throw new Error(`${name}: Move would not rebuild hOut`);
const fee7 = locks.lock_fee7;
if (fee7.c.row.lock !== lockMain.c.row.lock) throw new Error("lock_fee7: not the main lock");
if (moveCtx(fee7.c.fee, KIT.relayer, 7n) !== fee7.c.row.hCtx)
  throw new Error("lock_fee7: Move would not rebuild hCtx for the kit relayer and fee 7");
for (const [relayer, paid] of [
  [NO_ADDRESS, 0n],
  [NO_ADDRESS, 7n],
  [KIT.relayer, 0n],
  [KIT.relayer, 6n],
  [OTHER_LOAN.loan, 7n],
]) {
  const moveSees = [
    ...fee7.publics.slice(0, 2),
    moveCtx(fee7.c.fee, relayer, paid),
    ...fee7.publics.slice(3),
  ];
  if (verifies(lockBuilt, lockKey, `lock_fee7-as-${paid}`, fee7.proofPath, moveSees))
    throw new Error(`lock_fee7: verifies for relayer ${relayer} and fee ${paid}`);
}
const TAMPERED_LOCKS = [
  "lock_const_ext",
  "lock_topup_mode",
  "lock_other_loan",
  "lock_other_key",
  "lock_other_cfg",
];
for (const name of TAMPERED_LOCKS) {
  const l = locks[name];
  if (l.c.row.lock !== lockMain.c.row.lock) throw new Error(`${name}: not the main lock`);
  const ctx = moveCtx(l.c.fee);
  if (ctx === l.c.row.hCtx) throw new Error(`${name}: Move would rebuild its hCtx`);
  const moveSees = [...l.publics.slice(0, 2), ctx, ...l.publics.slice(3)];
  if (verifies(lockBuilt, lockKey, `${name}-as-move`, l.proofPath, moveSees))
    throw new Error(`${name}: verifies against the hCtx Move rebuilds`);
}
if (locks.lock_other_amt.c.row.lock === lockMain.c.row.lock) throw new Error("lock_other_amt: same lock");

const OPEN_BASE = {
  ...KIT_PADS,
  ...MARKET,
  loanKey: KIT.loanKey,
  ...COLL,
  borrowerSk: BORROWER_SK,
  principal: 30_000_000_000n,
  p_spot: P_CLAIM,
  p_ema: P_CLAIM,
  expo: READING.expo,
  time_s: 0n,
  nonce: 0n,
  extHash: openExt(KIT),
  feeBps: FEE.bps,
  feeMin: FEE.feeMin,
  feeMax: FEE.feeMax,
  cfg: FEE.cfg,
};
const OPEN_CASES = {
  open_main: [MODE.OPEN, {}],
  open_release_mode: [MODE.RELEASE, { p_spot: 0n, p_ema: 0n, expo: 0n }],
  open_time5: [MODE.OPEN, { time_s: 5n }],
  open_other_price: [MODE.OPEN, { p_spot: P_OTHER, p_ema: P_OTHER }],
  open_expo7: [MODE.OPEN, { expo: 7n }],
  open_ext307: [MODE.OPEN, { extHash: 307n }],
  open_other_cfg: [MODE.OPEN, { feeBps: OTHER_FEE.bps }],
  open_add_commit: [MODE.OPEN, { addCommit: 5n }],
  open_other_lock: [MODE.OPEN, { collAmt: 90_000_000n }],
  open_other_req: [MODE.OPEN, { salt_req: 309n }],
  open_other_key: [MODE.OPEN, { loanKey: KIT.loanKey + 1n }],
  open_nonce1: [MODE.OPEN, { nonce: 1n }],
};
const opens = {};
for (const [name, [mode, over]] of Object.entries(OPEN_CASES)) {
  const c = healthCase(C, mode, { ...OPEN_BASE, ...over });
  const publics = [c.hS, c.hA, c.hD];
  const p = prove(healthBuilt, healthKey, healthVk, name, c.input, publics);
  if (!verifies(healthBuilt, healthKey, name, p.proofPath, publics))
    throw new Error(`${name}: does not verify`);
  const rows = rowsOf(c);
  opens[name] = { c, publics, outs: rows.hA.slice(3, 7), delivery: rows.hD, ...p };
}
const openMain = opens.open_main;
const healthVkHash = Buffer.from(blake2b(Buffer.from(openMain.vk, "hex"), { dkLen: 32 })).toString("hex");
if (healthVkHash !== heldHash[1]) throw new Error(`the Health key in ${HEALTH_KEY_DIR} is not health.move's`);
if (openMain.c.lock.note !== lockMain.c.row.lock)
  throw new Error("Health OPEN and CollLock open different locks");
if (opens.open_other_lock.c.lock.note !== locks.lock_other_amt.c.row.lock)
  throw new Error("the other-amount cases do not share a lock");
for (const name of Object.keys(OPEN_CASES).slice(1)) {
  if (same(opens[name].publics, openMain.publics)) throw new Error(`${name}: same digests as open_main`);
  if (verifies(healthBuilt, healthKey, `${name}-as-main`, opens[name].proofPath, openMain.publics))
    throw new Error(`${name}: verifies against open_main's digests`);
}

// RELEASE of the main lock after repayment: nonce 1 (the lock took 0), no price, the kit's terms.
const RELEASE_BASE = {
  ...OPEN_BASE,
  p_spot: 0n,
  p_ema: 0n,
  expo: 0n,
  nonce: 1n,
  extHash: releaseExt(KIT),
};
const RELEASE_CASES = { release_main: {}, release_nonce0: { nonce: 0n } };
const releases = {};
for (const [name, over] of Object.entries(RELEASE_CASES)) {
  const c = healthCase(C, MODE.RELEASE, { ...RELEASE_BASE, ...over });
  const publics = [c.hS, c.hA, c.hD];
  const p = prove(healthBuilt, healthKey, healthVk, name, c.input, publics);
  if (!verifies(healthBuilt, healthKey, name, p.proofPath, publics))
    throw new Error(`${name}: does not verify`);
  const rows = rowsOf(c);
  releases[name] = { c, publics, outs: rows.hA.slice(3, 7), delivery: rows.hD, ...p };
}
const releaseMain = releases.release_main;
if (releaseMain.c.lock.note !== lockMain.c.row.lock) throw new Error("the release opens another lock");
const back = releaseMain.c.outs[0];
if (back.amount !== COLL.collAmt || back.pk !== borrowerPk || releaseMain.c.fee !== 0n)
  throw new Error("the release does not return the whole lock to the borrower");
for (const [name, proofPath] of [
  ["release_nonce0", releases.release_nonce0.proofPath],
  ["open_main", openMain.proofPath],
]) {
  if (verifies(healthBuilt, healthKey, `${name}-as-release`, proofPath, releaseMain.publics))
    throw new Error(`${name}: verifies against release_main's digests`);
}

// HEARTBEAT of the ACTIVE loan: bucket k = 1, expiry one hour after the kit clock. Each step
// re-locks into out0, whose blinding opens the next step's lock; the release closes the chain.
const HB_BASE = {
  ...RELEASE_BASE,
  p_spot: floorAt(1n),
  p_ema: floorAt(1n),
  expo: READING.expo,
};
Object.assign(HB_BASE, { time_s: HB_EXPIRY_S, extHash: heartbeatExt(KIT) });
const heartbeats = {};
const hbProve = (name, mode, over) => {
  const c = healthCase(C, mode, { ...HB_BASE, ...over });
  const publics = [c.hS, c.hA, c.hD];
  const p = prove(healthBuilt, healthKey, healthVk, name, c.input, publics);
  if (!verifies(healthBuilt, healthKey, name, p.proofPath, publics))
    throw new Error(`${name}: does not verify`);
  const rows = rowsOf(c);
  heartbeats[name] = { c, publics, outs: rows.hA.slice(3, 7), delivery: rows.hD, ...p };
  return heartbeats[name];
};
const hbMain = hbProve("hb_main", MODE.HEARTBEAT, {});
const hbSecond = hbProve("hb_second", MODE.HEARTBEAT, {
  nonce: 2n,
  collBlind: hbMain.c.outs[0].blind,
});
const afterHb = {
  nonce: 3n,
  collBlind: hbSecond.c.outs[0].blind,
  p_spot: 0n,
  p_ema: 0n,
  expo: 0n,
};
hbProve("release_after_hb", MODE.RELEASE, { ...afterHb, time_s: 0n, extHash: releaseExt(KIT) });
// The two accepted edges: bucket K_MAX = 8, and the latest expiry.
hbProve("hb_k8", MODE.HEARTBEAT, { p_spot: floorAt(8n), p_ema: floorAt(8n) });
hbProve("hb_max_expiry", MODE.HEARTBEAT, { time_s: HB_MAX_EXPIRY_S });
const HB_TAMPER = {
  hb_k2: { p_spot: floorAt(2n), p_ema: floorAt(2n) },
  hb_expiry_plus_1: { time_s: HB_EXPIRY_S + 1n },
  hb_nonce0: { nonce: 0n },
  hb_other_key: { loanKey: KIT.loanKey + 1n },
};
for (const [name, over] of Object.entries(HB_TAMPER)) {
  const t = hbProve(name, MODE.HEARTBEAT, over);
  if (same(t.publics, hbMain.publics)) throw new Error(`${name}: same digests as hb_main`);
  if (verifies(healthBuilt, healthKey, `${name}-as-hb`, t.proofPath, hbMain.publics))
    throw new Error(`${name}: verifies against hb_main's digests`);
}
for (const [name, proofPath] of [
  ["open_main", openMain.proofPath],
  ["release_main", releaseMain.proofPath],
]) {
  if (verifies(healthBuilt, healthKey, `${name}-as-hb`, proofPath, hbMain.publics))
    throw new Error(`${name}: verifies against hb_main's digests`);
}
if (hbMain.c.lock.note !== lockMain.c.row.lock) throw new Error("hb_main opens another lock");
for (const [prev, next] of [
  [hbMain, hbSecond],
  [hbSecond, heartbeats.release_after_hb],
]) {
  if (next.c.lock.note !== prev.outs[0]) throw new Error("a chain step does not open the previous out0");
}
const relock = hbMain.c.outs[0];
if (relock.amount !== COLL.collAmt || relock.pk !== hbMain.c.lock.lockPk || hbMain.c.fee !== 0n)
  throw new Error("the heartbeat does not re-lock the whole collateral with fee 0");
const backAfter = heartbeats.release_after_hb.c.outs[0];
if (backAfter.amount !== COLL.collAmt || backAfter.pk !== borrowerPk)
  throw new Error("the release after two heartbeats does not return the whole lock");

// TOPUP of the ACTIVE loan at nonce 1. Two fresh notes are deposited after the lock, as leaves 6
// and 7 behind the lock's change, fee note and two pads. CollLock spends them into `add_note` (0.2 coin)
// under the TOPUP lock ext, and Health TOPUP re-locks 1.0 + 0.2 into out0. No price is read.
const TOP_INS = [
  { amount: 30_000_000n, sk: 12n, blind: 13n },
  { amount: 10_000_000n, sk: 14n, blind: 15n },
];
const TOP_ADD = { addAmt: 20_000_000n, addBlind: 311n };
const topNotes = TOP_INS.map((n) => commitmentOf(C, n.amount, n.sk, n.blind));
function treeOf(leaves) {
  const layers = [leaves];
  const zeros = [ZERO_LEAF];
  for (let k = 0; k < LEVELS; k++) {
    const layer = [...layers[k]];
    if (layer.length % 2) layer.push(zeros[k]);
    const next = [];
    for (let i = 0; i < layer.length; i += 2) next.push(C.H([layer[i], layer[i + 1]]));
    layers.push(next);
    zeros.push(C.H([zeros[k], zeros[k]]));
  }
  const pathOf = (idx) => layers.slice(0, LEVELS).map((layer, k) => layer[(idx >> k) ^ 1] ?? zeros[k]);
  return { root: layers[LEVELS][0], pathOf };
}
const twoLeafRoot = treeOf(inNotes).root;
if (twoLeafRoot !== tree.root) throw new Error("treeOf disagrees with poolTree on the first pair");
const { change, fee_note: lockFee, pad0, pad1 } = lockMain.c.leaves;
const topTree = treeOf([...inNotes, change, lockFee, pad0, pad1, ...topNotes]);
const TOP_IDX = [6n, 7n];
const TOP_LOCK_BASE = {
  ...LOCK_BASE,
  in0: TOP_INS[0].amount,
  sk0: TOP_INS[0].sk,
  blind0: TOP_INS[0].blind,
  in1: TOP_INS[1].amount,
  sk1: TOP_INS[1].sk,
  blind1: TOP_INS[1].blind,
  amt: TOP_ADD.addAmt,
  b: TOP_ADD.addBlind,
  cAmt: 20_000_000n,
  extHash: lockExt(MODE.TOPUP, KIT),
  eph: 12n,
};
const TOP_LOCK_CASES = {
  tlock_main: {},
  tlock_open_mode: { extHash: lockExt(MODE.OPEN, KIT, NO_ADDRESS), eph: 13n },
  tlock_other_loan: { extHash: lockExt(MODE.TOPUP, OTHER_LOAN), eph: 14n },
  tlock_const_ext: { extHash: oldLockExt, eph: 15n },
  tlock_fee7: { relayer_fee: 7n, cAmt: 20_000_000n - 7n, eph: 16n },
};
const topNull = TOP_IDX.map((idx, i) => nullifierOf(C, topNotes[i], TOP_INS[i].sk, idx));
for (const [name, over] of Object.entries(TOP_LOCK_CASES)) {
  const c = collLockCase(C, { ...TOP_LOCK_BASE, ...freshPads(), ...over });
  const input = {
    ...c.input,
    root: topTree.root,
    n0: topNull[0],
    n1: topNull[1],
    inPathIndices: TOP_IDX,
    inPathElements: TOP_IDX.map((idx) => topTree.pathOf(Number(idx))),
  };
  const publics = [...c.publics.slice(0, 3), topTree.root, topNull[0], topNull[1]];
  const p = prove(lockBuilt, lockKey, lockVk, name, input, publics);
  if (!verifies(lockBuilt, lockKey, name, p.proofPath, publics)) throw new Error(`${name}: does not verify`);
  locks[name] = { c, publics, ...p };
}
const tlockMain = locks.tlock_main;
// What liquidation::topup rebuilds: this loan's key, the stored fee commit, the TOPUP lock ext, fee 0.
const topupCtx = (fee) =>
  collLockCtx(
    C,
    { loanKey: KIT.loanKey, extHash: lockExt(MODE.TOPUP, KIT) },
    { ...fee, fee_commit: lockMain.c.fee.fee_commit },
    0n,
  );
if (topupCtx(tlockMain.c.fee) !== tlockMain.c.row.hCtx)
  throw new Error("tlock_main: Move would not rebuild hCtx");
for (const name of Object.keys(TOP_LOCK_CASES).slice(1)) {
  const l = locks[name];
  if (l.c.row.lock !== tlockMain.c.row.lock) throw new Error(`${name}: not the main top-up note`);
  const ctx = topupCtx(l.c.fee);
  if (ctx === l.c.row.hCtx) throw new Error(`${name}: Move would rebuild its hCtx`);
  const moveSees = [...l.publics.slice(0, 2), ctx, ...l.publics.slice(3)];
  if (verifies(lockBuilt, lockKey, `${name}-as-move`, l.proofPath, moveSees))
    throw new Error(`${name}: verifies against the hCtx Move rebuilds`);
}
// The OPEN lock proof, with the OPEN lock's notes, does not verify under the TOPUP lock ext either.
const openAsTopup = [...lockMain.publics.slice(0, 2), topupCtx(lockMain.c.fee), ...lockMain.publics.slice(3)];
if (verifies(lockBuilt, lockKey, "lock_main-as-topup", lockMain.proofPath, openAsTopup))
  throw new Error("lock_main: verifies under the TOPUP lock ext");

const TOP_BASE = { ...RELEASE_BASE, ...TOP_ADD, extHash: topupExt(KIT) };
const topups = {};
const topProve = (name, mode, over) => {
  const c = healthCase(C, mode, { ...TOP_BASE, ...over });
  const publics = [c.hS, c.hA, c.hD];
  const p = prove(healthBuilt, healthKey, healthVk, name, c.input, publics);
  if (!verifies(healthBuilt, healthKey, name, p.proofPath, publics))
    throw new Error(`${name}: does not verify`);
  const rows = rowsOf(c);
  topups[name] = { c, publics, outs: rows.hA.slice(3, 7), delivery: rows.hD, ...p };
  return topups[name];
};
const topMain = topProve("top_main", MODE.TOPUP, {});
const TOPPED = COLL.collAmt + TOP_ADD.addAmt;
const afterTop = { collAmt: TOPPED, collBlind: topMain.c.outs[0].blind, nonce: 2n, addAmt: 0n };
topProve("release_after_top", MODE.RELEASE, { ...afterTop, extHash: releaseExt(KIT) });
const TOP_TAMPER = {
  top_swapped_pair_cts: {
    extHash: topupExt(KIT, [KIT.keeperCtV1, KIT.encChange, KIT.encFee, KIT.encKeeper, KIT.encBorrower]),
  },
  top_keeper_v0: {
    extHash: topupExt(KIT, [KIT.keeperCt, KIT.encChange, KIT.encFee, KIT.encBorrower, KIT.encKeeper]),
  },
  top_nonce0: { nonce: 0n },
  top_other_key: { loanKey: KIT.loanKey + 1n },
  top_other_add: { addAmt: 25_000_000n },
};
for (const [name, over] of Object.entries(TOP_TAMPER)) {
  const t = topProve(name, MODE.TOPUP, over);
  if (same(t.publics, topMain.publics)) throw new Error(`${name}: same digests as top_main`);
  if (verifies(healthBuilt, healthKey, `${name}-as-top`, t.proofPath, topMain.publics))
    throw new Error(`${name}: verifies against top_main's digests`);
}
// The pass form (design decision 0235): top_main's case under topup_by_borrower_ext; neither proves the other.
const topByBorrower = topProve("top_by_borrower", MODE.TOPUP, { extHash: topupByBorrowerExt(KIT) });
if (verifies(healthBuilt, healthKey, "top_by_borrower-as-top", topByBorrower.proofPath, topMain.publics))
  throw new Error("top_by_borrower: verifies against top_main's digests");
if (verifies(healthBuilt, healthKey, "top_main-as-by-borrower", topMain.proofPath, topByBorrower.publics))
  throw new Error("top_main: verifies against top_by_borrower's digests");
for (const [name, proofPath] of [
  ["open_main", openMain.proofPath],
  ["hb_main", hbMain.proofPath],
  ["release_main", releaseMain.proofPath],
]) {
  if (verifies(healthBuilt, healthKey, `${name}-as-top`, proofPath, topMain.publics))
    throw new Error(`${name}: verifies against top_main's digests`);
}
if (verifies(healthBuilt, healthKey, "top_main-as-hb", topMain.proofPath, hbMain.publics))
  throw new Error("top_main: verifies against hb_main's digests");
if (topMain.c.lock.note !== lockMain.c.row.lock) throw new Error("top_main opens another lock");
if (topMain.c.input.addCommit !== tlockMain.c.row.lock)
  throw new Error("top_main adds another note than tlock_main");
const topRelock = topMain.c.outs[0];
if (topRelock.amount !== TOPPED || topRelock.pk !== topMain.c.lock.lockPk || topMain.c.fee !== 0n)
  throw new Error("the top-up does not re-lock 1.0 + 0.2 with fee 0");
if (topups.release_after_top.c.lock.note !== topMain.outs[0])
  throw new Error("release_after_top does not open top_main's out0");
const backTop = topups.release_after_top.c.outs[0];
if (backTop.amount !== TOPPED || backTop.pk !== borrowerPk)
  throw new Error("the release after the top-up does not return the whole lock");

// 0066 V3-119: a refused heartbeat changes nothing, so the loan keeps the lock `lock_main`
// opened and no heartbeat covers it. LIQUIDATE of that lock at the kit reading has no witness, while
// the same case at an underwater price proves. The circuit, not coverage, gates liquidation.
const LIQ_BASE = { ...RELEASE_BASE, ...SEIZE_OUT2, extHash: 401n, time_s: 0n };
const liqAt = (p) => healthCase(C, MODE.LIQUIDATE, { ...LIQ_BASE, p_spot: p, p_ema: p, expo: READING.expo });
let healthyRefused = "";
try {
  const c = liqAt(READING.spot);
  prove(healthBuilt, healthKey, healthVk, "liq_healthy_uncovered", c.input, [c.hS, c.hA, c.hD]);
} catch (e) {
  healthyRefused = String(e.message);
}
if (!healthyRefused.includes("Assert Failed"))
  throw new Error(
    `LIQUIDATE of the healthy, uncovered lock was not refused by a constraint: ${healthyRefused}`,
  );
const under = liqAt(3_400_000_000_000n);
const underProof = prove(healthBuilt, healthKey, healthVk, "liq_underwater", under.input, [
  under.hS,
  under.hA,
  under.hD,
]);
if (!verifies(healthBuilt, healthKey, "liq_underwater", underProof.proofPath, [under.hS, under.hA, under.hD]))
  throw new Error("the underwater control does not verify");
console.error(
  `healthy uncovered LIQUIDATE refused: ${healthyRefused.split("\n").find((l) => l.includes("Assert Failed"))}`,
);

// LIQUIDATE and DEFAULT of the ACTIVE loan, nonce 1, against the release terms (owed 31_000 loan
// coins, maturity `BASE.maturity_s`). Underwater at 34_000 and 34_100 the lender's 32_550 leaves
// a surplus; at 30_000 the seizure takes the whole lock. DEFAULT is proved at the kit reading, at
// the first second past maturity plus grace.
const LIQ_SPOT = 3_400_000_000_000n;
const LIQ_EMA = 3_410_000_000_000n;
const CAPPED_PRICE = 3_000_000_000_000n;
const DEFAULT_S = BASE.maturity_s + GRACE_S;
const SEIZE_BASE = {
  ...RELEASE_BASE,
  ...SEIZE_OUT2,
  p_spot: LIQ_SPOT,
  p_ema: LIQ_EMA,
  expo: READING.expo,
  time_s: 0n,
};
Object.assign(SEIZE_BASE, { keeper_bps: KEEPER.liq, extHash: seizeExt(MODE.LIQUIDATE, KIT) });
const DEFAULT_OVER = { p_spot: READING.spot, p_ema: READING.ema, time_s: DEFAULT_S };
Object.assign(DEFAULT_OVER, { keeper_bps: KEEPER.dflt, extHash: seizeExt(MODE.DEFAULT, KIT) });
const seizures = {};
const seizeProve = (name, mode, over) => {
  const c = healthCase(C, mode, { ...SEIZE_BASE, ...over });
  const publics = [c.hS, c.hA, c.hD];
  const p = prove(healthBuilt, healthKey, healthVk, name, c.input, publics);
  if (!verifies(healthBuilt, healthKey, name, p.proofPath, publics))
    throw new Error(`${name}: does not verify`);
  const rows = rowsOf(c);
  seizures[name] = { c, publics, outs: rows.hA.slice(3, 7), delivery: rows.hD, ...p };
  return seizures[name];
};
const liqMain = seizeProve("liq_main", MODE.LIQUIDATE, {});
const liqCapped = seizeProve("liq_capped", MODE.LIQUIDATE, { p_spot: CAPPED_PRICE, p_ema: CAPPED_PRICE });
const liqAfterHb = seizeProve("liq_after_hb", MODE.LIQUIDATE, {
  nonce: 2n,
  collBlind: hbMain.c.outs[0].blind,
});
const defaultMain = seizeProve("default_main", MODE.DEFAULT, DEFAULT_OVER);
const SEIZE_TAMPER = {
  liq_other_key: [MODE.LIQUIDATE, { loanKey: KIT.loanKey + 1n }],
  fault_main: [MODE.FAULT, { extHash: seizeExt(MODE.FAULT, KIT) }],
};
for (const [name, [mode, over]] of Object.entries(SEIZE_TAMPER)) {
  const t = seizeProve(name, mode, over);
  if (same(t.publics, liqMain.publics)) throw new Error(`${name}: same digests as liq_main`);
  if (verifies(healthBuilt, healthKey, `${name}-as-liq`, t.proofPath, liqMain.publics))
    throw new Error(`${name}: verifies against liq_main's digests`);
}
// FAULT of the topped lock (design decision 0207): what a ciphertext fault seizes after `top_main`.
const faultAfterTop = seizeProve("fault_after_top", MODE.FAULT, {
  ...afterTop,
  extHash: seizeExt(MODE.FAULT, KIT),
});
if (faultAfterTop.c.lock.note !== topMain.outs[0])
  throw new Error("fault_after_top does not open top_main's out0");
if (faultAfterTop.c.seize !== TOPPED || faultAfterTop.c.outs[1].amount !== 0n)
  throw new Error("fault_after_top does not take the whole topped lock");
const faultMainDigests = seizures.fault_main.publics;
if (verifies(healthBuilt, healthKey, "fault_after_top-as-main", faultAfterTop.proofPath, faultMainDigests))
  throw new Error("fault_after_top: verifies against fault_main's digests");
for (const [name, proofPath] of [
  ["open_main", openMain.proofPath],
  ["release_main", releaseMain.proofPath],
  ["hb_main", hbMain.proofPath],
  ["default_main", defaultMain.proofPath],
]) {
  if (verifies(healthBuilt, healthKey, `${name}-as-liq`, proofPath, liqMain.publics))
    throw new Error(`${name}: verifies against liq_main's digests`);
}
if (verifies(healthBuilt, healthKey, "liq_main-as-default", liqMain.proofPath, defaultMain.publics))
  throw new Error("liq_main: verifies against default_main's digests");
for (const t of [liqMain, liqCapped, defaultMain]) {
  if (t.c.lock.note !== lockMain.c.row.lock) throw new Error("a seizure opens another lock");
  const total = t.c.outs.reduce((n, o) => n + o.amount, t.c.fee);
  if (total !== COLL.collAmt) throw new Error("a seizure does not conserve the lock");
}
if (liqAfterHb.c.lock.note !== hbMain.outs[0]) throw new Error("liq_after_hb does not open hb_main's out0");
if (liqMain.c.outs[1].amount === 0n || defaultMain.c.outs[1].amount === 0n)
  throw new Error("liq_main or default_main leaves the borrower no surplus");
if (liqCapped.c.seize !== COLL.collAmt || liqCapped.c.outs[1].amount !== 0n)
  throw new Error("liq_capped does not take the whole lock");
let earlyRefused = "";
try {
  const c = healthCase(C, MODE.DEFAULT, { ...SEIZE_BASE, ...DEFAULT_OVER, time_s: DEFAULT_S - 1n });
  prove(healthBuilt, healthKey, healthVk, "default_early", c.input, [c.hS, c.hA, c.hD]);
} catch (e) {
  earlyRefused = String(e.message);
}
if (!earlyRefused.includes("Assert Failed"))
  throw new Error(`DEFAULT one second before maturity plus grace was not refused: ${earlyRefused}`);
console.error(`early DEFAULT refused: ${earlyRefused.split("\n").find((l) => l.includes("Assert Failed"))}`);

// Kind 17, reused: the borrower's reclaim of the main lock after a cancel.
const exitBuilt = compile(join(CIR, "reclaim_coll/reclaim_coll.circom"), join(BUILD, "crent-reclaim-coll"));
const exitKey = keyFor("reclaim_coll", EXIT_KEY_DIR, exitBuilt, null, false);
const exitVk = JSON.parse(readFileSync(exitKey.vkeyPath, "utf8"));
const exitMove = readFileSync(join(REPO, "move/v3/loan/sources/reclaim_coll_vk.move"), "utf8");
const exitHeld = exitMove.match(/^const VK_RECLAIM_COLL_HASH: vector<u8> = x"([0-9a-f]{64})";$/m);
if (!exitHeld) throw new Error("reclaim_coll_vk.move: no hash line");
const exitCase = reclaimCollCase(C, { loanKey: KIT.loanKey, ...COLL, borrowerSk: BORROWER_SK, ...FEE });
const exit = prove(exitBuilt, exitKey, exitVk, "exit", exitCase.input, exitCase.publics);
const exitVkHash = Buffer.from(blake2b(Buffer.from(exit.vk, "hex"), { dkLen: 32 })).toString("hex");
if (exitVkHash !== exitHeld[1]) throw new Error(`the key in ${EXIT_KEY_DIR} is not reclaim_coll_vk.move's`);
if (exitCase.row.lock !== lockMain.c.row.lock) throw new Error("the reclaim opens another lock");
if (exitCase.move.fee_commit !== lockMain.c.fee.fee_commit)
  throw new Error("the reclaim folds another commit");
if (exitCase.input.outAmt !== COLL.collAmt) throw new Error("the reclaim does not return the whole lock");
console.error(`CollLock constraints ${JSON.stringify(lockBuilt.counts)}`);

const vkHex = lockMain.vk;
const vkHash = Buffer.from(blake2b(Buffer.from(vkHex, "hex"), { dkLen: 32 })).toString("hex");
const vkModule = [
  "/// GENERATED on the burst server by `circuits/v3/coll_lock/gen-move-fixtures.mjs`. Do not edit.",
  "/// The collateral lock's verifying key, a compile-time constant (E-19).",
  `/// Kind ${KIND} is CollLock, r1cs sha256 ${lockKey.r1csHash}.`,
  "module essey_v3::coll_lock_vk;",
  "",
  "use sui::groth16;",
  "",
  `const KIND_COLL_LOCK: u8 = ${KIND};`,
  "",
  `// ${BANNER}`,
  `const VK_COLL_LOCK: vector<u8> = x"${vkHex}";`,
  "/// blake2b256 of `VK_COLL_LOCK`.",
  `const VK_COLL_LOCK_HASH: vector<u8> = x"${vkHash}";`,
  "",
  "public fun kind(): u8 { KIND_COLL_LOCK }",
  "",
  "public fun vk_hash(): vector<u8> { VK_COLL_LOCK_HASH }",
  "",
  "public(package) fun verify(publics: vector<u8>, proof: vector<u8>): bool {",
  "    let vk = VK_COLL_LOCK;",
  "    let pvk = groth16::prepare_verifying_key(&groth16::bn254(), &vk);",
  "    groth16::verify_groth16_proof(",
  "        &groth16::bn254(),",
  "        &pvk,",
  "        &groth16::public_proof_inputs_from_bytes(publics),",
  "        &groth16::proof_points_from_bytes(proof),",
  "    )",
  "}",
  "",
  "#[test_only]",
  "public fun vk(): vector<u8> { VK_COLL_LOCK }",
];

const u256s = (xs) => `vector[${xs.join(", ")}]`;
const lockLines = (name, note) => {
  const l = locks[name];
  const f = l.c.fee;
  return [
    "",
    `/// ${note}`,
    `public fun ${name}_proof(): vector<u8> { x"${l.proof}" }`,
    `public fun ${name}_change(): u256 { ${l.c.leaves.change} }`,
    `public fun ${name}_fee_note(): u256 { ${l.c.leaves.fee_note} }`,
    `public fun ${name}_pads(): vector<u256> { ${u256s([l.c.leaves.pad0, l.c.leaves.pad1])} }`,
    `public fun ${name}_h_out(): u256 { ${l.c.row.hOut} }`,
    `public fun ${name}_eph(): vector<u256> { ${u256s([f.ephX, f.ephY, f.fee_ct])} }`,
  ];
};
const openLines = (name, note, from = opens) => {
  const o = from[name];
  return [
    "",
    `/// ${note}`,
    `public fun ${name}_proof(): vector<u8> { x"${o.proof}" }`,
    `public fun ${name}_outs(): vector<u256> { ${u256s(o.outs)} }`,
    `public fun ${name}_delivery(): vector<u256> { ${u256s(o.delivery)} }`,
  ];
};
const fixtures = [
  "/// GENERATED on the burst server by `circuits/v3/coll_lock/gen-move-fixtures.mjs`. Do not edit.",
  `/// Real CollLock proofs under the TEST-ONLY kind ${KIND} key in \`coll_lock_vk\` and real Health proofs`,
  `/// under the kind 20 key in \`health\`. ${BANNER}`,
  "/// Loan key 0x1234, borrower sk 302, 1.0 collateral coin locked out of notes of 0.7 and 0.5,",
  "/// principal 30_000 loan coins. Collateral fee config (37 bps, min 0, max 50_000) at version 2.",
  "/// Every value here comes from `ref.mjs` and `crypto.mjs`, not from Move.",
  "#[test_only]",
  "module essey_v3::liquidation_fixtures;",
  "",
  "/// The generator's copies of what the test kit leaves: `liquidation_tests` compares them.",
  `public fun kit_loan(): address { @${KIT.loan} }`,
  `public fun kit_relayer(): address { @${KIT.relayer} }`,
  `public fun kit_pool_c(): address { @${KIT.poolC} }`,
  `public fun kit_market(): address { @${KIT.market} }`,
  `public fun keeper_ct(): vector<u8> { x"${KIT.keeperCt}" }`,
  "",
  `public fun fee_commit(): u256 { ${lockMain.c.fee.fee_commit} }`,
  `public fun in_notes(): vector<u256> { ${u256s(inNotes)} }`,
  `public fun funded(): u64 { ${INS[0].amount + INS[1].amount} }`,
  `public fun root(): u256 { ${tree.root} }`,
  `public fun n0(): u256 { ${lockMain.publics[4]} }`,
  `public fun n1(): u256 { ${lockMain.publics[5]} }`,
  `public fun lock(): u256 { ${lockMain.c.row.lock} }`,
  `public fun other_amt_lock(): u256 { ${locks.lock_other_amt.c.row.lock} }`,
  `public fun req_commit(): u256 { ${openMain.c.reqH} }`,
  `public fun other_req_commit(): u256 { ${opens.open_other_req.c.reqH} }`,
  "/// The request commit folds the collateral note, so the 0.9 coin lock has its own.",
  `public fun other_amt_req_commit(): u256 { ${opens.open_other_lock.c.reqH} }`,
  `public fun spot(): u64 { ${READING.spot} }`,
  `public fun ema(): u64 { ${READING.ema} }`,
  `public fun expo(): u64 { ${READING.expo} }`,
  `public fun p_claim(): u64 { ${P_CLAIM} }`,
  `public fun p_other(): u64 { ${P_OTHER} }`,
  "/// `liquidation::open_lock_ext` (relayer @0x0, then the kit relayer), `topup_lock_ext` and",
  "/// `open_ext` of the kit values, from JS.",
  `public fun lock_ext(): u256 { ${lockExt(MODE.OPEN, KIT, NO_ADDRESS)} }`,
  `public fun lock_ext_relayer(): u256 { ${lockExt(MODE.OPEN, KIT, KIT.relayer)} }`,
  `public fun topup_lock_ext(): u256 { ${lockExt(MODE.TOPUP, KIT)} }`,
  `public fun open_ext(): u256 { ${openExt(KIT)} }`,
  `public fun lock_main_h_ctx(): u256 { ${lockMain.c.row.hCtx} }`,
  ...lockLines("lock_main", "The lock the entry accepts."),
  ...lockLines(
    "lock_fee7",
    "The witness funds a relayer fee of 7 out of the change, bound to `kit_relayer` (lock_ext_relayer).",
  ),
  ...lockLines("lock_const_ext", "Proved with the constant ext `pool::ext_hash(0, @0x0, @0x0, 0, 3)`."),
  ...lockLines("lock_topup_mode", "Proved with this loan's TOPUP lock ext."),
  ...lockLines("lock_other_loan", "Proved with the OPEN lock ext of loan 0x5a5a…5a, same loan key."),
  ...lockLines("lock_other_key", "Proved for loan key 0x1235, same lock note."),
  ...lockLines("lock_other_cfg", "Proved against a 50 bps collateral config."),
  ...lockLines("lock_other_amt", "Locks 0.9 coin: the lock note is `other_amt_lock`."),
  ...openLines("open_main", "Health OPEN the entry accepts: price `p_claim`, exponent 8, time 0, nonce 0."),
  ...openLines("open_release_mode", "Mode 6 (RELEASE) for the same lock."),
  ...openLines("open_time5", "OPEN with time_s 5."),
  ...openLines("open_other_price", "OPEN at `p_other`."),
  ...openLines("open_expo7", "OPEN at `p_claim` with exponent 7."),
  ...openLines("open_ext307", "OPEN with ext_hash 307."),
  ...openLines("open_other_cfg", "OPEN against a 50 bps collateral config."),
  ...openLines("open_add_commit", "OPEN with add_commit 5."),
  ...openLines("open_other_lock", "OPEN for the 0.9 coin lock, `other_amt_lock`."),
  ...openLines("open_other_req", "OPEN for `other_req_commit`."),
  ...openLines("open_other_key", "OPEN for loan key 0x1235."),
  ...openLines("open_nonce1", "OPEN with nonce 1."),
  "",
  "/// The terms commit `release_main` was proved against, and its ext of the kit's two ciphertexts.",
  `public fun terms_commit(): u256 { ${releaseMain.c.termsH} }`,
  `public fun release_ext(): u256 { ${releaseExt(KIT)} }`,
  `public fun release_out(): u256 { ${releaseMain.outs[0]} }`,
  ...openLines("release_main", "Health RELEASE the entry accepts: nonce 1, price rows 0, time 0.", releases),
  ...openLines("release_nonce0", "RELEASE with nonce 0.", releases),
  "",
  "/// HEARTBEAT at bucket 1 (floor `hb_floor`), expiry `hb_expiry_s`, ext of the kit's two ciphertexts.",
  `public fun hb_floor(): u64 { ${floorAt(1n)} }`,
  `public fun hb_expiry_s(): u64 { ${HB_EXPIRY_S} }`,
  `public fun hb_ext(): u256 { ${heartbeatExt(KIT)} }`,
  ...openLines("hb_main", "HEARTBEAT the entry accepts: nonce 1, the lock of `lock_main`.", heartbeats),
  ...openLines("hb_second", "The next HEARTBEAT: nonce 2, the lock is `hb_main`'s out0.", heartbeats),
  ...openLines("release_after_hb", "RELEASE after the two heartbeats: nonce 3.", heartbeats),
  `public fun hb_k8_floor(): u64 { ${floorAt(8n)} }`,
  `public fun hb_max_expiry_s(): u64 { ${HB_MAX_EXPIRY_S} }`,
  ...openLines("hb_k8", "HEARTBEAT at bucket 8, the last one.", heartbeats),
  ...openLines(
    "hb_max_expiry",
    "HEARTBEAT expiring `hb_max_expiry_s`, one day after the kit clock.",
    heartbeats,
  ),
  ...openLines("hb_k2", "HEARTBEAT at bucket 2's floor.", heartbeats),
  ...openLines("hb_expiry_plus_1", "HEARTBEAT with time_s one second past `hb_expiry_s`.", heartbeats),
  ...openLines("hb_nonce0", "HEARTBEAT with nonce 0.", heartbeats),
  ...openLines("hb_other_key", "HEARTBEAT for loan key 0x1235.", heartbeats),
  "",
  "/// ReclaimColl (kind 17) of the main lock to one note of the whole amount, ciphertexts `enc()` four times.",
  `public fun exit_proof(): vector<u8> { x"${exit.proof}" }`,
  `public fun exit_n(): u256 { ${exitCase.row.N} }`,
  `public fun exit_n_dummy(): u256 { ${exitCase.row.nDummy} }`,
  `public fun exit_out_note(): u256 { ${exitCase.move.outNote} }`,
  `public fun exit_fee_note(): u256 { ${exitCase.move.fee_note} }`,
  `public fun exit_pads(): vector<u256> { ${u256s([exitCase.move.pad0, exitCase.move.pad1])} }`,
  `public fun exit_eph(): vector<u256> { ${u256s([exitCase.move.ephX, exitCase.move.ephY, exitCase.move.fee_ct])} }`,
  "",
  "/// LIQUIDATE and DEFAULT, nonce 1 unless named, notes inserted with ciphertexts 0x11, 0x33, 0x44, 0x55.",
  `public fun liq_spot(): u64 { ${LIQ_SPOT} }`,
  `public fun liq_ema(): u64 { ${LIQ_EMA} }`,
  `public fun capped_price(): u64 { ${CAPPED_PRICE} }`,
  `public fun default_s(): u64 { ${DEFAULT_S} }`,
  `public fun liq_ext(): u256 { ${seizeExt(MODE.LIQUIDATE, KIT)} }`,
  `public fun default_ext(): u256 { ${seizeExt(MODE.DEFAULT, KIT)} }`,
  ...openLines("liq_main", "LIQUIDATE at `liq_spot` and `liq_ema`: the borrower keeps a surplus.", seizures),
  ...openLines(
    "liq_capped",
    "LIQUIDATE at `capped_price` for both: the lender takes the whole lock.",
    seizures,
  ),
  ...openLines("liq_after_hb", "LIQUIDATE after `hb_main`: nonce 2, the lock is its out0.", seizures),
  ...openLines("default_main", "DEFAULT at the kit reading, time `default_s`.", seizures),
  ...openLines("liq_other_key", "LIQUIDATE for loan key 0x1235.", seizures),
  ...openLines("fault_main", "FAULT (mode 7) of the lock, ext under mode 7.", seizures),
  ...openLines(
    "fault_after_top",
    "FAULT (mode 7) after `top_main`: nonce 2, the lock is its out0, ext under mode 7.",
    seizures,
  ),
  "",
  "/// TOPUP: the two notes deposited after the lock (leaves 4 and 5), the root that holds them, and",
  "/// the TOPUP lock ext and Health ext of the kit, keeper ciphertext v1 and pair ciphertexts 0x44, 0x55.",
  `public fun keeper_ct_v1(): vector<u8> { x"${KIT.keeperCtV1}" }`,
  `public fun top_in_notes(): vector<u256> { ${u256s(topNotes)} }`,
  `public fun top_funded(): u64 { ${TOP_INS[0].amount + TOP_INS[1].amount} }`,
  `public fun top_root(): u256 { ${topTree.root} }`,
  `public fun top_n0(): u256 { ${topNull[0]} }`,
  `public fun top_n1(): u256 { ${topNull[1]} }`,
  `public fun add_note(): u256 { ${tlockMain.c.row.lock} }`,
  `public fun topup_ext(): u256 { ${topupExt(KIT)} }`,
  `public fun topup_by_borrower_ext(): u256 { ${topupByBorrowerExt(KIT)} }`,
  `public fun topped(): u64 { ${TOPPED} }`,
  ...lockLines("tlock_main", "The top-up spend the entry accepts."),
  ...lockLines("tlock_open_mode", "The same spend proved with this loan's OPEN lock ext."),
  ...lockLines("tlock_other_loan", "The same spend proved with the TOPUP lock ext of loan 0x5a5a…5a."),
  ...lockLines("tlock_const_ext", "The same spend proved with the old constant ext."),
  ...lockLines("tlock_fee7", "The top-up spend funds a relayer fee of 7 out of the change."),
  ...openLines(
    "top_main",
    "Health TOPUP the entry accepts: nonce 1, the lock of `lock_main`, adds `add_note`.",
    topups,
  ),
  ...openLines("release_after_top", "RELEASE after `top_main`: nonce 2, the whole 1.2 coin lock.", topups),
  ...openLines("top_swapped_pair_cts", "TOPUP with the pair's two ciphertexts in the other order.", topups),
  ...openLines("top_keeper_v0", "TOPUP whose ext binds keeper ciphertext v0.", topups),
  ...openLines("top_nonce0", "TOPUP with nonce 0.", topups),
  ...openLines("top_other_key", "TOPUP for loan key 0x1235.", topups),
  ...openLines("top_other_add", "TOPUP adding a 0.25 coin note.", topups),
  ...openLines(
    "top_by_borrower",
    "TOPUP with the borrower's pass: `top_main` under `topup_by_borrower_ext`.",
    topups,
  ),
];
writeFileSync(join(REPO, "move/v3/loan/sources/coll_lock_vk.move"), `${vkModule.join("\n")}\n`);
writeFileSync(join(REPO, "move/v3/loan/tests/liquidation_fixtures.move"), `${fixtures.join("\n")}\n`);
console.error(`CollLock r1cs sha256 ${lockKey.r1csHash}`);
console.error(`CollLock vk blake2b256 ${vkHash}`);
console.error(`Health vk blake2b256 ${healthVkHash} (health.move)`);
const healthCount = [opens, releases, heartbeats, topups, seizures].reduce(
  (n, o) => n + Object.keys(o).length,
  0,
);
console.error(`wrote ${Object.keys(locks).length} CollLock and ${healthCount} Health proofs`);
process.exit(0);
