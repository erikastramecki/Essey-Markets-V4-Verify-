// Makes the TEST-ONLY kind 20 key and one real Health proof per stored case shape, then writes
//   move/v3/loan/sources/health.move        the two key constants and the r1cs hash line, in place
//   move/v3/loan/tests/health_proofs.move   the proofs with the arguments `health::rows` takes
//   HEALTH_KEY_DIR=/srv/essey/keys/health-testonly node circuits/v3/health/gen-move-proofs.mjs
//   ESSEY_V3_MANIFEST_KEY_DIR=<key directory of ceremony-keys.ts> instead: that key, never written.
// The zkey stays in HEALTH_KEY_DIR, outside the repo. Only the verifying key and proofs are written.

import { blake2b } from "@noble/hashes/blake2.js";
import { createHash } from "node:crypto";
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { toSuiBytes } from "../../../scripts/v3/spikes/to-sui.mjs";
import { snarkjs } from "../joinsplit/harness.mjs";
import { devKeyIsStale, makeDevKey, manifestKey, manifestKeyDir } from "../manifest-key.mjs";
import { BUILD, CIR, REPO, compile, ensurePtau, ser, verifyProof } from "../test/kit.mjs";
import { floorPrice, rowsOf } from "./fixtures/gen-fixtures.mjs";
import { BASE, GRACE_S, MODE, healthCase } from "./ref.mjs";

const MANIFEST_DIR = manifestKeyDir(["HEALTH_KEY_DIR"]);
const KEY_DIR = MANIFEST_DIR ?? process.env.HEALTH_KEY_DIR;
if (!KEY_DIR) throw new Error("set HEALTH_KEY_DIR to a directory outside the repo");
if (KEY_DIR.startsWith(REPO)) throw new Error("HEALTH_KEY_DIR is inside the repo");

const BANNER = "TESTNET-DEV single-party. NOT A CEREMONY. NOT FOR VALUE.";
const HEALTH_MOVE = join(REPO, "move/v3/loan/sources/health.move");
const PROOFS_MOVE = join(REPO, "move/v3/loan/tests/health_proofs.move");

// The market move/v3/loan/tests/entry_kit.move:139-141 creates: 8 and 6 decimals (:130, :135).
const MARKET = { c_dec: 8n, l_dec: 6n, ltv_bps: 7_000n, liq_bps: 9_000n, bonus_bps: 500n };
const KEEPER_LIQ_BPS = 100n;
const KEEPER_DEFAULT_BPS = 50n;
// essey_v3_market::market::keeper_bps (market.move:200-204).
function keeperBps(mode) {
  if (mode === MODE.LIQUIDATE || mode === MODE.FAULT) return KEEPER_LIQ_BPS;
  return mode === MODE.DEFAULT ? KEEPER_DEFAULT_BPS : 0n;
}

const atFloor = (k) => ({ p_spot: floorPrice(k), p_ema: floorPrice(k) });
const UNPRICED = { p_spot: 0n, p_ema: 0n, expo: 0n };
const DUE = BASE.maturity_s + GRACE_S;
// The nine shapes of fixtures/gen-fixtures.mjs VALID, moved to the 9_000 bps liquidation line.
const CASES = [
  ["open_at_ltv_line", MODE.OPEN, { principal: 42_000_000_000n }],
  ["heartbeat_k1", MODE.HEARTBEAT, atFloor(1n)],
  ["heartbeat_k8_at_line", MODE.HEARTBEAT, { ...atFloor(8n), owed: 32_400_000_000n }],
  ["topup", MODE.TOPUP, { ...UNPRICED, addAmt: 20_000_000n }],
  ["liquidate_surplus", MODE.LIQUIDATE, { p_spot: 3_400_000_000_000n, p_ema: 3_300_000_000_000n }],
  ["liquidate_capped", MODE.LIQUIDATE, { p_spot: 1_000_000_000_000n, p_ema: 1_100_000_000_000n }],
  ["default", MODE.DEFAULT, { time_s: DUE, p_spot: 5_000_000_000_000n, p_ema: 7_000_000_000_000n }],
  ["release", MODE.RELEASE, UNPRICED],
  ["fault", MODE.FAULT, {}],
];

const built = compile(join(CIR, "health/health.circom"), join(BUILD, "b12-health"));
const zkey = join(KEY_DIR, "health_final.zkey");
const vkeyPath = MANIFEST_DIR
  ? manifestKey("health", built, MANIFEST_DIR).vkeyPath
  : join(KEY_DIR, "verification_key.json");
const r1csHash = createHash("sha256").update(readFileSync(built.r1cs)).digest("hex");

// A key belongs to one r1cs. A changed circuit gets a new key, never a reused one.
if (!MANIFEST_DIR && devKeyIsStale(KEY_DIR, "health", r1csHash)) {
  const key = { r1cs: built.r1cs, r1csHash, ptau: await ensurePtau(16), vkeyPath, label: "health-testonly" };
  makeDevKey(KEY_DIR, "health", key, snarkjs);
  console.error(`new TEST-ONLY Health key for r1cs ${r1csHash}`);
}
const vk = JSON.parse(readFileSync(vkeyPath, "utf8"));
if (vk.nPublic !== 3) throw new Error(`Health key has ${vk.nPublic} public inputs`);

const C = await loadCrypto();
const same = (a, b) => JSON.stringify(ser(a)) === JSON.stringify(ser(b));
const verifies = (name, proofPath, signals) => {
  const path = join(built.dir, `move-${name}-try.json`);
  writeFileSync(path, JSON.stringify(ser(signals)));
  return verifyProof(vkeyPath, path, proofPath);
};

const out = [];
for (const [name, mode, over] of CASES) {
  const c = healthCase(C, mode, { ...MARKET, keeper_bps: keeperBps(mode), ...over });
  const publics = [c.hS, c.hA, c.hD];
  const inputPath = join(built.dir, `move-${name}-input.json`);
  const proofPath = join(built.dir, `move-${name}-proof.json`);
  const publicPath = join(built.dir, `move-${name}-public.json`);
  writeFileSync(inputPath, JSON.stringify(ser(c.input)));
  snarkjs(["groth16", "fullprove", inputPath, built.wasm, zkey, proofPath, publicPath]);
  const signals = JSON.parse(readFileSync(publicPath, "utf8"));
  if (!same(signals, publics)) throw new Error(`${name}: public signals`);
  if (!verifies(name, proofPath, publics)) throw new Error(`${name}: proof does not verify`);
  const sui = toSuiBytes(vk, JSON.parse(readFileSync(proofPath, "utf8")), signals);
  const rows = rowsOf(c);
  const i = c.input;
  // The scalar arguments of `health::rows`, in its order, without the market.
  const head = [
    i.mode,
    i.loanKey,
    rows.hS[2],
    rows.hS[3],
    i.addCommit,
    rows.hS[5],
    rows.hS[6],
    i.extHash,
    i.time_s,
    i.nonce,
    i.p_spot,
    i.p_ema,
    i.expo,
  ];
  out.push({
    name,
    mode,
    head,
    outs: rows.hA.slice(3, 7),
    delivery: rows.hD,
    publics,
    proofPath,
    sui,
  });
}
const [first, second] = out;
if (verifies("cross", first.proofPath, second.publics))
  throw new Error(`the ${first.name} proof verifies against the ${second.name} digests`);
console.error(`constraints ${JSON.stringify(built.counts)}`);

const vkHex = first.sui.vk;
const vkHash = Buffer.from(blake2b(Buffer.from(vkHex, "hex"), { dkLen: 32 })).toString("hex");

// One replacement per anchor, and each anchor must match exactly once.
function splice(text, pattern, line) {
  const hits = text.match(new RegExp(pattern, "gm"));
  if (!hits || hits.length !== 1) throw new Error(`health.move: ${hits?.length ?? 0} matches for ${pattern}`);
  return text.replace(new RegExp(pattern, "m"), line);
}
let source = readFileSync(HEALTH_MOVE, "utf8");
source = splice(source, '^const VK: vector<u8> = x"[0-9a-f]*";$', `const VK: vector<u8> = x"${vkHex}";`);
source = splice(
  source,
  '^const VK_HASH: vector<u8> = x"[0-9a-f]*";$',
  `const VK_HASH: vector<u8> = x"${vkHash}";`,
);
source = splice(source, "^/// Health r1cs sha256 [0-9a-zA-Z]+\\.$", `/// Health r1cs sha256 ${r1csHash}.`);
writeFileSync(HEALTH_MOVE, source);

const u256s = (xs) => `vector[${xs.join(", ")}]`;
const fixtures = [
  "/// GENERATED on the burst server by `circuits/v3/health/gen-move-proofs.mjs`. Do not edit.",
  `/// Real Health proofs under the TEST-ONLY kind 20 key in \`health\`. ${BANNER}`,
  "/// The witness market is the one `entry_kit` creates: decimals 8 and 6, rates 7_000, 9_000 and 500,",
  "/// keeper rates 100 and 50. `head` is mode, loan_key, coll_in, commit_in, add_commit, fee_commit,",
  "/// cfg_version, ext_hash, time_s, nonce, p_spot, p_ema, expo. `digests` is hS, hA, hD.",
  "/// Every value here comes from `circuits/v3/health/ref.mjs` and `crypto.mjs`, not from Move.",
  "#[test_only]",
  "module essey_v3::health_proofs;",
  ...out.flatMap((c) => [
    "",
    `/// Mode ${c.mode}.`,
    `public fun ${c.name}_head(): vector<u256> { ${u256s(c.head)} }`,
    `public fun ${c.name}_outs(): vector<u256> { ${u256s(c.outs)} }`,
    `public fun ${c.name}_delivery(): vector<u256> { ${u256s(c.delivery)} }`,
    `public fun ${c.name}_digests(): vector<u256> { ${u256s(c.publics)} }`,
    `public fun ${c.name}_proof(): vector<u8> { x"${c.sui.proof}" }`,
  ]),
];
writeFileSync(PROOFS_MOVE, `${fixtures.join("\n")}\n`);
console.error(`r1cs sha256 ${r1csHash}`);
console.error(`vk blake2b256 ${vkHash}`);
console.error(`wrote ${out.length} proofs`);
process.exit(0);
