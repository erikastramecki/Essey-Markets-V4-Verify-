// Writes move/v3/sale/sources/lock_bid_vk.move (the kind 1 key) and move/v3/sale/tests/bid_fixtures.move:
// real LockBid proofs for the room move/v3/sale/tests/sale_room_tests.move opens with the real `open`.
//   ESSEY_V3_MANIFEST_KEY_DIR=<manifest key dir> node circuits/v3/lock_bid/gen-move-fixtures.mjs
// The key is the manifest lock_bid row's, checked by `manifestKey`; this generator makes no key.
// The zkey stays in the key directory, outside the repo. Only the verifying key and proofs are written.
// Bid i opens the same commit and lock as bid i of sale_settle/gen-move-fixtures.mjs, so the SaleSettle and
// Reclaim fixtures settle and reclaim a room these real bids fill.

import { blake2b } from "@noble/hashes/blake2.js";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { createHash } from "node:crypto";
import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { R, commitmentOf, loadCrypto, nullifierOf } from "../../../scripts/v3/spikes/crypto.mjs";
import { toSuiBytes } from "../../../scripts/v3/spikes/to-sui.mjs";
import { snarkjs } from "../joinsplit/harness.mjs";
import { ZERO_LEAF } from "../joinsplit/ref.mjs";
import { manifestKey, manifestKeyDir } from "../manifest-key.mjs";
import { BUILD, CIR, REPO, compile, ser, verifyProof } from "../test/kit.mjs";
import { LEVELS, lockBidCase } from "./ref.mjs";

const KEY_DIR = manifestKeyDir(["LOCK_BID_KEY_DIR"]);
if (!KEY_DIR) throw new Error("set ESSEY_V3_MANIFEST_KEY_DIR to the manifest lock_bid key's directory");

const BANNER = "TESTNET-DEV single-party. NOT A CEREMONY. NOT FOR VALUE.";
const KIND = 1;
const SALE_KEY = 0x5a1e0001n;
// sale_settle/gen-move-fixtures.mjs FEE: LockBid's base is 0, so the fee is 0 under it.
const FEE = { bps: 37n, feeMin: 1n, feeMax: 1_000n };
// What sale_room_tests.move `bid_world` leaves. `the_generator_kit_is_the_bid_world` checks each.
const KIT = {
  room: process.env.BID_ROOM_ID,
  pkg: process.env.SALE_PACKAGE_ID,
  otherRoom: `0x${"00".repeat(31)}b0`,
  // The two leaves new_pool's deposit inserts first.
  firstLeaves: [5n, 6n],
};
if (!/^0x[0-9a-f]{64}$/.test(KIT.room ?? "") || !/^0x[0-9a-f]{64}$/.test(KIT.pkg ?? ""))
  throw new Error("set BID_ROOM_ID and SALE_PACKAGE_ID to the ids sale_room_tests prints");
const RELAYER = `0x${"00".repeat(30)}e1a7`;
const NO_RELAYER = `0x${"00".repeat(32)}`;
const SBID_TAG = "ess3/sbid/";
const LEXT_TAG = "ess3/lext/";
// sale_settle BIDS and fillBid: bid i has salt 1000+i, sk 2000+i, ns 3000+i, b 4000+i.
const BIDS = [
  { v: 100n, amount: 150n },
  { v: 250n, amount: 300n },
  { v: 180n, amount: 180n },
];
const CHANGE = 20n;
// The enc_change and enc_fee bytes every bid in sale_room_tests.move passes (128 x 0x11, 128 x 0x33).
const ENCS = [new Array(128).fill(0x11), new Array(128).fill(0x33)];

const hex = (b) => Buffer.from(b).toString("hex");
const bytesOf = (h) => Uint8Array.from(Buffer.from(h.replace(/^0x/i, ""), "hex"));
const le = (v, n) => {
  const out = new Uint8Array(n);
  let x = BigInt(v);
  for (let i = 0; i < n; i++) {
    out[i] = Number(x & 0xffn);
    x >>= 8n;
  }
  return out;
};
function uleb(n) {
  const out = [];
  for (; n >= 0x80; n >>>= 7) out.push((n & 0x7f) | 0x80);
  out.push(n);
  return out;
}
const bcsVec = (b) => [...uleb(b.length), ...b];
const blake = (b) => Uint8Array.from(blake2b(Uint8Array.from(b), { dkLen: 32 }));
const sha256 = (file) => createHash("sha256").update(readFileSync(file)).digest("hex");
const same = (a, b) => JSON.stringify(ser(a)) === JSON.stringify(ser(b));

const servers = [
  ...readFileSync(join(REPO, "move/v3/config/sources/seal_servers.move"), "utf8").matchAll(
    /^const KS_\w+: address = @0x([0-9a-f]{64});$/gm,
  ),
].map((m) => m[1]);
if (servers.length !== 3) throw new Error("seal_servers.move: expected three key servers");

// sale_room::bid_key_id: blake2b256(b"ess3/bid" ‖ bcs(sale_key) ‖ bcs(seq)).
const bidKeyId = (seq) => blake([...Buffer.from("ess3/bid", "ascii"), ...le(SALE_KEY, 32), ...le(seq, 8)]);

// The bytes sale_room_tests.move `sealed_for` builds: a Seal EncryptedObject pinned to this package,
// the bid key id of `seq`, the pinned set at threshold 2, a 144-byte blob and aad = bcs(n0).
function sealedFor(seq, n0) {
  return Uint8Array.from([
    0,
    ...bytesOf(KIT.pkg),
    ...bcsVec(bidKeyId(seq)),
    3,
    ...servers.flatMap((s, i) => [...bytesOf(s), i + 1]),
    2,
    0,
    0xc0,
    ...new Array(95).fill(0),
    3,
    ...new Array(96).fill(7),
    ...new Array(32).fill(8),
    1,
    ...bcsVec(new Array(144).fill(5)),
    1,
    ...bcsVec(le(n0, 32)),
    ...new Array(32).fill(9),
  ]);
}

const modR = (bytes) => BigInt(`0x${hex(keccak_256(Uint8Array.from(bytes)))}`) % R;
// rows::enc_hash: keccak256(bcs(encs)) mod r, read big-endian.
const encHash = (encs) => modR([...uleb(encs.length), ...encs.flatMap(bcsVec)]);
const ENC_HASH = encHash(ENCS);

// sale_room::ext_hash: keccak256(bcs(ExtLockBid)) mod r, read big-endian (design decision 0039 Q2, 0071-2).
// `layout0039` drops enc_hash, the preimage before 0071-2.
function extLockBid({
  tag = SBID_TAG,
  room = KIT.room,
  seq,
  relayer,
  fee,
  reservePairs,
  commit,
  sealed,
  layout0039,
}) {
  return modR([
    ...bcsVec([...Buffer.from(tag, "ascii")]),
    ...bytesOf(room),
    ...le(seq, 8),
    ...bytesOf(relayer),
    ...le(fee, 8),
    reservePairs,
    ...le(commit, 32),
    ...bcsVec(blake(sealed)),
    ...(layout0039 ? [] : le(ENC_HASH, 32)),
  ]);
}

const C = await loadCrypto();

// Input note pairs, deposited in this order after KIT.firstLeaves. Pair i funds bid i; pair 3 the fee-7 bid.
const PAIRS = [
  ...BIDS.map((b, i) => [
    { amount: b.amount, sk: 600n + 2n * BigInt(i), blind: 700n + 2n * BigInt(i) },
    { amount: CHANGE, sk: 601n + 2n * BigInt(i), blind: 701n + 2n * BigInt(i) },
  ]),
  [
    { amount: BIDS[0].amount, sk: 660n, blind: 760n },
    { amount: CHANGE + 7n, sk: 661n, blind: 761n },
  ],
];
for (const p of PAIRS) for (const n of p) n.c = commitmentOf(C, n.amount, n.sk, n.blind);
const LEAVES = [...KIT.firstLeaves, ...PAIRS.flatMap((p) => p.map((n) => n.c))];

// The pool's depth-20 tree over LEAVES, empty leaves keccak256("tornado") mod r (merkle_tree.move:2).
function tree(leaves) {
  const zeros = [ZERO_LEAF];
  for (let k = 0; k < LEVELS; k++) zeros.push(C.H([zeros[k], zeros[k]]));
  const levels = [leaves.slice()];
  for (let k = 0; k < LEVELS; k++) {
    const cur = levels[k];
    const next = [];
    for (let j = 0; j < Math.ceil(cur.length / 2); j++)
      next.push(C.H([cur[2 * j], cur[2 * j + 1] ?? zeros[k]]));
    levels.push(next);
  }
  const path = (idx) => levels.slice(0, LEVELS).map((lv, k) => lv[(idx >> k) ^ 1] ?? zeros[k]);
  return { root: levels[LEVELS][0], path };
}
const T = tree(LEAVES);

function spendOf(pairIndex) {
  const idx0 = KIT.firstLeaves.length + 2 * pairIndex;
  const [a, b] = PAIRS[pairIndex];
  return {
    root: T.root,
    n0: nullifierOf(C, a.c, a.sk, BigInt(idx0)),
    n1: nullifierOf(C, b.c, b.sk, BigInt(idx0 + 1)),
    inAmount: [a.amount, b.amount],
    inPrivateKey: [a.sk, b.sk],
    inBlinding: [a.blind, b.blind],
    inPathIndices: [BigInt(idx0), BigInt(idx0 + 1)],
    inPathElements: [T.path(idx0), T.path(idx0 + 1)],
  };
}

// name -> bid slot, pair, seq and the ext fields the proof binds.
const CASES = {
  bid0: { slot: 0, pair: 0, seq: 0, relayer: NO_RELAYER, fee: 0n, eph: 21n },
  bid1: { slot: 1, pair: 1, seq: 1, relayer: NO_RELAYER, fee: 0n, eph: 22n },
  bid2: { slot: 2, pair: 2, seq: 2, relayer: NO_RELAYER, fee: 0n, eph: 23n },
  bid0_fee7: { slot: 0, pair: 3, seq: 0, relayer: RELAYER, fee: 7n, eph: 24n },
  bid1_at_seq0: { slot: 1, pair: 1, seq: 1, extSeq: 0, extPairs: 1, relayer: NO_RELAYER, fee: 0n, eph: 25n },
  bid0_other_room: { slot: 0, pair: 0, seq: 0, room: KIT.otherRoom, relayer: NO_RELAYER, fee: 0n, eph: 26n },
  bid0_lext: { slot: 0, pair: 0, seq: 0, tag: LEXT_TAG, relayer: NO_RELAYER, fee: 0n, eph: 27n },
  bid0_layout0039: { slot: 0, pair: 0, seq: 0, layout0039: true, relayer: NO_RELAYER, fee: 0n, eph: 28n },
};

const built = compile(join(CIR, "lock_bid/lock_bid.circom"), join(BUILD, "sale-open-lock-bid-manifest"));
const r1cs = sha256(built.r1cs);
const { zkey, vkeyPath } = manifestKey("lock_bid", built, KEY_DIR);
const vk = JSON.parse(readFileSync(vkeyPath, "utf8"));
if (vk.nPublic !== 7) throw new Error(`LockBid key has ${vk.nPublic} public inputs`);

function verifies(name, proofPath, publics) {
  const path = join(built.dir, `move-${name}-try.json`);
  writeFileSync(path, JSON.stringify(ser(publics)));
  return verifyProof(vkeyPath, path, proofPath);
}
function prove(name, input, publics) {
  const at = (k) => join(built.dir, `move-${name}-${k}.json`);
  const text = JSON.stringify(ser(input));
  if (!(existsSync(at("proof")) && existsSync(at("input")) && readFileSync(at("input"), "utf8") === text)) {
    writeFileSync(at("input"), text);
    snarkjs(["groth16", "fullprove", at("input"), built.wasm, zkey, at("proof"), at("public")]);
  }
  const signals = JSON.parse(readFileSync(at("public"), "utf8"));
  if (!same(signals, publics)) throw new Error(`${name}: public signals differ from the reference`);
  if (!verifies(name, at("proof"), publics)) throw new Error(`${name}: proof does not verify`);
  const sui = toSuiBytes(vk, JSON.parse(readFileSync(at("proof"), "utf8")), signals);
  return { proofPath: at("proof"), proof: sui.proof, vk: sui.vk };
}

const out = {};
for (const [name, k] of Object.entries(CASES)) {
  const bid = BIDS[k.slot];
  const spend = spendOf(k.pair);
  const sealed = sealedFor(k.seq, spend.n0);
  const extSeq = k.extSeq ?? k.seq;
  const c0 = lockBidCase(C, {
    in0: spend.inAmount[0],
    in1: spend.inAmount[1],
    amount: bid.amount,
    v: bid.v,
    s: 1000n + BigInt(k.slot),
    ownerSk: 2000n + BigInt(k.slot),
    ns: 3000n + BigInt(k.slot),
    b: 4000n + BigInt(k.slot),
    roomField: SALE_KEY,
    chg: CHANGE,
    pkC: 31n,
    bC: 32n + BigInt(k.pair),
    relayer_fee: k.fee,
    base: 0n,
    ...FEE,
    eph: k.eph,
    extHash: 0n,
  });
  const extHash = extLockBid({
    tag: k.tag,
    room: k.room,
    seq: extSeq,
    relayer: k.relayer,
    fee: k.fee,
    reservePairs: k.extPairs ?? (extSeq === 0 ? 3 : 1),
    commit: c0.rows.commit,
    sealed,
    layout0039: k.layout0039,
  });
  const input = { ...c0.input, ...spend, extHash };
  const publics = [c0.row.hOuts, c0.row.hCtx, spend.root, c0.v.publicAmount, extHash, spend.n0, spend.n1];
  out[name] = {
    k,
    rows: c0.rows,
    row: c0.row,
    spend,
    sealed,
    extHash,
    publics,
    ...prove(name, input, publics),
  };
}

// Bid i must be the room the SaleSettle fixtures settle.
const saleFx = readFileSync(join(REPO, "move/v3/sale/tests/sale_fixtures.move"), "utf8");
const list = (name) =>
  saleFx
    .match(new RegExp(`public fun ${name}\\(\\): vector<u256> \\{ vector\\[([0-9, ]+)\\] \\}`))[1]
    .split(", ")
    .map(BigInt);
const [fxCommits, fxLocks] = [list("commits"), list("locks")];
for (const i of [0, 1, 2]) {
  const c = out[`bid${i}`].rows;
  if (c.commit !== fxCommits[i] || c.lock !== fxLocks[i])
    throw new Error(`bid${i}: not sale_fixtures bid ${i}`);
}
const fxFee = saleFx.match(/public fun fee_commit\(\): u256 \{ (\d+) \}/)[1];
if (String(out.bid0.rows.fee_commit) !== fxFee) throw new Error("bid fee config is not the sale fixtures'");
// The refused cases differ from an honest bid in extHash only, and do not verify with the honest ext.
for (const [bad, good] of [
  ["bid1_at_seq0", "bid1"],
  ["bid0_other_room", "bid0"],
  ["bid0_lext", "bid0"],
  ["bid0_layout0039", "bid0"],
]) {
  if (out[bad].extHash === out[good].extHash) throw new Error(`${bad}: extHash does not move`);
  const moveSees = out[bad].publics.map((p, i) => (i === 4 ? out[good].extHash : p));
  if (verifies(`${bad}-as-${good}`, out[bad].proofPath, moveSees))
    throw new Error(`${bad} verifies as ${good}`);
}

const vkHex = out.bid0.vk;
const vkHash = hex(blake(bytesOf(vkHex)));
const vkModule = [
  "/// GENERATED on the burst server by `circuits/v3/lock_bid/gen-move-fixtures.mjs`. Do not edit.",
  "/// The verifying key `sale_room::bid` checks LockBid proofs against, behind this module boundary so",
  "/// the key can be swapped without touching `sale_room` (design decision 0061 §2.2).",
  `/// Kind ${KIND} is LockBid(7), r1cs sha256 ${r1cs}.`,
  "module essey_v3_sale::lock_bid_vk;",
  "",
  "use sui::groth16;",
  "",
  `const KIND_LOCK_BID: u8 = ${KIND};`,
  "",
  `// ${BANNER}`,
  `const VK_LOCK_BID: vector<u8> = x"${vkHex}";`,
  "/// blake2b256 of `VK_LOCK_BID`.",
  `const VK_LOCK_BID_HASH: vector<u8> = x"${vkHash}";`,
  "",
  "public fun kind_lock_bid(): u8 { KIND_LOCK_BID }",
  "",
  "public fun lock_bid_vk_hash(): vector<u8> { VK_LOCK_BID_HASH }",
  "",
  "public(package) fun verify(publics: vector<u8>, proof: vector<u8>): bool {",
  "    let vk = VK_LOCK_BID;",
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
  "public fun lock_bid_vk(): vector<u8> { VK_LOCK_BID }",
];

const u256s = (xs) => `vector[${xs.join(", ")}]`;
const ROWS = ["lock", "change", "fee_note", "commit", "ephX", "ephY", "fee_ct"];
const caseLines = (name, note) => {
  const c = out[name];
  return [
    "",
    `/// ${note}`,
    `public fun ${name}_proof(): vector<u8> { x"${c.proof}" }`,
    `public fun ${name}_n0(): u256 { ${c.spend.n0} }`,
    `public fun ${name}_n1(): u256 { ${c.spend.n1} }`,
    "/// lock, change, fee_note, commit, ephX, ephY, fee_ct.",
    `public fun ${name}_rows(): vector<u256> { ${u256s(ROWS.map((r) => c.rows[r]))} }`,
    `public fun ${name}_ext_hash(): u256 { ${c.extHash} }`,
    `public fun ${name}_sealed_hash(): vector<u8> { x"${hex(blake(c.sealed))}" }`,
  ];
};
const fixtures = [
  "/// GENERATED on the burst server by `circuits/v3/lock_bid/gen-move-fixtures.mjs`. Do not edit.",
  `/// Real LockBid(7) proofs under the manifest key in \`lock_bid_vk\`. ${BANNER}`,
  "/// Bid i opens sale_fixtures commit i and lock i. Every value comes from `lock_bid/ref.mjs` and `crypto.mjs`.",
  "#[test_only]",
  "module essey_v3_sale::bid_fixtures;",
  "",
  "/// The room and package ids the generator was run with (sale_room_tests `bid_world`).",
  `public fun room(): address { @${KIT.room} }`,
  `public fun package(): address { @${KIT.pkg} }`,
  `public fun relayer(): address { @${RELAYER} }`,
  "/// The note pairs `bid_world` deposits, in order, after the pool's first pair.",
  `public fun pairs(): vector<u256> { ${u256s(PAIRS.flatMap((p) => p.map((n) => n.c)))} }`,
  "/// The pool root once those pairs are in. Every proof below spends against it.",
  `public fun root(): u256 { ${T.root} }`,
  "/// `enc_hash([enc_change, enc_fee])` over the two ciphertexts every bid here passes.",
  `public fun enc_hash(): u256 { ${ENC_HASH} }`,
  ...caseLines("bid0", "Seq 0, relayer @0x0, fee 0, reserve_pairs 3."),
  ...caseLines("bid1", "Seq 1, relayer @0x0, fee 0, reserve_pairs 1."),
  ...caseLines("bid2", "Seq 2, relayer @0x0, fee 0, reserve_pairs 1."),
  ...caseLines("bid0_fee7", "Seq 0, relayer 0xe1a7, relayer fee 7, funded by pair 3."),
  ...caseLines(
    "bid1_at_seq0",
    "Bid 1's spend with an ext that differs in seq alone (0, reserve_pairs 1): refused at seq 1.",
  ),
  ...caseLines("bid0_other_room", "Bid 0 with the ext of room 0xb0: refused in this room."),
  ...caseLines("bid0_lext", "Bid 0 with the loan-kind tag ess3/lext/: refused."),
  ...caseLines("bid0_layout0039", "Bid 0 with the 0039 ext, which has no enc_hash: refused."),
];
writeFileSync(join(REPO, "move/v3/sale/sources/lock_bid_vk.move"), `${vkModule.join("\n")}\n`);
writeFileSync(join(REPO, "move/v3/sale/tests/bid_fixtures.move"), `${fixtures.join("\n")}\n`);
console.error(`lock_bid vk blake2b256 ${vkHash}, root ${T.root}`);
process.exit(0);
