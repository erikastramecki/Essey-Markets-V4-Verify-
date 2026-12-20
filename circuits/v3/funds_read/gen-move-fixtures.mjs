// Writes move/v3/pool/sources/funds_read_vk.move (the kind 31 key) and
// move/v3/pool/tests/funds_read_fixtures.move (real FundsRead proofs for the Seal policy tests).
//   FUNDS_READ_KEY_DIR=/srv/essey/keys/funds-read-testonly node circuits/v3/funds_read/gen-move-fixtures.mjs
//   ESSEY_V3_MANIFEST_KEY_DIR=<key directory of ceremony-keys.ts> instead: that key, never written.
// FUNDS_READ_TARGET=sale or loan writes that package's tests/funds_read_fixtures.move instead, for its policy's
// read, and refuses unless pool's funds_read_vk.move already holds this key. Run pool first, and sale after
// the sale_settle generator.
// The zkey stays in FUNDS_READ_KEY_DIR, outside the repo. Only the verifying key and proofs are written.

import { blake2b } from "@noble/hashes/blake2.js";
import { createHash } from "node:crypto";
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { toSuiBytes } from "../../../scripts/v3/spikes/to-sui.mjs";
import { snarkjs } from "../joinsplit/harness.mjs";
import { ZERO_LEAF } from "../joinsplit/ref.mjs";
import { devKeyIsStale, makeDevKey, manifestKey, manifestKeyDir } from "../manifest-key.mjs";
import { fundsBind, sealListingBind } from "../ref/funds-bind.mjs";
import { BUILD, CIR, REPO, compile, ensurePtau, ser, verifyProof } from "../test/kit.mjs";
import { KIND, PUBLIC_ORDER, fundsReadCase, fundsReadRefusals } from "./ref.mjs";

const MANIFEST_DIR = manifestKeyDir(["FUNDS_READ_KEY_DIR"]);
const KEY_DIR = MANIFEST_DIR ?? process.env.FUNDS_READ_KEY_DIR;
if (!KEY_DIR) throw new Error("set FUNDS_READ_KEY_DIR to a directory outside the repo");
if (KEY_DIR.startsWith(REPO)) throw new Error("FUNDS_READ_KEY_DIR is inside the repo");

const BANNER = "TESTNET-DEV single-party. NOT A CEREMONY. NOT FOR VALUE.";
const F = 100_000n;
const addr = (hex) => `0x${hex.padStart(64, "0")}`;
const moveU256 = (text, name) =>
  BigInt(new RegExp(`public fun ${name}\\(\\): u256 \\{ (\\d+) \\}`).exec(text)[1]);
const moveU256s = (text, name) =>
  new RegExp(`public fun ${name}\\(\\): vector<u256> \\{ vector\\[([\\d, ]+)\\] \\}`)
    .exec(text)[1]
    .split(", ")
    .map(BigInt);

// The Seal scope each policy test reads under: `membership::seal_listing(room, viewer)`. The Move test
// compares `kit_room()` and `kit_viewer()` with the objects it builds before using any proof.
function poolTarget() {
  const OTHER_VIEWER = addr("cafe");
  const NOTE = { amount: 10n * F, sk: 401n, blinding: 402n, index: 5 };
  return {
    room: `0x${"a1".repeat(32)}`,
    viewer: addr("b0b"),
    otherViewer: OTHER_VIEWER,
    nonce: 7n,
    filler: [11n, 12n, 13n, 14n, 15n, 16n, 17n],
    note: NOTE,
    floor: `Floor 10 * F, F = ${F}.`,
    module: "privacy_v3::funds_read_fixtures",
    out: "move/v3/pool/tests/funds_read_fixtures.move",
    cases: {
      main: [
        { ...NOTE, fee: { F } },
        "The kit read: the note of 10 F, the flat F config at version 2, nonce 7.",
      ],
      other_nonce: [{ ...NOTE, fee: { F }, nonce: 8n }, "The same note and config, proved for nonce 8."],
      other_viewer: [
        { ...NOTE, fee: { F }, viewer: OTHER_VIEWER },
        "The same note and config, proved for `other_viewer()`.",
      ],
      other_cfg: [
        { ...NOTE, fee: { F, cfg: 3n } },
        "The same note, proved against the F config at version 3.",
      ],
      other_tree: [
        { ...NOTE, fee: { F }, filler: [21n, 22n, 23n, 24n, 25n, 26n, 27n] },
        "The same note among other leaves: a root the kit pool never had.",
      ],
      rate0: [
        { ...NOTE, amount: 1n, fee: { bps: 0n, feeMin: 0n, feeMax: 0n } },
        "A note of 1 under a rate-0 config (bps 0, min 0, max 0): floor 0.",
      ],
    },
  };
}

// move/v3/loan/tests/request_seal_tests.move: loan key 0x1234 (`entry_kit::key`), viewer 0xb0b, nonce 7, and the
// loan opened after its fee config moved to the flat F commit of `main`, so the loan stores that commit.
function loanTarget() {
  const NOTE = { amount: 10n * F, sk: 411n, blinding: 412n, index: 1 };
  return {
    room: addr("1234"),
    viewer: addr("b0b"),
    otherViewer: addr("cafe"),
    nonce: 7n,
    filler: [31n],
    note: NOTE,
    floor: `Floor 10 * F, F = ${F}.`,
    module: "essey_v3::funds_read_fixtures",
    out: "move/v3/loan/tests/funds_read_fixtures.move",
    cases: {
      main: [
        { ...NOTE, fee: { F } },
        "The request read: a note of 10 F, the flat F config at version 2, nonce 7.",
      ],
      other_nonce: [{ ...NOTE, fee: { F }, nonce: 8n }, "The same note and config, proved for nonce 8."],
    },
  };
}

// move/v3/sale/tests/sale_room_tests.move `listing_world`: sale key 166 (`keys::id_of_key`), SEAL_VIEWER, nonce 1,
// the sale coin's fee config (`sale_fixtures::fee_commit`, F = 25 at version 1) and a pool tree that is
// `sale_fixtures::tree_leaves()`, the zero leaf, then the member's note and one filler.
function saleTarget() {
  const fixtures = readFileSync(join(REPO, "move/v3/sale/tests/sale_fixtures.move"), "utf8");
  const SALE_F = 25n;
  const NOTE = { amount: 10n * SALE_F, sk: 421n, blinding: 422n, index: 4 };
  const fee = { F: SALE_F, cfg: 1n };
  return {
    room: addr("a6"),
    viewer: `0x${"5e".repeat(32)}`,
    otherViewer: addr("cafe"),
    nonce: 1n,
    filler: [...moveU256s(fixtures, "tree_leaves"), ZERO_LEAF, 41n],
    note: NOTE,
    feeCommit: moveU256(fixtures, "fee_commit"),
    floor: `Floor 10 * F, F = ${SALE_F}.`,
    module: "essey_v3_sale::funds_read_fixtures",
    out: "move/v3/sale/tests/funds_read_fixtures.move",
    cases: {
      main: [{ ...NOTE, fee }, "The listing read: a note of 10 F of the sale coin, nonce 1."],
      other_nonce: [{ ...NOTE, fee, nonce: 2n }, "The same note and config, proved for nonce 2."],
    },
  };
}

const TARGETS = { pool: poolTarget, loan: loanTarget, sale: saleTarget };
const TARGET = process.env.FUNDS_READ_TARGET ?? "pool";
if (!TARGETS[TARGET]) throw new Error(`FUNDS_READ_TARGET is one of ${Object.keys(TARGETS).join(", ")}`);
const T = TARGETS[TARGET]();
const { room: ROOM, viewer: VIEWER, otherViewer: OTHER_VIEWER, nonce: NONCE, filler: FILLER, note: NOTE } = T;
const CASES = Object.fromEntries(Object.entries(T.cases).map(([name, [spec]]) => [name, spec]));

const built = compile(join(CIR, "funds_read/funds_read.circom"), join(BUILD, "z1-funds-read"));
const zkey = join(KEY_DIR, "funds_read_final.zkey");
const vkeyPath = MANIFEST_DIR
  ? manifestKey("funds_read", built, MANIFEST_DIR).vkeyPath
  : join(KEY_DIR, "verification_key.json");
const r1csHash = createHash("sha256").update(readFileSync(built.r1cs)).digest("hex");

if (!MANIFEST_DIR && devKeyIsStale(KEY_DIR, "funds_read", r1csHash)) {
  const key = {
    r1cs: built.r1cs,
    r1csHash,
    ptau: await ensurePtau(16),
    vkeyPath,
    label: "funds-read-testonly",
  };
  makeDevKey(KEY_DIR, "funds_read", key, snarkjs);
  console.error(`new TEST-ONLY FundsRead key for r1cs ${r1csHash}`);
}
const vk = JSON.parse(readFileSync(vkeyPath, "utf8"));
if (vk.nPublic !== PUBLIC_ORDER.length) throw new Error(`FundsRead key has ${vk.nPublic} public inputs`);

const C = await loadCrypto();
const same = (a, b) => JSON.stringify(ser(a)) === JSON.stringify(ser(b));
const verifies = (name, proofPath, signals) => {
  const path = join(built.dir, `move-${name}-try.json`);
  writeFileSync(path, JSON.stringify(ser(signals)));
  return verifyProof(vkeyPath, path, proofPath);
};

const out = {};
for (const [name, spec] of Object.entries(CASES)) {
  const c = fundsReadCase(C, { filler: FILLER, room: ROOM, viewer: VIEWER, nonce: NONCE, ...spec });
  if (fundsReadRefusals(C, c.input).length) throw new Error(`${name}: the reference refuses its own witness`);
  const inputPath = join(built.dir, `move-${name}-input.json`);
  const proofPath = join(built.dir, `move-${name}-proof.json`);
  const publicPath = join(built.dir, `move-${name}-public.json`);
  writeFileSync(inputPath, JSON.stringify(ser(c.input)));
  snarkjs(["groth16", "fullprove", inputPath, built.wasm, zkey, proofPath, publicPath]);
  const signals = JSON.parse(readFileSync(publicPath, "utf8"));
  if (!same(signals, c.publics)) throw new Error(`${name}: public signals`);
  if (!verifies(name, proofPath, c.publics)) throw new Error(`${name}: proof does not verify`);
  const sui = toSuiBytes(vk, JSON.parse(readFileSync(proofPath, "utf8")), signals);
  const leaves = [...(spec.filler ?? FILLER)];
  leaves.splice(spec.index, 0, c.note);
  out[name] = { ...c, leaves, proofPath, proof: sui.proof, vk: sui.vk, publicsHex: sui.pub };
}

const { main } = out;
const sealBind = sealListingBind(ROOM, VIEWER);
const mainBind = fundsBind(sealBind, NONCE);
if (main.input.bindLo !== mainBind.bindLo || main.input.bindHi !== mainBind.bindHi)
  throw new Error("main: not bound to the kit read");
if (T.feeCommit !== undefined && main.input.fee_commit !== T.feeCommit)
  throw new Error("main: not the fee commit of the policy's config");
// What the policy rebuilds for `main`'s read: no proof made with one value changed verifies against it.
for (const name of ["other_nonce", "other_viewer", "other_cfg", "other_tree"].filter((n) => out[n])) {
  if (same(out[name].publics, main.publics)) throw new Error(`${name}: the publics of main`);
  if (verifies(`${name}-as-main`, out[name].proofPath, main.publics))
    throw new Error(`${name}: verifies for main's read`);
}
const swapped = [main.input.root, main.input.fee_commit, mainBind.bindHi, mainBind.bindLo];
if (verifies("main-halves-swapped", main.proofPath, swapped))
  throw new Error("main: verifies with the halves swapped");
console.error("other_*: each valid for its own read, rejected for main's");
console.error(`constraints ${JSON.stringify(built.counts)}`);

const vkHex = main.vk;
const vkHash = Buffer.from(blake2b(Buffer.from(vkHex, "hex"), { dkLen: 32 })).toString("hex");
const vkModule = [
  "/// GENERATED on the burst server by `circuits/v3/funds_read/gen-move-fixtures.mjs`. Do not edit.",
  "/// The funds-read verifying key (PRV-22 a, Z1 freeze §3.9), a compile-time constant shared by the",
  `/// request and listing Seal policies. Kind ${KIND} is FundsRead, r1cs sha256 ${r1csHash}.`,
  "/// Publics, in order: root, fee_commit, bind_lo, bind_hi (Z1 freeze §6.6).",
  "module privacy_v3::funds_read_vk;",
  "",
  "use sui::groth16;",
  "",
  `const KIND_FUNDS_READ: u8 = ${KIND};`,
  "",
  `// ${BANNER}`,
  `const VK_FUNDS_READ: vector<u8> = x"${vkHex}";`,
  "/// blake2b256 of `VK_FUNDS_READ`.",
  `const VK_FUNDS_READ_HASH: vector<u8> = x"${vkHash}";`,
  "",
  "public fun kind(): u8 { KIND_FUNDS_READ }",
  "",
  "public fun vk_hash(): vector<u8> { VK_FUNDS_READ_HASH }",
  "",
  "public fun verify(publics: vector<u8>, proof: vector<u8>): bool {",
  "    let vk = VK_FUNDS_READ;",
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
  "public fun vk(): vector<u8> { VK_FUNDS_READ }",
];

const u256s = (xs) => `vector[${xs.join(", ")}]`;
const caseLines = (name, note) => {
  const c = out[name];
  return [
    "",
    `/// ${note}`,
    `public fun ${name}_proof(): vector<u8> { x"${c.proof}" }`,
    `public fun ${name}_root(): u256 { ${c.input.root} }`,
    `public fun ${name}_fee_commit(): u256 { ${c.input.fee_commit} }`,
    `public fun ${name}_bind(): vector<u256> { ${u256s([c.input.bindLo, c.input.bindHi])} }`,
    `public fun ${name}_publics(): vector<u8> { x"${c.publicsHex}" }`,
    `public fun ${name}_leaves(): vector<u256> { ${u256s(c.leaves)} }`,
  ];
};
const fixtures = [
  "/// GENERATED on the burst server by `circuits/v3/funds_read/gen-move-fixtures.mjs`. Do not edit.",
  `/// Real FundsRead proofs under the TEST-ONLY kind ${KIND} key in \`funds_read_vk\`. ${BANNER}`,
  `/// The member's note: ${NOTE.amount} under sk ${NOTE.sk}, leaf ${NOTE.index} of \`leaves()\`. ${T.floor}`,
  "/// Each read is `membership::seal_listing(kit_room(), viewer)` with `nonce`, folded per Z1 freeze §6.6.",
  "/// Every value here comes from `ref.mjs`, `ref/funds-bind.mjs` and `crypto.mjs`, not from Move.",
  "#[test_only]",
  `module ${T.module};`,
  "",
  `public fun kit_room(): address { @${ROOM} }`,
  `public fun kit_viewer(): address { @${VIEWER} }`,
  `public fun other_viewer(): address { @${OTHER_VIEWER} }`,
  `public fun nonce(): u256 { ${NONCE} }`,
  `public fun seal_bind(): vector<u8> { x"${Buffer.from(sealBind).toString("hex")}" }`,
  "/// `<case>_leaves()` is the pool tree from index 0, in pairs for `pool::insert_into_tree_0_for_testing`.",
  ...Object.entries(T.cases).flatMap(([name, [, note]]) => caseLines(name, note)),
];
const VK_MOVE = join(REPO, "move/v3/pool/sources/funds_read_vk.move");
const vkText = `${vkModule.join("\n")}\n`;
if (TARGET === "pool") writeFileSync(VK_MOVE, vkText);
else if (readFileSync(VK_MOVE, "utf8") !== vkText)
  throw new Error("pool's funds_read_vk.move holds another key: run the pool target first");
writeFileSync(join(REPO, T.out), `${fixtures.join("\n")}\n`);
console.error(`vk blake2b256 ${vkHash}`);
process.exit(0);
