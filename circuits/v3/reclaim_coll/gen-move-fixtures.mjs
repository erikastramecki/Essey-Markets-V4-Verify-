// Writes move/v3/loan/sources/reclaim_coll_vk.move (the kind 17 key) and
// move/v3/loan/tests/reclaim_coll_fixtures.move (nine real ReclaimColl proofs).
//   RECLAIM_COLL_KEY_DIR=/srv/essey/keys/reclaim-coll-testonly node circuits/v3/reclaim_coll/gen-move-fixtures.mjs
//   ESSEY_V3_MANIFEST_KEY_DIR=<key directory of ceremony-keys.ts> instead: that key, never written.
// The zkey stays in RECLAIM_COLL_KEY_DIR, outside the repo. Only the verifying key and proofs are written.

import { blake2b } from "@noble/hashes/blake2.js";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { createHash } from "node:crypto";
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { R, loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { toSuiBytes } from "../../../scripts/v3/spikes/to-sui.mjs";
import { snarkjs } from "../joinsplit/harness.mjs";
import { devKeyIsStale, makeDevKey, manifestKey, manifestKeyDir } from "../manifest-key.mjs";
import { BUILD, CIR, REPO, compile, ensurePtau, ser, verifyProof } from "../test/kit.mjs";
import {
  KIND,
  KIT_ENCS,
  NO_RELAYER,
  PUBLIC_ORDER,
  encHash,
  reclaimCollCase,
  reclaimCollCtx,
  reclaimCollOut,
} from "./ref.mjs";

const MANIFEST_DIR = manifestKeyDir(["RECLAIM_COLL_KEY_DIR"]);
const KEY_DIR = MANIFEST_DIR ?? process.env.RECLAIM_COLL_KEY_DIR;
if (!KEY_DIR) throw new Error("set RECLAIM_COLL_KEY_DIR to a directory outside the repo");
if (KEY_DIR.startsWith(REPO)) throw new Error("RECLAIM_COLL_KEY_DIR is inside the repo");

// loan_key and RELAYER are the values move/v3/loan/tests/entry_kit.move uses.
const LOAN_KEY = 0x1234n;
const RELAYER = "0xe1a7";
const FEE = { bps: 37n, feeMin: 0n, feeMax: 50_000n };
// The collateral config after a change: the commit a loan opened before it must not accept.
const NEW_FEE = { bps: 50n, feeMin: 0n, feeMax: 50_000n };
const OTHER_ENCS = Array.from({ length: 4 }, () => new Uint8Array(128).fill(0x22));
const DISTINCT_ENCS = [KIT_ENCS[0], OTHER_ENCS[0], KIT_ENCS[0], OTHER_ENCS[0]];
// Pads and dummy seeds as the SDK draws them: a fresh pair per proof (Z1 freeze §6.7).
const padsOf = (k) => ({
  padPk0: 900n + 4n * k,
  padBlind0: 901n + 4n * k,
  padPk1: 902n + 4n * k,
  padBlind1: 903n + 4n * k,
  dummySeed: 7_000n + k,
});
const BANNER = "TESTNET-DEV single-party. NOT A CEREMONY. NOT FOR VALUE.";

// essey_v3_config::domains::addr_field: keccak256(bcs(address)) mod R.
function addrField(address) {
  const bytes = Buffer.from(address.replace(/^0x/i, "").padStart(64, "0"), "hex");
  return BigInt(`0x${Buffer.from(keccak_256(Uint8Array.from(bytes))).toString("hex")}`) % R;
}
if (addrField("0x0") !== NO_RELAYER) throw new Error("addr_field(@0x0) is not ref.mjs NO_RELAYER");

const built = compile(join(CIR, "reclaim_coll/reclaim_coll.circom"), join(BUILD, "crent-reclaim-coll"));
const zkey = join(KEY_DIR, "reclaim_coll_final.zkey");
const vkeyPath = MANIFEST_DIR
  ? manifestKey("reclaim_coll", built, MANIFEST_DIR).vkeyPath
  : join(KEY_DIR, "verification_key.json");
const r1csHash = createHash("sha256").update(readFileSync(built.r1cs)).digest("hex");

// A key belongs to one r1cs. A changed circuit gets a new key, never a reused one.
if (!MANIFEST_DIR && devKeyIsStale(KEY_DIR, "reclaim_coll", r1csHash)) {
  const ptau = await ensurePtau(16);
  const key = { r1cs: built.r1cs, r1csHash, ptau, vkeyPath, label: "reclaim-coll-testonly" };
  makeDevKey(KEY_DIR, "reclaim_coll", key, snarkjs);
  console.error(`new TEST-ONLY ReclaimColl key for r1cs ${r1csHash}`);
}
const vk = JSON.parse(readFileSync(vkeyPath, "utf8"));
if (vk.nPublic !== PUBLIC_ORDER.length) throw new Error(`ReclaimColl key has ${vk.nPublic} public inputs`);

const LOCKED = { loanKey: LOAN_KEY, collAmt: 1_000_000n, borrowerSk: 70n, collBlind: 31n, ...FEE };
const CASES = {
  main: { ...LOCKED, ...padsOf(0n), outPk: 74n, outB: 75n, eph: 4n },
  again: { ...LOCKED, ...padsOf(1n), outPk: 76n, outB: 77n, eph: 5n },
  other_lock: { ...LOCKED, ...padsOf(2n), collAmt: 5_000_000n, collBlind: 32n, eph: 6n },
  other_key: { ...LOCKED, ...padsOf(3n), loanKey: LOAN_KEY + 1n, eph: 7n },
  relayed: { ...LOCKED, ...padsOf(4n), relayerField: addrField(RELAYER), eph: 8n },
  other_encs: { ...LOCKED, ...padsOf(5n), encs: OTHER_ENCS, eph: 9n },
  distinct_encs: { ...LOCKED, ...padsOf(6n), encs: DISTINCT_ENCS, eph: 11n },
  new_cfg: { ...LOCKED, ...padsOf(7n), ...NEW_FEE, eph: 10n },
  dummy_reused: {
    ...LOCKED,
    ...padsOf(8n),
    dummySeed: padsOf(0n).dummySeed,
    collAmt: 5_000_000n,
    collBlind: 32n,
    eph: 12n,
  },
};

const C = await loadCrypto();
const same = (a, b) => JSON.stringify(ser(a)) === JSON.stringify(ser(b));
const verifies = (name, proofPath, signals) => {
  const path = join(built.dir, `move-${name}-try.json`);
  writeFileSync(path, JSON.stringify(ser(signals)));
  return verifyProof(vkeyPath, path, proofPath);
};

const out = {};
for (const [name, spec] of Object.entries(CASES)) {
  const c = reclaimCollCase(C, spec);
  if (c.input.outAmt !== spec.collAmt) throw new Error(`${name}: the output is not the whole collateral`);
  const inputPath = join(built.dir, `move-${name}-input.json`);
  const proofPath = join(built.dir, `move-${name}-proof.json`);
  const publicPath = join(built.dir, `move-${name}-public.json`);
  writeFileSync(inputPath, JSON.stringify(ser(c.input)));
  snarkjs(["groth16", "fullprove", inputPath, built.wasm, zkey, proofPath, publicPath]);
  const signals = JSON.parse(readFileSync(publicPath, "utf8"));
  if (!same(signals, c.publics)) throw new Error(`${name}: public signals`);
  if (!verifies(name, proofPath, c.publics)) throw new Error(`${name}: proof does not verify`);
  const sui = toSuiBytes(vk, JSON.parse(readFileSync(proofPath, "utf8")), signals);
  // What reclaim_coll.move rebuilds: relayer @0x0 and relayer fee 0, whatever the witness held,
  // with the fee commit and the ciphertext hash of the case.
  const moveCtx = reclaimCollCtx(C, { ...c.move, relayerField: NO_RELAYER, relayer_fee: 0n });
  out[name] = { ...c, proofPath, proof: sui.proof, vk: sui.vk, moveCtx };
}

const { main, again, other_lock: otherLock, other_key: otherKey, relayed } = out;
const { other_encs: otherEncs, new_cfg: newCfg, distinct_encs: distinctEncs } = out;
if (main.row.lock !== again.row.lock || main.row.N !== again.row.N)
  throw new Error("two reclaims of one lock do not share lock and N");
if (main.move.outNote === again.move.outNote) throw new Error("the second reclaim has the same output note");
if (main.row.nDummy === again.row.nDummy || main.move.pad0 === again.move.pad0)
  throw new Error("two proofs share a dummy nullifier or a pad");
const reused = out.dummy_reused;
if (reused.row.nDummy !== main.row.nDummy || reused.row.N === main.row.N)
  throw new Error("dummy_reused: not main's dummy nullifier under another lock");
const leaves = Object.values(out).flatMap((c) => [c.move.outNote, c.move.fee_note, c.move.pad0, c.move.pad1]);
if (leaves.includes(C.H([0n, 0n, 0n])))
  throw new Error("a case inserts the constant leaf Poseidon3(0, 0, 0)");
if (otherLock.row.lock === main.row.lock || otherKey.row.lock === main.row.lock)
  throw new Error("the other-lock and other-key cases open the main lock");
if (main.move.fee_commit !== relayed.move.fee_commit)
  throw new Error("the cases do not share one fee config");
if (newCfg.move.fee_commit === main.move.fee_commit) throw new Error("the new config has the old commit");
if (
  main.move.encHash !== encHash(KIT_ENCS) ||
  otherEncs.move.encHash !== encHash(OTHER_ENCS) ||
  distinctEncs.move.encHash !== encHash(DISTINCT_ENCS)
)
  throw new Error("a case does not carry the hash of its ciphertexts");
for (const name of Object.keys(CASES).filter((n) => n !== "relayed")) {
  if (out[name].moveCtx !== out[name].row.hCtx) throw new Error(`${name}: Move would not rebuild hCtx`);
  if (reclaimCollOut(C, out[name].move) !== out[name].row.hOut)
    throw new Error(`${name}: Move would not rebuild hOut`);
}
if (relayed.moveCtx === relayed.row.hCtx) throw new Error("the relayed case binds no relayer");
const moveSees = [...relayed.publics.slice(0, 5), relayed.moveCtx];
if (verifies("relayed-as-move", relayed.proofPath, moveSees))
  throw new Error("a proof that binds a relayer verifies against the @0x0 hCtx");
console.error("relayed: valid for its own hCtx, rejected for the hCtx Move rebuilds with @0x0");
// What Move rebuilds from each proof's own arguments on a loan that stored `main`'s fee commit and
// is handed the kit ciphertexts: neither proof verifies against it.
for (const [name, c] of [
  ["other_encs", otherEncs],
  ["new_cfg", newCfg],
]) {
  if (c.row.hCtx === main.row.hCtx) throw new Error(`${name}: hCtx equals main's`);
  const stored = { fee_commit: main.move.fee_commit, encHash: main.move.encHash };
  const asMain = [...c.publics.slice(0, 5), reclaimCollCtx(C, { ...c.move, ...stored })];
  if (verifies(`${name}-as-main`, c.proofPath, asMain))
    throw new Error(`${name}: verifies against main's terms`);
}
const reversed = { ...distinctEncs.move, encHash: encHash([...DISTINCT_ENCS].reverse()) };
const asReversed = [...distinctEncs.publics.slice(0, 5), reclaimCollCtx(C, reversed)];
if (verifies("distinct_encs-reversed", distinctEncs.proofPath, asReversed))
  throw new Error("distinct_encs: verifies with its ciphertexts reversed");
console.error(
  "other_encs and new_cfg: valid for their own hCtx, rejected for the kit ciphertexts and the old commit",
);
console.error(`constraints ${JSON.stringify(built.counts)}`);

const vkHex = main.vk;
const vkHash = Buffer.from(blake2b(Buffer.from(vkHex, "hex"), { dkLen: 32 })).toString("hex");
const vkModule = [
  "/// GENERATED on the burst server by `circuits/v3/reclaim_coll/gen-move-fixtures.mjs`. Do not edit.",
  "/// The collateral reclaim's verifying key, a compile-time constant (E-19).",
  `/// Kind ${KIND} is ReclaimColl, r1cs sha256 ${r1csHash}.`,
  "module essey_v3::reclaim_coll_vk;",
  "",
  "use sui::groth16;",
  "",
  `const KIND_RECLAIM_COLL: u8 = ${KIND};`,
  "",
  `// ${BANNER}`,
  `const VK_RECLAIM_COLL: vector<u8> = x"${vkHex}";`,
  "/// blake2b256 of `VK_RECLAIM_COLL`.",
  `const VK_RECLAIM_COLL_HASH: vector<u8> = x"${vkHash}";`,
  "",
  "public fun kind(): u8 { KIND_RECLAIM_COLL }",
  "",
  "public fun vk_hash(): vector<u8> { VK_RECLAIM_COLL_HASH }",
  "",
  "public(package) fun verify(publics: vector<u8>, proof: vector<u8>): bool {",
  "    let vk = VK_RECLAIM_COLL;",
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
  "public fun vk(): vector<u8> { VK_RECLAIM_COLL }",
];

const u256s = (xs) => `vector[${xs.join(", ")}]`;
const caseLines = (name, note) => {
  const c = out[name];
  return [
    "",
    `/// ${note}`,
    `public fun ${name}_proof(): vector<u8> { x"${c.proof}" }`,
    `public fun ${name}_lock(): u256 { ${c.row.lock} }`,
    `public fun ${name}_n(): u256 { ${c.row.N} }`,
    `public fun ${name}_n_dummy(): u256 { ${c.row.nDummy} }`,
    `public fun ${name}_out_note(): u256 { ${c.move.outNote} }`,
    `public fun ${name}_fee_note(): u256 { ${c.move.fee_note} }`,
    `public fun ${name}_pads(): vector<u256> { ${u256s([c.move.pad0, c.move.pad1])} }`,
    `public fun ${name}_eph(): vector<u256> { ${u256s([c.move.ephX, c.move.ephY, c.move.fee_ct])} }`,
    `public fun ${name}_h_out(): u256 { ${c.row.hOut} }`,
    `public fun ${name}_h_ctx(): u256 { ${c.row.hCtx} }`,
  ];
};
const fixtures = [
  "/// GENERATED on the burst server by `circuits/v3/reclaim_coll/gen-move-fixtures.mjs`. Do not edit.",
  `/// Real ReclaimColl proofs under the TEST-ONLY kind ${KIND} key in \`reclaim_coll_vk\`. ${BANNER}`,
  "/// Collateral fee config (37 bps, min 0, max 50_000): the fee is 0 on base 0. Borrower sk 70.",
  "/// Ciphertexts: `entry_kit::enc()` four times (`enc_hash`), except `other_encs` (`other_enc()` four times)",
  "/// and `distinct_encs` (`entry_kit::enc()`, `other_enc()`, `entry_kit::enc()`, `other_enc()`).",
  "/// Every value here comes from `ref.mjs` and `crypto.mjs`, not from Move.",
  "#[test_only]",
  "module essey_v3::reclaim_coll_fixtures;",
  "",
  `public fun fee_commit(): u256 { ${main.move.fee_commit} }`,
  `public fun new_fee_commit(): u256 { ${newCfg.move.fee_commit} }`,
  `public fun relayer_field(): u256 { ${addrField(RELAYER)} }`,
  `public fun enc_hash(): u256 { ${encHash(KIT_ENCS)} }`,
  `public fun other_enc(): vector<u8> { x"${Buffer.from(OTHER_ENCS[0]).toString("hex")}" }`,
  ...caseLines("main", "loan_key 0x1234, collateral 1_000_000 under blind 31, relayer @0x0."),
  ...caseLines("again", "The same lock again, to another output note: same lock and N as `main`."),
  ...caseLines("other_lock", "loan_key 0x1234, another lock: 5_000_000 under blind 32."),
  ...caseLines("other_key", "loan_key 0x1235, its own lock of 1_000_000 under blind 31."),
  ...caseLines("relayed", "The `main` lock with relayer 0xe1a7 bound in hCtx, relayer fee 0."),
  ...caseLines("other_encs", "The `main` lock, proved for the ciphertexts `other_enc()` four times."),
  ...caseLines("distinct_encs", "The `main` lock, proved for `enc(), other_enc(), enc(), other_enc()`."),
  ...caseLines("new_cfg", "The `main` lock, proved against `new_fee_commit()` (50 bps)."),
  ...caseLines(
    "dummy_reused",
    "The `other_lock` lock under `main`'s dummy seed: a repeat of `main_n_dummy()`.",
  ),
];
writeFileSync(join(REPO, "move/v3/loan/sources/reclaim_coll_vk.move"), `${vkModule.join("\n")}\n`);
writeFileSync(join(REPO, "move/v3/loan/tests/reclaim_coll_fixtures.move"), `${fixtures.join("\n")}\n`);
console.error(`vk blake2b256 ${vkHash}`);
process.exit(0);
