// Writes move/v3/loan/sources/loan_vk.move (the kind 3 key, one for offer and bid locks) and
// move/v3/loan/tests/reclaim_fixtures.move (real Reclaim proofs against one pool tree).
//   RECLAIM_KEY_DIR=/srv/essey/keys/reclaim-z1-testonly node circuits/v3/reclaim/gen-move-fixtures.mjs
//   ESSEY_V3_MANIFEST_KEY_DIR=<key directory of ceremony-keys.ts> instead: that key, never written.
// The zkey stays in RECLAIM_KEY_DIR, outside the repo. Only the verifying key and proofs are written.

import { blake2b } from "@noble/hashes/blake2.js";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { createHash } from "node:crypto";
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { R, loadCrypto, pkOf } from "../../../scripts/v3/spikes/crypto.mjs";
import { toSuiBytes } from "../../../scripts/v3/spikes/to-sui.mjs";
import { snarkjs } from "../joinsplit/harness.mjs";
import { devKeyIsStale, makeDevKey, manifestKey, manifestKeyDir } from "../manifest-key.mjs";
import { BUILD, CIR, REPO, compile, ensurePtau, ser, verifyProof } from "../test/kit.mjs";
import {
  ENCS,
  NOW_S,
  PUBLICS,
  encDigest,
  encHash,
  loanLockField,
  lock5,
  poolTree,
  reclaimInput,
  reclaimModel,
} from "./reclaim-ref.mjs";

const MANIFEST_DIR = manifestKeyDir(["RECLAIM_KEY_DIR"]);
const KEY_DIR = MANIFEST_DIR ?? process.env.RECLAIM_KEY_DIR;
if (!KEY_DIR) throw new Error("set RECLAIM_KEY_DIR to a directory outside the repo");
if (KEY_DIR.startsWith(REPO)) throw new Error("RECLAIM_KEY_DIR is inside the repo");

// loan_key and RELAYER are the values move/v3/loan/tests/reclaim_tests.move uses.
const LOAN_KEY = 0x1234n;
const SALE_KEY = 0x5a1e0001n;
const RELAYER = "0xe1a7";
const NO_ADDRESS = "0x0";
const F = 100_000n;
const FEE = { bps: 1n, feeMin: F, feeMax: F };
const BANNER = "TESTNET-DEV single-party. NOT A CEREMONY. NOT FOR VALUE.";
const OTHER_ENCS = ENCS.map((e) => e.map((byte) => byte ^ 0x44));
if (encDigest(ENCS) < R) throw new Error("pick ENCS whose digest is at least r, so mod r is exercised");

// essey_v3_config::domains::addr_field: keccak256(bcs(address)) mod R.
function addrField(address) {
  const bytes = Buffer.from(address.replace(/^0x/i, "").padStart(64, "0"), "hex");
  return BigInt(`0x${Buffer.from(keccak_256(Uint8Array.from(bytes))).toString("hex")}`) % R;
}

const built = compile(join(CIR, "reclaim/reclaim.circom"), join(BUILD, "a14b-reclaim"));
const zkey = join(KEY_DIR, "reclaim_final.zkey");
const vkeyPath = MANIFEST_DIR
  ? manifestKey("reclaim", built, MANIFEST_DIR).vkeyPath
  : join(KEY_DIR, "verification_key.json");
const r1csHash = createHash("sha256").update(readFileSync(built.r1cs)).digest("hex");

// A key belongs to one r1cs. A changed circuit gets a new key, never a reused one.
if (!MANIFEST_DIR && devKeyIsStale(KEY_DIR, "reclaim", r1csHash)) {
  const key = { r1cs: built.r1cs, r1csHash, ptau: await ensurePtau(16), vkeyPath, label: "reclaim-testonly" };
  makeDevKey(KEY_DIR, "reclaim", key, snarkjs);
  console.error(`new TEST-ONLY Reclaim key for r1cs ${r1csHash}`);
}
const vk = JSON.parse(readFileSync(vkeyPath, "utf8"));
if (vk.nPublic !== 5) throw new Error(`Reclaim key has ${vk.nPublic} public inputs`);

const C = await loadCrypto();
const offerField = loanLockField(C, LOAN_KEY, 0n);
// The dust lock copies the offer's ns (the F-1 scenario). The bid lock sits under a room's sale_key.
const LOCKS = {
  offer: { field: offerField, ownerSk: 70n, ns: 71n, amount: 10n * F, b: 72n, unlockS: NOW_S + 15n },
  bid: { field: SALE_KEY, ownerSk: 80n, ns: 81n, amount: 500_000n, b: 82n, unlockS: NOW_S },
  dust: { field: offerField, ownerSk: 90n, ns: 71n, amount: 1_000n, b: 91n, unlockS: NOW_S },
  third: { field: offerField, ownerSk: 60n, ns: 61n, amount: 2_000_000n, b: 62n, unlockS: NOW_S },
};
const leaves = Object.values(LOCKS).map((l) => lock5(C, { ...l, ownerPk: pkOf(C, l.ownerSk) }).lock);
const tree = poolTree(C, leaves);
const indexOf = Object.fromEntries(Object.keys(LOCKS).map((name, i) => [name, i]));

const CASES = {
  offer_early: { lock: "offer", nowS: NOW_S, relayer: NO_ADDRESS, relayerFee: 0n, eph: 4n },
  offer_on_time: { lock: "offer", nowS: NOW_S + 15n, relayer: NO_ADDRESS, relayerFee: 0n, eph: 5n },
  offer_other_encs: {
    lock: "offer",
    nowS: NOW_S + 15n,
    relayer: NO_ADDRESS,
    relayerFee: 0n,
    eph: 5n,
    encs: OTHER_ENCS,
  },
  bid: { lock: "bid", nowS: NOW_S, relayer: NO_ADDRESS, relayerFee: 0n, eph: 6n },
  dust: { lock: "dust", nowS: NOW_S, relayer: NO_ADDRESS, relayerFee: 0n, eph: 7n },
  fee7: { lock: "third", nowS: NOW_S, relayer: RELAYER, relayerFee: 7n, eph: 8n },
  fee7_witness0: { lock: "third", nowS: NOW_S, relayer: RELAYER, relayerFee: 0n, eph: 8n },
};

const same = (a, b) => JSON.stringify(ser(a)) === JSON.stringify(ser(b));
const verifies = (name, proofPath, signals) => {
  const path = join(built.dir, `move-${name}-try.json`);
  writeFileSync(path, JSON.stringify(ser(signals)));
  return verifyProof(vkeyPath, path, proofPath);
};

const out = {};
for (const [name, c] of Object.entries(CASES)) {
  const { field, ...lock } = LOCKS[c.lock];
  // Dummy and pads follow eph: one Move test may land several reclaims on a pool, and a twin shares them.
  const input = reclaimInput(C, {
    ...lock,
    field,
    ...FEE,
    dummySeed: 500n + c.eph,
    padPk0: 600n + c.eph,
    padPk1: 700n + c.eph,
    index: indexOf[c.lock],
    others: leaves,
    nowS: c.nowS,
    eph: c.eph,
    relayerFee: c.relayerFee,
    relayerField: addrField(c.relayer),
    encHash: encHash(c.encs ?? ENCS),
  });
  if (input.root !== tree.root) throw new Error(`${name}: not the fixture tree's root`);
  const m = reclaimModel(C, input);
  if (!m.ok) throw new Error(`${name}: ${m.error}`);
  const publics = PUBLICS.map((p) => m.row[p]);
  const inputPath = join(built.dir, `move-${name}-input.json`);
  const proofPath = join(built.dir, `move-${name}-proof.json`);
  const publicPath = join(built.dir, `move-${name}-public.json`);
  writeFileSync(inputPath, JSON.stringify(ser(input)));
  snarkjs(["groth16", "fullprove", inputPath, built.wasm, zkey, proofPath, publicPath]);
  const signals = JSON.parse(readFileSync(publicPath, "utf8"));
  if (!same(signals, publics)) throw new Error(`${name}: public signals`);
  if (!verifies(name, proofPath, publics)) throw new Error(`${name}: proof does not verify`);
  const sui = toSuiBytes(vk, JSON.parse(readFileSync(proofPath, "utf8")), signals);
  out[name] = { m, input, publics, proofPath, proof: sui.proof, vk: sui.vk };
}

if (out.offer_on_time.m.row.N === out.dust.m.row.N) throw new Error("the dust lock shares the offer's N");
if (out.offer_early.m.fee !== F || out.offer_on_time.m.fee !== 0n)
  throw new Error("the bond is not F early, 0 on time");
// What reclaim.move derives for the fee-0 witness when it pays 7 is the honest fee-7 hCtx.
const cheat = out.fee7_witness0;
const moveSees = [...cheat.publics.slice(0, 3), out.fee7.m.row.hCtx, cheat.publics[4]];
if (verifies("cheat-as-move", cheat.proofPath, moveSees))
  throw new Error("the fee-0 witness verifies against a payout of 7");
const [own, other] = [out.offer_on_time, out.offer_other_encs];
if (!same([...own.publics.slice(0, 3), own.publics[4]], [...other.publics.slice(0, 3), other.publics[4]]))
  throw new Error("offer_other_encs differs from offer_on_time beyond hCtx");
if (verifies("other-encs-as-own", other.proofPath, own.publics))
  throw new Error("a proof made for other ciphertexts verifies against the hCtx of ENCS");
console.error(`constraints ${JSON.stringify(built.counts)}`);

const vkHex = out.offer_on_time.vk;
const vkHash = Buffer.from(blake2b(Buffer.from(vkHex, "hex"), { dkLen: 32 })).toString("hex");
const vkModule = [
  "/// GENERATED by `circuits/v3/reclaim/gen-move-fixtures.mjs`. Do not edit.",
  "/// Verifying keys the loan package checks proofs against, as compile-time constants (E-19).",
  `/// Kind 3 is Reclaim(20), one key for offer and bid locks, r1cs sha256 ${r1csHash}.`,
  "module essey_v3::loan_vk;",
  "",
  "use sui::groth16;",
  "",
  "const KIND_RECLAIM: u8 = 3;",
  "",
  `// ${BANNER}`,
  `const VK_RECLAIM: vector<u8> = x"${vkHex}";`,
  "/// blake2b256 of `VK_RECLAIM`.",
  `const VK_RECLAIM_HASH: vector<u8> = x"${vkHash}";`,
  "",
  "public fun kind_reclaim(): u8 { KIND_RECLAIM }",
  "",
  "public fun reclaim_vk_hash(): vector<u8> { VK_RECLAIM_HASH }",
  "",
  "public(package) fun verify_reclaim(publics: vector<u8>, proof: vector<u8>): bool {",
  "    let vk = VK_RECLAIM;",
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
  "public fun reclaim_vk(): vector<u8> { VK_RECLAIM }",
];

const u256s = (xs) => `vector[${xs.join(", ")}]`;
const caseLines = (name, note) => {
  const { m, input, proof } = out[name];
  return [
    "",
    `/// ${note}`,
    `public fun ${name}_proof(): vector<u8> { x"${proof}" }`,
    `public fun ${name}_now_s(): u64 { ${input.now_s} }`,
    `public fun ${name}_n(): u256 { ${m.row.N} }`,
    `public fun ${name}_n_dummy(): u256 { ${m.row.nDummy} }`,
    "/// refund, fee_note, pad0, pad1: the leaves `room_apply` inserts, in order.",
    `public fun ${name}_leaves(): vector<u256> { ${u256s(m.leaves)} }`,
    `public fun ${name}_eph(): vector<u256> { ${u256s([m.lane.ephX, m.lane.ephY, m.lane.fee_ct])} }`,
    `public fun ${name}_h_ctx(): u256 { ${m.row.hCtx} }`,
    `public fun ${name}_h_out(): u256 { ${m.row.hOut} }`,
  ];
};
const fixtures = [
  "/// GENERATED by `circuits/v3/reclaim/gen-move-fixtures.mjs`. Do not edit.",
  `/// Real Reclaim(20) proofs under the TEST-ONLY kind 3 key in \`loan_vk\`. ${BANNER}`,
  `/// One pool tree of four Lock5 leaves; flat fee F = ${F} (bps 1, min = max = F), the bond on an early reclaim.`,
  "/// Every value here comes from `reclaim-ref.mjs` and `crypto.mjs`, not from Move.",
  "#[test_only]",
  "module essey_v3::reclaim_fixtures;",
  "",
  `public fun fee_commit(): u256 { ${out.offer_on_time.input.fee_commit} }`,
  `public fun bond(): u64 { ${F} }`,
  `public fun lock_field(): u256 { ${offerField} }`,
  `public fun sale_key(): u256 { ${SALE_KEY} }`,
  `public fun relayer_field(): u256 { ${addrField(RELAYER)} }`,
  "/// Leaf 0 an offer (round 0, unlock_s = now + 15), 1 a bid lock, 2 a dust lock with the offer's ns, 3 a third lock.",
  `public fun tree_leaves(): vector<u256> { ${u256s(leaves)} }`,
  `public fun root(): u256 { ${tree.root} }`,
  "/// `keccak256(bcs(encs)) mod r` for the four 128-byte ciphertexts 0x11, 0x22, 0x33, 0x44 of the entry kit.",
  `public fun enc_hash(): u256 { ${encHash(ENCS)} }`,
  "/// The same for the four ciphertexts with every byte xor 0x44.",
  `public fun other_enc_hash(): u256 { ${encHash(OTHER_ENCS)} }`,
  ...caseLines("offer_early", "Leaf 0 at now_s = unlock_s - 15: the bond F comes out of the refund."),
  ...caseLines("offer_on_time", "Leaf 0 at now_s = unlock_s: the whole lock comes back."),
  ...caseLines("offer_other_encs", "Leaf 0 on time, proved for the other ciphertexts."),
  ...caseLines("bid", "Leaf 1, a bid lock under the sale_key, on time: the same entry and key as an offer."),
  ...caseLines("dust", "Leaf 2, amount 1_000, the offer's ns, on time."),
  ...caseLines("fee7", "Leaf 3, relayer 0xe1a7, relayer fee 7 in the witness."),
  ...caseLines(
    "fee7_witness0",
    "Leaf 3, relayer 0xe1a7, relayer fee 0 in the witness: the refund keeps the 7.",
  ),
];
writeFileSync(join(REPO, "move/v3/loan/sources/loan_vk.move"), `${vkModule.join("\n")}\n`);
writeFileSync(join(REPO, "move/v3/loan/tests/reclaim_fixtures.move"), `${fixtures.join("\n")}\n`);
console.error(`vk blake2b256 ${vkHash}`);
process.exit(0);
