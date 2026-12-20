// Writes move/v3/loan/sources/loan_repay_vk.move (the kind 14 key) and
// move/v3/loan/tests/loan_repay_fixtures.move (real LoanRepay proofs for repay_tests.move).
//   ESSEY_V3_MANIFEST_KEY_DIR=/srv/essey/keys/testnet-dev node circuits/v3/loan_repay/gen-move-fixtures.mjs
// The manifest key is only read. Only the verifying key and proofs are written.

import { blake2b } from "@noble/hashes/blake2.js";
import { createHash } from "node:crypto";
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { toSuiBytes } from "../../../scripts/v3/spikes/to-sui.mjs";
import { snarkjs } from "../joinsplit/harness.mjs";
import { NO_ADDRESS, spend } from "../joinsplit/ref.mjs";
import { manifestKey, manifestKeyDir } from "../manifest-key.mjs";
import { loanExt } from "../ref/lext.mjs";
import { BUILD, CIR, REPO, compile, ser, verifyProof } from "../test/kit.mjs";
import { KIND, PUBLIC_ORDER, loanRepayCase, repayCtx } from "./ref.mjs";

const KEY_DIR = manifestKeyDir([]);
if (!KEY_DIR) throw new Error("set ESSEY_V3_MANIFEST_KEY_DIR to the TEST-ONLY manifest key directory");

const BANNER = "TESTNET-DEV single-party. NOT A CEREMONY. NOT FOR VALUE.";
// What move/v3/loan/tests/z1_proof_tests.move `repay_world` leaves: `the_generators_kit_values_are_the_kits`.
const KIT = {
  loan: "0x8fac4aefdc1ae21c00f745605297041e0f39667844068e3757d587c8039d1e3f",
  poolL: "0xdba72804cc9504a82bbaa13ed4a83a0e2c6219d7e45125cf57fd10cbab957a97",
  relayer: "0xe1a7",
  encs: [0x11, 0x11, 0x33, 0x11].map((b) => new Uint8Array(128).fill(b)),
};
const OTHER_ENCS = [0x22, 0x22, 0x22, 0x22].map((b) => new Uint8Array(128).fill(b));
// The loan's flat fee config at open and the one an update installs after it (Z1 D5: bps 1, min = max = F).
const FEE = { bps: 1n, feeMin: 1_000n, feeMax: 1_000n };
const NEW_FEE = { bps: 1n, feeMin: 2_000n, feeMax: 2_000n };
const INS = [
  { amount: 700_000n, sk: 19n, blind: 20n },
  { amount: 400_000n, sk: 21n, blind: 22n },
];
const TERMS = { principal: 950_000n, rate: 500n, owed: 1_000_000n, maturity_s: 1_794_086_400n };

const C = await loadCrypto();
const tree = spend(C, INS);
// essey_v3::rows::loan_ext as repay.move calls it: the loan's current round, no extra.
const extOf = (relayer, encs = KIT.encs, round = 0, kind = KIND) =>
  loanExt({ kind, loan: KIT.loan, poolL: KIT.poolL, round, relayer, encs });
const BASE = {
  in0: INS[0].amount,
  sk0: INS[0].sk,
  blind0: INS[0].blind,
  in1: INS[1].amount,
  sk1: INS[1].sk,
  blind1: INS[1].blind,
  ...TERMS,
  ...FEE,
  extHash: extOf(NO_ADDRESS),
};
const CASES = {
  main: {},
  relayed: { extHash: extOf(KIT.relayer), eph: 5n },
  fee7: { extHash: extOf(KIT.relayer), relayer_fee: 7n, eph: 6n },
  new_cfg: { ...NEW_FEE, eph: 7n },
  round1: { extHash: extOf(NO_ADDRESS, KIT.encs, 1), eph: 8n },
  other_kind: { extHash: extOf(NO_ADDRESS, KIT.encs, 0, 13), eph: 9n },
};

const built = compile(join(CIR, "loan_repay/loan_repay.circom"), join(BUILD, "refi-loan-repay"));
const { zkey, vkeyPath } = manifestKey("loan_repay", built, KEY_DIR);
const r1csHash = createHash("sha256").update(readFileSync(built.r1cs)).digest("hex");
const vk = JSON.parse(readFileSync(vkeyPath, "utf8"));
if (vk.nPublic !== PUBLIC_ORDER.length) throw new Error(`LoanRepay key has ${vk.nPublic} public inputs`);

const same = (a, b) => JSON.stringify(ser(a)) === JSON.stringify(ser(b));
const verifies = (name, proofPath, signals) => {
  const path = join(built.dir, `move-${name}-try.json`);
  writeFileSync(path, JSON.stringify(ser(signals)));
  return verifyProof(vkeyPath, path, proofPath);
};

const out = {};
for (const [name, over] of Object.entries(CASES)) {
  const c = loanRepayCase(C, { ...BASE, ...over });
  const input = { ...c.input, root: tree.input.root, inPathElements: tree.input.inPathElements };
  if (input.n0 !== tree.input.n0 || input.n1 !== tree.input.n1) throw new Error(`${name}: nullifiers`);
  const publics = [...c.publics.slice(0, 5), tree.input.root, tree.input.n0, tree.input.n1];
  const inputPath = join(built.dir, `move-${name}-input.json`);
  const proofPath = join(built.dir, `move-${name}-proof.json`);
  const publicPath = join(built.dir, `move-${name}-public.json`);
  writeFileSync(inputPath, JSON.stringify(ser(input)));
  snarkjs(["groth16", "fullprove", inputPath, built.wasm, zkey, proofPath, publicPath]);
  const signals = JSON.parse(readFileSync(publicPath, "utf8"));
  if (!same(signals, publics)) throw new Error(`${name}: public signals`);
  if (!verifies(name, proofPath, publics)) throw new Error(`${name}: proof does not verify`);
  const sui = toSuiBytes(vk, JSON.parse(readFileSync(proofPath, "utf8")), signals);
  out[name] = { ...c, publics, proofPath, proof: sui.proof, vk: sui.vk };
}

const { main, relayed, fee7, new_cfg: newCfg, round1, other_kind: otherKind } = out;
if (main.fee.fee === 0n) throw new Error("the main case charges no protocol fee");
if (newCfg.move.fee_commit === main.move.fee_commit) throw new Error("the new config has the old commit");
if (main.move.terms_commit !== newCfg.move.terms_commit) throw new Error("the cases repay different terms");
// What repay.move rebuilds from each proof's own arguments under another relayer, fee, ciphertexts or
// fee commit: none of those verifies.
const moveSees = (c, m) => [
  ...c.publics.slice(0, 4),
  repayCtx(C, { ...c.move, ...m }),
  ...c.publics.slice(5),
];
for (const [name, c, m] of [
  ["main-relayed", main, { extHash: extOf(KIT.relayer) }],
  ["relayed-direct", relayed, { extHash: extOf(NO_ADDRESS) }],
  ["fee7-unpaid", fee7, { relayer_fee: 0n }],
  ["main-other-encs", main, { extHash: extOf(NO_ADDRESS, OTHER_ENCS) }],
  ["new-cfg-as-stored", newCfg, { fee_commit: main.move.fee_commit }],
  ["main-in-round-1", main, { extHash: extOf(NO_ADDRESS, KIT.encs, 1) }],
  ["round1-in-round-0", round1, { extHash: extOf(NO_ADDRESS) }],
  ["other-kind-as-14", otherKind, { extHash: extOf(NO_ADDRESS) }],
]) {
  if (verifies(name, c.proofPath, moveSees(c, m))) throw new Error(`${name}: verifies`);
}
console.error(
  "relayer, relayer fee, ciphertexts, fee commit, round and kind: each proof holds only for its own",
);
console.error(`constraints ${JSON.stringify(built.counts)}`);

const vkHex = main.vk;
const vkHash = Buffer.from(blake2b(Buffer.from(vkHex, "hex"), { dkLen: 32 })).toString("hex");
const vkModule = [
  "/// GENERATED on the burst server by `circuits/v3/loan_repay/gen-move-fixtures.mjs`. Do not edit.",
  `/// Kind ${KIND} is LoanRepay, r1cs sha256 ${r1csHash}.`,
  "module essey_v3::loan_repay_vk;",
  "",
  "use sui::groth16;",
  "",
  `const KIND_LOAN_REPAY: u8 = ${KIND};`,
  "",
  `// ${BANNER}`,
  `const VK_LOAN_REPAY: vector<u8> = x"${vkHex}";`,
  "/// blake2b256 of `VK_LOAN_REPAY`.",
  `const VK_LOAN_REPAY_HASH: vector<u8> = x"${vkHash}";`,
  "",
  "public fun kind(): u8 { KIND_LOAN_REPAY }",
  "",
  "public fun vk_hash(): vector<u8> { VK_LOAN_REPAY_HASH }",
  "",
  "public(package) fun verify(publics: vector<u8>, proof: vector<u8>): bool {",
  "    let vk = VK_LOAN_REPAY;",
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
  "public fun vk(): vector<u8> { VK_LOAN_REPAY }",
];

const u256s = (xs) => `vector[${xs.join(", ")}]`;
const caseLines = (name, note) => {
  const c = out[name];
  return [
    "",
    `/// ${note}`,
    `public fun ${name}_proof(): vector<u8> { x"${c.proof}" }`,
    `public fun ${name}_lender_note(): u256 { ${c.row.lender_note} }`,
    `public fun ${name}_change(): u256 { ${c.row.change} }`,
    `public fun ${name}_fee_note(): u256 { ${c.row.fee_note} }`,
    `public fun ${name}_pad(): u256 { ${c.row.pad} }`,
    `public fun ${name}_eph_l(): vector<u256> { ${u256s([c.move.eLx, c.move.eLy])} }`,
    `public fun ${name}_eph(): vector<u256> { ${u256s([c.move.ephX, c.move.ephY, c.move.fee_ct])} }`,
    `public fun ${name}_ext(): u256 { ${c.move.extHash} }`,
    `public fun ${name}_h_ctx(): u256 { ${c.row.hCtx} }`,
  ];
};
const fixtures = [
  "/// GENERATED on the burst server by `circuits/v3/loan_repay/gen-move-fixtures.mjs`. Do not edit.",
  `/// Real LoanRepay proofs under the TEST-ONLY kind ${KIND} key in \`loan_repay_vk\`. ${BANNER}`,
  "/// Notes of 700_000 and 400_000 repay owed 1_000_000 on principal 950_000. Loan fee config",
  "/// flat (bps 1, min 1_000, max 1_000): fee 1_000 on base owed.",
  "/// Every value here comes from `ref.mjs` and `crypto.mjs`, not from Move.",
  "#[test_only]",
  "module essey_v3::loan_repay_fixtures;",
  "",
  `public fun kit_loan(): address { @${KIT.loan} }`,
  `public fun kit_pool_l(): address { @${KIT.poolL} }`,
  `public fun fee_commit(): u256 { ${main.move.fee_commit} }`,
  `public fun new_fee_commit(): u256 { ${newCfg.move.fee_commit} }`,
  `public fun terms_commit(): u256 { ${main.move.terms_commit} }`,
  `public fun in_notes(): vector<u256> { ${u256s(tree.notes)} }`,
  `public fun funded(): u64 { ${INS[0].amount + INS[1].amount} }`,
  `public fun root(): u256 { ${tree.input.root} }`,
  `public fun n0(): u256 { ${tree.input.n0} }`,
  `public fun n1(): u256 { ${tree.input.n1} }`,
  `public fun other_enc(): vector<u8> { x"${Buffer.from(OTHER_ENCS[0]).toString("hex")}" }`,
  ...caseLines("main", "Relayer @0x0, relayer fee 0, the kit ciphertexts."),
  ...caseLines("relayed", "Relayer 0xe1a7 bound in extHash, relayer fee 0."),
  ...caseLines("fee7", "Relayer 0xe1a7, a relayer fee of 7 taken from the change."),
  ...caseLines("new_cfg", "Relayer @0x0, proved against `new_fee_commit()` (flat 2_000)."),
  ...caseLines("round1", "Relayer @0x0, the ext of round 1."),
  ...caseLines("other_kind", "Relayer @0x0, the ext under kind 13 in place of 14."),
];
writeFileSync(join(REPO, "move/v3/loan/sources/loan_repay_vk.move"), `${vkModule.join("\n")}\n`);
writeFileSync(join(REPO, "move/v3/loan/tests/loan_repay_fixtures.move"), `${fixtures.join("\n")}\n`);
console.error(`vk blake2b256 ${vkHash}`);
process.exit(0);
