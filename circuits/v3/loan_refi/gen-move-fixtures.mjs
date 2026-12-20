// Writes move/v3/loan/sources/loan_refi_vk.move (the kind 15 key) and
// move/v3/loan/tests/loan_refi_fixtures.move (real Z1 LoanRefiSettle proofs for settle_refi_tests.move).
//   ESSEY_V3_MANIFEST_KEY_DIR=/srv/essey/keys/testnet-dev node circuits/v3/loan_refi/gen-move-fixtures.mjs
// The manifest key is only read. Only the verifying key and proofs are written.

import { blake2b } from "@noble/hashes/blake2.js";
import { createHash } from "node:crypto";
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { DOM, loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { toSuiBytes } from "../../../scripts/v3/spikes/to-sui.mjs";
import { snarkjs } from "../joinsplit/harness.mjs";
import { NO_ADDRESS, RELAYER } from "../joinsplit/ref.mjs";
import { lockField, offerOf, treeOf } from "../loan_settle/ref.mjs";
import { manifestKey, manifestKeyDir } from "../manifest-key.mjs";
import { loanExt } from "../ref/lext.mjs";
import { BUILD, CIR, REPO, compile, ser, verifyProof } from "../test/kit.mjs";
import { KIND, OUTPUTS, loanRefiCase, loanRefiRow } from "./ref.mjs";

const KEY_DIR = manifestKeyDir([]);
if (!KEY_DIR) throw new Error("set ESSEY_V3_MANIFEST_KEY_DIR to the TEST-ONLY manifest key directory");

const BANNER = "TESTNET-DEV single-party. NOT A CEREMONY. NOT FOR VALUE.";
// What move/v3/loan/tests/z1_proof_tests.move `refi_world` leaves; `the_generators_kit_values_are_the_kits`
// pins each value. keeperNew and keeperOld hash the keeper ciphertext collateral_tests.move builds for key 0x1234
// at versions 2 and 1: settle wrote version 1.
const KIT = {
  loan: "0x8fac4aefdc1ae21c00f745605297041e0f39667844068e3757d587c8039d1e3f",
  poolL: "0xdba72804cc9504a82bbaa13ed4a83a0e2c6219d7e45125cf57fd10cbab957a97",
  loanKey: 0x1234n,
  round: 1n,
  encs: [0x11, 0x22, 0x33, 0x44].map((b) => new Uint8Array(128).fill(b)),
  keeperNew: "62a21f3e11ba93e42b1210aa8c360c1c8ab6d0baafac59bf1fef8f1d1f93fad5",
  keeperOld: "22382a08b3ba89f72523000c643b7becac2692b9ba52f62796410027c2d990d4",
  // The refi round's close_ms (one step after the round-0 close it opens at) and close_ms + SETTLE_WINDOW_MS;
  // lateMs is the close_ms of a round opened one market timelock (2 days) later.
  closeMs: 1_794_000_600_000n,
  lastMs: 1_794_087_000_000n,
  lateMs: 1_794_173_400_000n,
};
// The loan's flat fee config (Z1 D2: bps 1, min = max = F), version 2.
const FEE = { bps: 1n, feeMin: 50_000n, feeMax: 50_000n, cfg: 2n };
// entry_kit's market: TCOLL 8 decimals, TLOAN 6, ltv 7_000 bps; the reading has exponent 8.
const PRICE = { cDec: 8n, lDec: 6n, expo: 8n, ltv: 7_000n, pClaim: 200_000_000n, collAmt: 5_000_000_000n };
const UNLOCK_S = KIT.lateMs / 1000n + 86_415n;
const OFFERS = {
  main: { lenderSk: 300n, encScalar: 400n, ns: 500n, unlockS: UNLOCK_S },
  other: { lenderSk: 301n, encScalar: 401n, ns: 501n, unlockS: UNLOCK_S },
};

const hex = (h) => Uint8Array.from(Buffer.from(h, "hex"));
// essey_v3::rows::loan_ext as refi.move calls it (freeze D18): round r, relayer @0x0, the four encs in leaf
// order, extra blake2b256(keeper_ct).
const extOf = (o = {}) =>
  loanExt({
    kind: KIND,
    loan: KIT.loan,
    poolL: KIT.poolL,
    round: KIT.round,
    relayer: NO_ADDRESS,
    encs: KIT.encs,
    extra: hex(KIT.keeperNew),
    ...o,
  });
const nowS = (ms) => ms / 1000n;
const BASE = {
  loanKey: KIT.loanKey,
  round: KIT.round,
  now: nowS(KIT.closeMs),
  ...FEE,
  ...PRICE,
  extHash: extOf(),
};
const CASES = {
  main: { offer: OFFERS.main },
  other_lock: { offer: OFFERS.other, eph: 5n, dummySeed: 225n, padPk: 230n },
  old_ct: { offer: OFFERS.main, extHash: extOf({ extra: hex(KIT.keeperOld) }), eph: 6n, dummySeed: 226n },
  last: { offer: OFFERS.main, now: nowS(KIT.lastMs), eph: 7n, dummySeed: 227n },
  late: { offer: OFFERS.main, now: nowS(KIT.lateMs), eph: 8n, dummySeed: 228n },
};

const C = await loadCrypto();
// Both round-1 offer locks sit in one tree; the Move test inserts these four leaves into its pool.
const field = lockField(C, KIT.loanKey, KIT.round);
const locks = Object.values(OFFERS).map((o) => offerOf(C, field, 1_000_000n, o).lock);
const leaves = [...locks, C.H([KIT.loanKey, 100n]), C.H([KIT.loanKey, 101n])];
const tree = treeOf(C, leaves);
const inTree = (c) => {
  const index = leaves.indexOf(c.parts.lock);
  if (index < 0) throw new Error("the case's lock is not one of the tree's leaves");
  const input = { ...c.input, lockIndex: BigInt(index), lockPath: tree.pathOf(index), root: tree.root };
  const row = loanRefiRow(C, input);
  return { ...c, input, row, publics: OUTPUTS.map((k) => row[k]) };
};

const built = compile(join(CIR, "loan_refi/loan_refi.circom"), join(BUILD, "z1-loan-refi"));
const { zkey, vkeyPath } = manifestKey("loan_refi", built, KEY_DIR);
const r1csHash = createHash("sha256").update(readFileSync(built.r1cs)).digest("hex");
const vk = JSON.parse(readFileSync(vkeyPath, "utf8"));
if (vk.nPublic !== OUTPUTS.length) throw new Error(`LoanRefiSettle key has ${vk.nPublic} public inputs`);

const same = (a, b) => JSON.stringify(ser(a)) === JSON.stringify(ser(b));
const verifies = (name, proofPath, signals) => {
  const path = join(built.dir, `move-${name}-try.json`);
  writeFileSync(path, JSON.stringify(ser(signals)));
  return verifyProof(vkeyPath, path, proofPath);
};

// Every value refi.move folds (freeze D18), as it holds them: the pool root, the call's nullifiers and
// leaves, the round's request, field and fee snapshot, the clock, the ext, the stored terms and
// collateral note and the price row.
function moveValues(c) {
  const p = c.parts;
  return {
    root: c.input.root,
    nLock: p.nLock,
    nDummy: p.nDummy,
    reqCommit: p.reqCommit,
    field: p.field,
    nowS: c.input.now_s,
    feeCommit: c.input.fee_commit,
    cfgVersion: c.input.cfg_version,
    ext: c.input.extHash,
    relayerFee: 0n,
    terms: p.termsCommit,
    borrowerNote: p.borrowerNote,
    feeNote: p.feeNote,
    payoffNote: p.payoffNote,
    pad: p.pad,
    d: [p.E[0], p.E[1], p.ct1, p.ct2],
    eph: [p.feeE[0], p.feeE[1], p.feeCt],
    ephP: [p.payoffE[0], p.payoffE[1]],
    termsOld: p.termsOld,
    collNote: p.collNote,
    price: [c.input.pClaim, c.input.expo, c.input.c_dec, c.input.l_dec, c.input.ltv_bps],
  };
}
function movePublics(m) {
  return [
    m.root,
    m.nLock,
    m.nDummy,
    C.H([DOM.A6, m.reqCommit, m.field, m.nowS, m.feeCommit, m.cfgVersion, m.ext, m.relayerFee]),
    C.H([DOM.A6O, m.terms, m.borrowerNote, m.feeNote, m.payoffNote, m.pad]),
    C.H([DOM.A6D, ...m.d, ...m.eph, ...m.ephP]),
    C.H([DOM.A6P, m.termsOld, m.collNote, C.H([DOM.PRICE, ...m.price])]),
  ];
}

const out = {};
for (const [name, over] of Object.entries(CASES)) {
  const c = inTree(loanRefiCase(C, { ...BASE, ...over }));
  if (!c.parts.ltvHolds) throw new Error(`${name}: the new debt is over the LTV line`);
  const move = moveValues(c);
  if (!same(movePublics(move), c.publics)) throw new Error(`${name}: Move's fold is not the reference's`);
  const inputPath = join(built.dir, `move-${name}-input.json`);
  const proofPath = join(built.dir, `move-${name}-proof.json`);
  const publicPath = join(built.dir, `move-${name}-public.json`);
  writeFileSync(inputPath, JSON.stringify(ser(c.input)));
  snarkjs(["groth16", "fullprove", inputPath, built.wasm, zkey, proofPath, publicPath]);
  const signals = JSON.parse(readFileSync(publicPath, "utf8"));
  if (!same(signals, c.publics)) throw new Error(`${name}: public signals`);
  if (!verifies(name, proofPath, c.publics)) throw new Error(`${name}: proof does not verify`);
  const sui = toSuiBytes(vk, JSON.parse(readFileSync(proofPath, "utf8")), signals);
  out[name] = { ...c, move, proofPath, proof: sui.proof, vk: sui.vk };
}

const { main, other_lock: other } = out;
if (main.parts.fee !== FEE.feeMin) throw new Error("the main case does not charge the flat fee");
if (main.parts.rest <= 0n) throw new Error("the main case leaves the borrower nothing");
if (main.move.nLock === other.move.nLock) throw new Error("two locks share a nullifier");
for (const c of Object.values(out)) {
  if (c.move.termsOld !== main.move.termsOld || c.move.collNote !== main.move.collNote)
    throw new Error("the cases do not share the old terms and the collateral note");
  if (c.move.reqCommit !== main.move.reqCommit || c.move.feeCommit !== main.move.feeCommit)
    throw new Error("the cases do not share the request and the fee commit");
}
// What refi.move rebuilds from the main proof's arguments with one bound value changed: none verifies.
const bump = (xs, i) => xs.map((x, j) => (j === i ? x + 1n : x));
const tampers = {
  root: { root: main.move.root + 1n },
  "n-lock": { nLock: main.move.nLock + 1n },
  "n-lock-of-the-other-offer": { nLock: other.move.nLock },
  "n-dummy": { nDummy: main.move.nDummy + 1n },
  request: { reqCommit: main.move.reqCommit + 1n },
  "round-0-field": { field: C.H([DOM.ROUND, KIT.loanKey, 0n]) },
  "round-2-field": { field: C.H([DOM.ROUND, KIT.loanKey, 2n]) },
  "now-s": { nowS: main.move.nowS + 1n },
  "fee-commit": { feeCommit: main.move.feeCommit + 1n },
  "cfg-version": { cfgVersion: 1n },
  "relayer-fee": { relayerFee: 1n },
  "ext-loan": { ext: extOf({ loan: KIT.poolL }) },
  "ext-pool": { ext: extOf({ poolL: KIT.loan }) },
  "ext-round-0": { ext: extOf({ round: 0 }) },
  "ext-round-2": { ext: extOf({ round: 2 }) },
  "ext-relayer": { ext: extOf({ relayer: RELAYER }) },
  "ext-kind-13": { ext: extOf({ kind: 13n }) },
  "ext-encs-swapped": { ext: extOf({ encs: [KIT.encs[2], KIT.encs[1], KIT.encs[0], KIT.encs[3]] }) },
  "ext-two-encs": { ext: extOf({ encs: KIT.encs.slice(0, 2) }) },
  "ext-keeper-old": { ext: extOf({ extra: hex(KIT.keeperOld) }) },
  "ext-no-extra": { ext: extOf({ extra: new Uint8Array() }) },
  terms: { terms: main.move.terms + 1n },
  "borrower-note": { borrowerNote: main.move.borrowerNote + 1n },
  "fee-note": { feeNote: main.move.feeNote + 1n },
  "payoff-note": { payoffNote: main.move.payoffNote + 1n },
  pad: { pad: main.move.pad + 1n },
  ...Object.fromEntries([0, 1, 2, 3].map((i) => [`d${i}`, { d: bump(main.move.d, i) }])),
  ...Object.fromEntries([0, 1, 2].map((i) => [`eph${i}`, { eph: bump(main.move.eph, i) }])),
  ...Object.fromEntries([0, 1].map((i) => [`eph-p${i}`, { ephP: bump(main.move.ephP, i) }])),
  "terms-old": { termsOld: main.move.termsOld + 1n },
  "coll-note": { collNote: main.move.collNote + 1n },
  ...Object.fromEntries(
    ["p-claim", "expo", "c-dec", "l-dec", "ltv-bps"].map((n, i) => [n, { price: bump(main.move.price, i) }]),
  ),
};
for (const [name, m] of Object.entries(tampers)) {
  if (verifies(`main-${name}`, main.proofPath, movePublics({ ...main.move, ...m })))
    throw new Error(`main with another ${name}: verifies`);
}
console.error(`${Object.keys(tampers).length} bound values: the main proof holds only for its own`);
console.error(`constraints ${JSON.stringify(built.counts)}`);

const vkHex = main.vk;
const vkHash = Buffer.from(blake2b(Buffer.from(vkHex, "hex"), { dkLen: 32 })).toString("hex");
const vkModule = [
  "/// GENERATED by `circuits/v3/loan_refi/gen-move-fixtures.mjs`. Do not edit.",
  `/// Kind ${KIND} is Z1 LoanRefiSettle, r1cs sha256 ${r1csHash}.`,
  "module essey_v3::loan_refi_vk;",
  "",
  "use sui::groth16;",
  "",
  `const KIND_LOAN_REFI: u8 = ${KIND};`,
  "",
  `// ${BANNER}`,
  `const VK_LOAN_REFI: vector<u8> = x"${vkHex}";`,
  "/// blake2b256 of `VK_LOAN_REFI`.",
  `const VK_LOAN_REFI_HASH: vector<u8> = x"${vkHash}";`,
  "",
  "public fun kind(): u8 { KIND_LOAN_REFI }",
  "",
  "public fun vk_hash(): vector<u8> { VK_LOAN_REFI_HASH }",
  "",
  "public(package) fun verify(publics: vector<u8>, proof: vector<u8>): bool {",
  "    let vk = VK_LOAN_REFI;",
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
  "public fun vk(): vector<u8> { VK_LOAN_REFI }",
];

const u256s = (xs) => `vector[${xs.join(", ")}]`;
const caseLines = (name, note) => {
  const c = out[name];
  const [, , , hCtx, hOut, hDel, hOld] = c.publics;
  return [
    "",
    `/// ${note}`,
    `public fun ${name}_proof(): vector<u8> { x"${c.proof}" }`,
    `public fun ${name}_n_lock(): u256 { ${c.move.nLock} }`,
    `public fun ${name}_n_dummy(): u256 { ${c.move.nDummy} }`,
    `public fun ${name}_terms_commit(): u256 { ${c.move.terms} }`,
    `public fun ${name}_borrower_note(): u256 { ${c.move.borrowerNote} }`,
    `public fun ${name}_fee_note(): u256 { ${c.move.feeNote} }`,
    `public fun ${name}_payoff_note(): u256 { ${c.move.payoffNote} }`,
    `public fun ${name}_pad(): u256 { ${c.move.pad} }`,
    `public fun ${name}_d(): vector<u256> { ${u256s(c.move.d)} }`,
    `public fun ${name}_eph(): vector<u256> { ${u256s(c.move.eph)} }`,
    `public fun ${name}_eph_p(): vector<u256> { ${u256s(c.move.ephP)} }`,
    `public fun ${name}_ext(): u256 { ${c.move.ext} }`,
    `public fun ${name}_h_ctx(): u256 { ${hCtx} }`,
    `public fun ${name}_h_out(): u256 { ${hOut} }`,
    `public fun ${name}_h_del(): u256 { ${hDel} }`,
    `public fun ${name}_h_old(): u256 { ${hOld} }`,
  ];
};
const fixtures = [
  "/// GENERATED by `circuits/v3/loan_refi/gen-move-fixtures.mjs`. Do not edit.",
  `/// Real Z1 LoanRefiSettle proofs under the TEST-ONLY kind ${KIND} key in \`loan_refi_vk\`. ${BANNER}`,
  "/// Round 1: two offer locks of principal 1_000_000 in one pool tree; posted rate 1000 bps; the payoff of",
  "/// 600_000 to the old lender; flat fee 50_000 (bps 1, min = max = 50_000, version 2).",
  "/// Every value here comes from `ref.mjs` and `crypto.mjs`, not from Move.",
  "#[test_only]",
  "module essey_v3::loan_refi_fixtures;",
  "",
  `public fun kit_loan(): address { @${KIT.loan} }`,
  `public fun kit_pool_l(): address { @${KIT.poolL} }`,
  `public fun loan_key(): u256 { ${KIT.loanKey} }`,
  `public fun fee_commit(): u256 { ${main.move.feeCommit} }`,
  `public fun cfg_version(): u64 { ${main.move.cfgVersion} }`,
  `public fun req_commit(): u256 { ${main.move.reqCommit} }`,
  `public fun coll_note(): u256 { ${main.move.collNote} }`,
  `public fun terms_old(): u256 { ${main.move.termsOld} }`,
  `public fun p_claim(): u64 { ${PRICE.pClaim} }`,
  `public fun expo(): u64 { ${PRICE.expo} }`,
  `public fun price_digest(): u256 { ${main.parts.priceDigest} }`,
  `public fun now_ms(): u64 { ${KIT.closeMs} }`,
  `public fun last_now_ms(): u64 { ${KIT.lastMs} }`,
  `public fun late_now_ms(): u64 { ${KIT.lateMs} }`,
  `public fun keeper_new_hash(): vector<u8> { x"${KIT.keeperNew}" }`,
  `public fun keeper_old_hash(): vector<u8> { x"${KIT.keeperOld}" }`,
  `public fun tree_leaves(): vector<u256> { ${u256s(leaves)} }`,
  `public fun root(): u256 { ${tree.root} }`,
  ...caseLines("main", "Lock at leaf 0. Keeper ciphertext hash keeper_new_hash in the ext."),
  ...caseLines("other_lock", "The second offer's lock at leaf 1."),
  ...caseLines("old_ct", "As main, with keeper_old_hash in the ext and another dummy seed."),
  ...caseLines("last", "As main, at the last ms of the settle window."),
  ...caseLines("late", "As main, for a round that closes two days later."),
];
writeFileSync(join(REPO, "move/v3/loan/sources/loan_refi_vk.move"), `${vkModule.join("\n")}\n`);
writeFileSync(join(REPO, "move/v3/loan/tests/loan_refi_fixtures.move"), `${fixtures.join("\n")}\n`);
console.error(`vk blake2b256 ${vkHash}`);
process.exit(0);
