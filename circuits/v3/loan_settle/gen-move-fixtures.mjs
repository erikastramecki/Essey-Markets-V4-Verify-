// Writes move/v3/loan/sources/loan_settle_vk.move (the kind 13 key) and
// move/v3/loan/tests/loan_settle_fixtures.move (real Z1 LoanSettle proofs for settle_tests.move).
//   ESSEY_V3_MANIFEST_KEY_DIR=/srv/essey/keys/testnet-dev node circuits/v3/loan_settle/gen-move-fixtures.mjs
// The manifest key is only read. Only the verifying key and proofs are written.

import { blake2b } from "@noble/hashes/blake2.js";
import { createHash } from "node:crypto";
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { DOM, loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { toSuiBytes } from "../../../scripts/v3/spikes/to-sui.mjs";
import { snarkjs } from "../joinsplit/harness.mjs";
import { NO_ADDRESS, RELAYER } from "../joinsplit/ref.mjs";
import { manifestKey, manifestKeyDir } from "../manifest-key.mjs";
import { loanExt } from "../ref/lext.mjs";
import { BUILD, CIR, REPO, compile, ser, verifyProof } from "../test/kit.mjs";
import { KIND, OUTPUTS, lockField, loanSettleCase, loanSettleRow, offerOf, treeOf } from "./ref.mjs";

const KEY_DIR = manifestKeyDir([]);
if (!KEY_DIR) throw new Error("set ESSEY_V3_MANIFEST_KEY_DIR to the TEST-ONLY manifest key directory");

const BANNER = "TESTNET-DEV single-party. NOT A CEREMONY. NOT FOR VALUE.";
// What move/v3/loan/tests/z1_proof_tests.move `settle_world` leaves; `the_generators_kit_values_are_the_kits`
// pins each value. keeperNew and keeperOld hash the keeper ciphertext collateral_tests.move builds for key 0x1234
// at versions 1 and 0.
const KIT = {
  loan: "0x8fac4aefdc1ae21c00f745605297041e0f39667844068e3757d587c8039d1e3f",
  poolL: "0xdba72804cc9504a82bbaa13ed4a83a0e2c6219d7e45125cf57fd10cbab957a97",
  loanKey: 0x1234n,
  encs: [0x11, 0x22, 0x33, 0x44].map((b) => new Uint8Array(128).fill(b)),
  keeperNew: "22382a08b3ba89f72523000c643b7becac2692b9ba52f62796410027c2d990d4",
  keeperOld: "85569a7c6659085a1383f1e8f38ae89c0fd4af47a87d3b5d08b2ab403e226940",
  closeMs: 1_794_000_300_000n,
  lastMs: 1_794_086_700_000n,
};
// The loan's flat fee config (Z1 D2: bps 1, min = max = F), version 2.
const FEE = { bps: 1n, feeMin: 50_000n, feeMax: 50_000n, cfg: 2n };
// entry_kit's market: TCOLL 8 decimals, TLOAN 6, ltv 7_000 bps; the reading has exponent 8.
const PRICE = { cDec: 8n, lDec: 6n, expo: 8n, ltv: 7_000n, pClaim: 200_000_000n, collAmt: 5_000_000_000n };
const UNLOCK_S = KIT.lastMs / 1000n + 15n;
const OFFERS = {
  main: { lenderSk: 300n, encScalar: 400n, ns: 500n, unlockS: UNLOCK_S },
  other: { lenderSk: 301n, encScalar: 401n, ns: 501n, unlockS: UNLOCK_S },
};

const hex = (h) => Uint8Array.from(Buffer.from(h, "hex"));
// essey_v3::rows::loan_ext as settle.move calls it (freeze D17): round 0, relayer @0x0, the four encs,
// extra blake2b256(keeper_ct).
const extOf = (o = {}) =>
  loanExt({
    kind: KIND,
    loan: KIT.loan,
    poolL: KIT.poolL,
    round: 0,
    relayer: NO_ADDRESS,
    encs: KIT.encs,
    extra: hex(KIT.keeperNew),
    ...o,
  });
const nowS = (ms) => ms / 1000n;
const BASE = { loanKey: KIT.loanKey, now: nowS(KIT.closeMs), ...FEE, ...PRICE, extHash: extOf() };
const CASES = {
  main: { offer: OFFERS.main },
  other_lock: { offer: OFFERS.other, eph: 5n, dummySeed: 125n, padPk0: 130n, padPk1: 131n },
  old_ct: { offer: OFFERS.main, extHash: extOf({ extra: hex(KIT.keeperOld) }), eph: 6n, dummySeed: 126n },
  last: { offer: OFFERS.main, now: nowS(KIT.lastMs), eph: 7n, dummySeed: 127n },
};

const C = await loadCrypto();
// Both offer locks sit in one tree, as two lenders' transfers would leave them; the Move test inserts these
// four leaves into its pool and settles against the root.
const field = lockField(C, KIT.loanKey);
const locks = Object.values(OFFERS).map((o) => offerOf(C, field, 1_000_000n, o).lock);
const leaves = [...locks, C.H([KIT.loanKey, 100n]), C.H([KIT.loanKey, 101n])];
const tree = treeOf(C, leaves);
const inTree = (c) => {
  const index = leaves.indexOf(c.parts.lock);
  if (index < 0) throw new Error("the case's lock is not one of the tree's leaves");
  const input = { ...c.input, lockIndex: BigInt(index), lockPath: tree.pathOf(index), root: tree.root };
  const row = loanSettleRow(C, input);
  return { ...c, input, row, publics: OUTPUTS.map((k) => row[k]) };
};

const built = compile(join(CIR, "loan_settle/loan_settle.circom"), join(BUILD, "z1-loan-settle"));
const { zkey, vkeyPath } = manifestKey("loan_settle", built, KEY_DIR);
const r1csHash = createHash("sha256").update(readFileSync(built.r1cs)).digest("hex");
const vk = JSON.parse(readFileSync(vkeyPath, "utf8"));
if (vk.nPublic !== OUTPUTS.length) throw new Error(`LoanSettle key has ${vk.nPublic} public inputs`);

const same = (a, b) => JSON.stringify(ser(a)) === JSON.stringify(ser(b));
const verifies = (name, proofPath, signals) => {
  const path = join(built.dir, `move-${name}-try.json`);
  writeFileSync(path, JSON.stringify(ser(signals)));
  return verifyProof(vkeyPath, path, proofPath);
};

// Every value settle.move folds (freeze D17), as it holds them: the pool root, the call's nullifiers and
// leaves, the loan's request, field and fee snapshot, the clock, the ext and the price row.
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
    price: [c.input.pClaim, c.input.expo, c.input.c_dec, c.input.l_dec, c.input.ltv_bps],
    terms: p.termsCommit,
    principalNote: p.principalNote,
    feeNote: p.feeNote,
    pad0: p.pad0,
    pad1: p.pad1,
    d: [p.E[0], p.E[1], p.ct1, p.ct2],
    eph: [p.feeE[0], p.feeE[1], p.feeCt],
  };
}
function movePublics(m) {
  const price = C.H([DOM.PRICE, ...m.price]);
  return [
    m.root,
    m.nLock,
    m.nDummy,
    C.H([DOM.A2, m.reqCommit, m.field, m.nowS, m.feeCommit, m.cfgVersion, m.ext, m.relayerFee, price]),
    C.H([DOM.A2O, m.terms, m.principalNote, m.feeNote, m.pad0, m.pad1]),
    C.H([DOM.A2D, ...m.d, ...m.eph]),
  ];
}

const out = {};
for (const [name, over] of Object.entries(CASES)) {
  const c = inTree(loanSettleCase(C, { ...BASE, ...over }));
  if (!c.parts.ltvHolds) throw new Error(`${name}: the debt is over the LTV line`);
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
if (main.move.nLock === other.move.nLock) throw new Error("two locks share a nullifier");
if (main.move.nDummy === out.old_ct.move.nDummy) throw new Error("two cases share a dummy nullifier");
// What settle.move rebuilds from the main proof's arguments with one bound value changed: none verifies.
const bump = (xs, i) => xs.map((x, j) => (j === i ? x + 1n : x));
const tampers = {
  root: { root: main.move.root + 1n },
  "n-lock": { nLock: main.move.nLock + 1n },
  "n-lock-of-the-other-offer": { nLock: other.move.nLock },
  "n-dummy": { nDummy: main.move.nDummy + 1n },
  request: { reqCommit: main.move.reqCommit + 1n },
  "round-1-field": { field: C.H([DOM.ROUND, KIT.loanKey, 1n]) },
  "now-s": { nowS: main.move.nowS + 1n },
  "fee-commit": { feeCommit: main.move.feeCommit + 1n },
  "cfg-version": { cfgVersion: 1n },
  "relayer-fee": { relayerFee: 1n },
  "ext-loan": { ext: extOf({ loan: KIT.poolL }) },
  "ext-pool": { ext: extOf({ poolL: KIT.loan }) },
  "ext-round-1": { ext: extOf({ round: 1 }) },
  "ext-relayer": { ext: extOf({ relayer: RELAYER }) },
  "ext-kind-15": { ext: extOf({ kind: 15n }) },
  "ext-encs-swapped": { ext: extOf({ encs: [KIT.encs[1], KIT.encs[0], KIT.encs[2], KIT.encs[3]] }) },
  "ext-two-encs": { ext: extOf({ encs: KIT.encs.slice(0, 2) }) },
  "ext-keeper-old": { ext: extOf({ extra: hex(KIT.keeperOld) }) },
  "ext-no-extra": { ext: extOf({ extra: new Uint8Array() }) },
  ...Object.fromEntries(
    ["p-claim", "expo", "c-dec", "l-dec", "ltv-bps"].map((n, i) => [n, { price: bump(main.move.price, i) }]),
  ),
  terms: { terms: main.move.terms + 1n },
  "principal-note": { principalNote: main.move.principalNote + 1n },
  "fee-note": { feeNote: main.move.feeNote + 1n },
  pad0: { pad0: main.move.pad0 + 1n },
  "pads-swapped": { pad0: main.move.pad1, pad1: main.move.pad0 },
  ...Object.fromEntries([0, 1, 2, 3].map((i) => [`d${i}`, { d: bump(main.move.d, i) }])),
  ...Object.fromEntries([0, 1, 2].map((i) => [`eph${i}`, { eph: bump(main.move.eph, i) }])),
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
  "/// GENERATED by `circuits/v3/loan_settle/gen-move-fixtures.mjs`. Do not edit.",
  `/// Kind ${KIND} is Z1 LoanSettle, r1cs sha256 ${r1csHash}.`,
  "module essey_v3::loan_settle_vk;",
  "",
  "use sui::groth16;",
  "",
  `const KIND_LOAN_SETTLE: u8 = ${KIND};`,
  "",
  `// ${BANNER}`,
  `const VK_LOAN_SETTLE: vector<u8> = x"${vkHex}";`,
  "/// blake2b256 of `VK_LOAN_SETTLE`.",
  `const VK_LOAN_SETTLE_HASH: vector<u8> = x"${vkHash}";`,
  "",
  "public fun kind(): u8 { KIND_LOAN_SETTLE }",
  "",
  "public fun vk_hash(): vector<u8> { VK_LOAN_SETTLE_HASH }",
  "",
  "public(package) fun verify(publics: vector<u8>, proof: vector<u8>): bool {",
  "    let vk = VK_LOAN_SETTLE;",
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
  "public fun vk(): vector<u8> { VK_LOAN_SETTLE }",
];

const u256s = (xs) => `vector[${xs.join(", ")}]`;
const caseLines = (name, note) => {
  const c = out[name];
  const [, , , hCtx, hOut, hDel] = c.publics;
  return [
    "",
    `/// ${note}`,
    `public fun ${name}_proof(): vector<u8> { x"${c.proof}" }`,
    `public fun ${name}_n_lock(): u256 { ${c.move.nLock} }`,
    `public fun ${name}_n_dummy(): u256 { ${c.move.nDummy} }`,
    `public fun ${name}_terms_commit(): u256 { ${c.move.terms} }`,
    `public fun ${name}_principal_note(): u256 { ${c.move.principalNote} }`,
    `public fun ${name}_fee_note(): u256 { ${c.move.feeNote} }`,
    `public fun ${name}_pad0(): u256 { ${c.move.pad0} }`,
    `public fun ${name}_pad1(): u256 { ${c.move.pad1} }`,
    `public fun ${name}_d(): vector<u256> { ${u256s(c.move.d)} }`,
    `public fun ${name}_eph(): vector<u256> { ${u256s(c.move.eph)} }`,
    `public fun ${name}_ext(): u256 { ${c.move.ext} }`,
    `public fun ${name}_h_ctx(): u256 { ${hCtx} }`,
    `public fun ${name}_h_out(): u256 { ${hOut} }`,
    `public fun ${name}_h_del(): u256 { ${hDel} }`,
  ];
};
const fixtures = [
  "/// GENERATED by `circuits/v3/loan_settle/gen-move-fixtures.mjs`. Do not edit.",
  `/// Real Z1 LoanSettle proofs under the TEST-ONLY kind ${KIND} key in \`loan_settle_vk\`. ${BANNER}`,
  "/// Two offer locks of principal 1_000_000 in one pool tree; posted rate 1000 bps; flat fee 50_000",
  "/// (bps 1, min = max = 50_000, version 2).",
  "/// Every value here comes from `ref.mjs` and `crypto.mjs`, not from Move.",
  "#[test_only]",
  "module essey_v3::loan_settle_fixtures;",
  "",
  `public fun kit_loan(): address { @${KIT.loan} }`,
  `public fun kit_pool_l(): address { @${KIT.poolL} }`,
  `public fun loan_key(): u256 { ${KIT.loanKey} }`,
  `public fun fee_commit(): u256 { ${main.move.feeCommit} }`,
  `public fun cfg_version(): u64 { ${main.move.cfgVersion} }`,
  `public fun req_commit(): u256 { ${main.move.reqCommit} }`,
  `public fun coll_note(): u256 { ${main.parts.collNote} }`,
  `public fun p_claim(): u64 { ${PRICE.pClaim} }`,
  `public fun expo(): u64 { ${PRICE.expo} }`,
  `public fun price_digest(): u256 { ${main.parts.priceDigest} }`,
  `public fun now_ms(): u64 { ${KIT.closeMs} }`,
  `public fun last_now_ms(): u64 { ${KIT.lastMs} }`,
  `public fun keeper_new_hash(): vector<u8> { x"${KIT.keeperNew}" }`,
  `public fun keeper_old_hash(): vector<u8> { x"${KIT.keeperOld}" }`,
  `public fun tree_leaves(): vector<u256> { ${u256s(leaves)} }`,
  `public fun root(): u256 { ${tree.root} }`,
  ...caseLines("main", "Lock at leaf 0. Keeper ciphertext hash keeper_new_hash in the ext."),
  ...caseLines("other_lock", "The second offer's lock at leaf 1."),
  ...caseLines("old_ct", "As main, with keeper_old_hash in the ext and another dummy seed."),
  ...caseLines("last", "As main, at the last ms of the settle window."),
];
writeFileSync(join(REPO, "move/v3/loan/sources/loan_settle_vk.move"), `${vkModule.join("\n")}\n`);
writeFileSync(join(REPO, "move/v3/loan/tests/loan_settle_fixtures.move"), `${fixtures.join("\n")}\n`);
console.error(`vk blake2b256 ${vkHash}`);
process.exit(0);
