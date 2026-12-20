// Writes move/v3/sale/sources/sale_vk.move (kinds 2 and 4) and move/v3/sale/tests/sale_fixtures.move:
// real SaleSettle(20) and ItemClaim proofs for one sale room whose bids are Lock5 leaves of one pool tree.
//   SALE_SETTLE_KEY_DIR=/srv/essey/keys/sale-settle-z1-testonly ITEM_CLAIM_KEY_DIR=/srv/essey/keys/item-claim-testonly \
//     node circuits/v3/sale_settle/gen-move-fixtures.mjs
//   ESSEY_V3_MANIFEST_KEY_DIR=<directory holding the manifest's sale_settle_final.zkey and item_claim_final.zkey>
//     instead: those two keys, each checked against its manifest row, never written.
// Kind 3 (Reclaim) is the loan package's alone (coordinator ruling Q2): sale_vk.move no longer carries it.
// The zkeys stay in the key directories, outside the repo. Only verifying keys and proofs are written.

import { blake2b } from "@noble/hashes/blake2.js";
import { createHash } from "node:crypto";
import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { DOM, R, loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { toSuiBytes, vkToSuiBytes } from "../../../scripts/v3/spikes/to-sui.mjs";
import { snarkjs } from "../joinsplit/harness.mjs";
import { devKeyIsStale, makeDevKey, manifestKey, manifestKeyDir } from "../manifest-key.mjs";
import { ENCS, NOW_S, encDigest, encHash, poolTree } from "../reclaim/reclaim-ref.mjs";
import { itemClaim } from "../ref/item-claim.mjs";
import { BUILD, CIR, REPO, compile, ensurePtau, ser, verifyProof } from "../test/kit.mjs";
import {
  FLAT,
  NO_RELAYER,
  OUTPUTS,
  PUBLICS,
  RELAYER,
  SALE_KEY,
  addrField,
  bidLock,
  postedCommit,
  saleInput,
  saleModel,
  sellerCommit,
} from "./ref.mjs";

const MANIFEST_DIR = manifestKeyDir(["SALE_SETTLE_KEY_DIR", "ITEM_CLAIM_KEY_DIR"]);
const SETTLE_KEY_DIR = MANIFEST_DIR ?? process.env.SALE_SETTLE_KEY_DIR;
const ITEM_KEY_DIR = MANIFEST_DIR ?? process.env.ITEM_CLAIM_KEY_DIR;
for (const [name, dir] of Object.entries(
  MANIFEST_DIR ? {} : { SALE_SETTLE_KEY_DIR: SETTLE_KEY_DIR, ITEM_CLAIM_KEY_DIR: ITEM_KEY_DIR },
)) {
  if (!dir) throw new Error(`set ${name} to a directory outside the repo`);
  if (dir.startsWith(REPO)) throw new Error(`${name} is inside the repo`);
  if (dir.includes("testnet-dev")) throw new Error(`${name} names the testnet-dev keys`);
}

const BANNER = "TESTNET-DEV single-party. NOT A CEREMONY. NOT FOR VALUE.";
const PRICE = 250n;
const POST_SALT = 98n;
// Bid i: sk 2000 + i, ns 3000 + i, b 4000 + i. Bid 0 does not cover the price; bids 1 and 2 do.
const BIDS = [150n, 300n, 260n].map((amount, i) => ({
  sk: 2000n + BigInt(i),
  ns: 3000n + BigInt(i),
  b: 4000n + BigInt(i),
  amount,
  unlockS: NOW_S + 900n,
}));
const OTHER_ENCS = ENCS.map((e) => e.map((byte) => byte ^ 0x44));
if (encDigest(ENCS) < R) throw new Error("pick ENCS whose digest is at least r, so mod r is exercised");

const sha256 = (file) => createHash("sha256").update(readFileSync(file)).digest("hex");
const same = (a, b) => JSON.stringify(ser(a)) === JSON.stringify(ser(b));
const blake = (hex) => Buffer.from(blake2b(Buffer.from(hex, "hex"), { dkLen: 32 })).toString("hex");

const settle = compile(join(CIR, "sale_settle/sale_settle.circom"), join(BUILD, "z1-sale-settle"));
const claim = compile(join(CIR, "item_claim/item_claim.circom"), join(BUILD, "c11-item-claim"));
const KEYS = {
  settle: {
    name: "sale_settle",
    built: settle,
    dir: SETTLE_KEY_DIR,
    label: "sale-settle-testonly",
    nPublic: 5,
  },
  claim: { name: "item_claim", built: claim, dir: ITEM_KEY_DIR, label: "item-claim-testonly", nPublic: 3 },
};
// Z1 keyed only the changed circuits. ItemClaim kept its R1 key, so with no item_claim zkey beside the Z1 keys its
// R1 proofs are carried from the committed fixtures and checked against the manifest row, never re-proved.
const CARRY_CLAIMS = Boolean(MANIFEST_DIR) && !existsSync(join(MANIFEST_DIR, "item_claim_final.zkey"));
const carried = CARRY_CLAIMS ? carriedClaims() : {};
function carriedClaims() {
  const row = JSON.parse(readFileSync(join(CIR, "manifest.testnet-dev.json"), "utf8")).circuits.item_claim;
  if (sha256(claim.r1cs) !== row.r1csSha256)
    throw new Error("item_claim compiles to another r1cs than its row");
  const vkFile = join(CIR, row.vkFile);
  if (sha256(vkFile) !== row.vkSha256) throw new Error(`${row.vkFile} is not the item_claim row's key`);
  const text = readFileSync(join(REPO, "move/v3/sale/tests/sale_fixtures.move"), "utf8");
  const found = text.matchAll(/^public fun (item_\w+)_proof\(\): vector<u8> \{ x"([0-9a-f]+)" \}$/gm);
  const proofs = Object.fromEntries([...found].map(([, name, hex]) => [name, hex]));
  return { vkFile, vkHash: row.vkBytesBlake2b256, proofs };
}
for (const key of Object.values(KEYS)) {
  key.r1cs = sha256(key.built.r1cs);
  key.zkey = join(key.dir, `${key.name}_final.zkey`);
  const carry = CARRY_CLAIMS && key === KEYS.claim;
  key.carry = carry;
  key.vkeyPath = carry
    ? carried.vkFile
    : MANIFEST_DIR
      ? manifestKey(key.name, key.built, MANIFEST_DIR).vkeyPath
      : join(key.dir, "verification_key.json");
  // A key belongs to one r1cs. A changed circuit gets a new key, never a reused one.
  if (!MANIFEST_DIR && devKeyIsStale(key.dir, key.name, key.r1cs)) {
    const ptau = await ensurePtau(16);
    const spec = { r1cs: key.built.r1cs, r1csHash: key.r1cs, ptau, vkeyPath: key.vkeyPath, label: key.label };
    makeDevKey(key.dir, key.name, spec, snarkjs);
    console.error(`new TEST-ONLY ${key.name} key for r1cs ${key.r1cs}`);
  }
  key.vk = JSON.parse(readFileSync(key.vkeyPath, "utf8"));
  if (key.vk.nPublic !== key.nPublic) throw new Error(`${key.name} key has ${key.vk.nPublic} public inputs`);
}

function verifies(key, name, proofPath, signals) {
  const path = join(key.built.dir, `move-${name}-try.json`);
  writeFileSync(path, JSON.stringify(ser(signals)));
  return verifyProof(key.vkeyPath, path, proofPath);
}

// A proof is reused when its input file is unchanged, so a job cut short resumes.
function prove(key, name, input, publics) {
  if (key.carry) return carriedProof(key, name);
  const at = (kind) => join(key.built.dir, `move-${name}-${kind}.json`);
  const text = JSON.stringify(ser(input));
  const cached =
    existsSync(at("proof")) && existsSync(at("input")) && readFileSync(at("input"), "utf8") === text;
  if (!cached) {
    writeFileSync(at("input"), text);
    snarkjs(["groth16", "fullprove", at("input"), key.built.wasm, key.zkey, at("proof"), at("public")]);
  }
  const signals = JSON.parse(readFileSync(at("public"), "utf8"));
  if (!same(signals, publics)) throw new Error(`${name}: public signals differ from the reference`);
  if (!verifies(key, name, at("proof"), publics)) throw new Error(`${name}: proof does not verify`);
  const sui = toSuiBytes(key.vk, JSON.parse(readFileSync(at("proof"), "utf8")), signals);
  return { proofPath: at("proof"), proof: sui.proof, vk: sui.vk };
}

function carriedProof(key, name) {
  const proof = carried.proofs[name];
  if (!proof) throw new Error(`${name}: no carried ItemClaim proof in the committed fixtures`);
  const vk = Buffer.from(vkToSuiBytes(key.vk)).toString("hex");
  if (blake(vk) !== carried.vkHash) throw new Error("the carried ItemClaim key is not the manifest row's");
  return { proofPath: null, proof, vk };
}

const C = await loadCrypto();
const leaves = BIDS.map((bid) => bidLock(C, SALE_KEY, bid).lock);
const tree = poolTree(C, leaves);

const SETTLES = {
  winner: { bid: 1, relayer: NO_RELAYER, eph: 4n },
  winner_other_encs: { bid: 1, relayer: NO_RELAYER, eph: 4n, encs: OTHER_ENCS },
  relayer_e1a7: { bid: 1, relayer: RELAYER, eph: 4n },
  second_bid: { bid: 2, relayer: NO_RELAYER, eph: 5n },
};
const S = {};
for (const [name, spec] of Object.entries(SETTLES)) {
  const input = saleInput(C, {
    ...FLAT,
    dummySeed: 800n + spec.eph,
    padPk: 900n + spec.eph,
    price: PRICE,
    postSalt: POST_SALT,
    bid: BIDS[spec.bid],
    index: spec.bid,
    others: leaves,
    relayer: spec.relayer,
    eph: spec.eph,
    encs: spec.encs,
  });
  if (input.root !== tree.root) throw new Error(`${name}: not the fixture tree's root`);
  const m = saleModel(C, input);
  if (!m.ok) throw new Error(`${name}: ${m.error}`);
  const publics = PUBLICS.map((p) => m.row[p]);
  S[name] = { input, m, publics, ...prove(KEYS.settle, name, input, publics) };
}
const W = S.winner;
if (saleModel(C, saleInput(C, { ...FLAT, price: PRICE, bid: BIDS[0], index: 0, others: leaves })).ok)
  throw new Error("bid 0 must not cover the price");
// What finish rebuilds for the room is the 0x0 row. A proof made for 0xe1a7 must not pass as it.
if (S.relayer_e1a7.m.row.hCtx === W.m.row.hCtx) throw new Error("relayer_e1a7: hCtx does not move");
if (verifies(KEYS.settle, "e1a7-as-0x0", S.relayer_e1a7.proofPath, W.publics))
  throw new Error("a proof made for relayer 0xe1a7 verifies against the 0x0 hCtx");
const other = S.winner_other_encs;
if (!same([...other.publics.slice(0, 3), other.publics[4]], [...W.publics.slice(0, 3), W.publics[4]]))
  throw new Error("winner_other_encs differs from winner beyond hCtx");
if (verifies(KEYS.settle, "other-encs-as-winner", other.proofPath, W.publics))
  throw new Error("a settlement proved for other ciphertexts verifies against the hCtx of ENCS");

// The addresses sale_room_tests.move hands `vault::claim`. Recipient and relayer differ, so a swap shows.
const RECIPIENT = "0x17e3";
const OTHER_RECIPIENT = "0x17e4";
const claimKey = (bid) => ({ claimSk: bid.sk, claimSalt: C.H([DOM.ISALT, bid.ns]) });
const winnerKey = claimKey(BIDS[1]);
const CLAIMS = {
  item_winner: winnerKey,
  item_other_recipient: { ...winnerKey, recipient: OTHER_RECIPIENT },
  item_other_relayer: { ...winnerKey, relayer: NO_RELAYER },
  item_other_room: { ...winnerKey, roomField: SALE_KEY + 1n },
  item_loser0: claimKey(BIDS[0]),
  item_seller: { claimSk: 95n, claimSalt: C.H([DOM.ISALT, 96n]) },
};
const Ic = {};
for (const [name, spec] of Object.entries(CLAIMS)) {
  const { recipient = RECIPIENT, relayer = RELAYER, roomField = SALE_KEY, ...key } = spec;
  const input = { ...key, roomField, recipientField: addrField(recipient), relayerField: addrField(relayer) };
  const row = await itemClaim(input);
  const publics = [row.itemClaimC, row.Ni, row.hCtx];
  Ic[name] = { row, publics, ...prove(KEYS.claim, name, input, publics) };
}
if (Ic.item_winner.row.itemClaimC !== W.m.out.itemClaimC)
  throw new Error("item_winner: not the claim SaleSettle publishes");
for (const name of ["item_other_recipient", "item_other_relayer", "item_other_room", "item_loser0"])
  if (
    !KEYS.claim.carry &&
    verifies(KEYS.claim, `${name}-as-winner`, Ic[name].proofPath, Ic.item_winner.publics)
  )
    throw new Error(`${name} verifies against the winner's public inputs`);
// expire sets the seller's fallback claim (sale_room.move:449 at a9f61c602): Poseidon3(DOM_ITEM, sellerPk, Poseidon2(DOM_ISALT, s)).
const sellerItemFallback = C.H([DOM.ITEM, W.input.sellerPk, C.H([DOM.ISALT, W.input.sellerSecret])]);
if (Ic.item_seller.row.itemClaimC !== sellerItemFallback || W.input.sellerSecret !== 96n)
  throw new Error("item_seller: not the seller's fallback claim");

const vkSettle = W.vk;
const vkClaim = Ic.item_winner.vk;
console.error(`constraints settle ${JSON.stringify(settle.counts)} claim ${JSON.stringify(claim.counts)}`);

const vkModule = [
  "/// GENERATED by `circuits/v3/sale_settle/gen-move-fixtures.mjs`. Do not edit.",
  "/// Verifying keys the sale package checks proofs against, as compile-time constants (E-19).",
  `/// Kind 2 is SaleSettle(20), r1cs sha256 ${KEYS.settle.r1cs}.`,
  `/// Kind 4 is ItemClaim, r1cs sha256 ${KEYS.claim.r1cs}.`,
  "module essey_v3_sale::sale_vk;",
  "",
  "use sui::groth16;",
  "",
  "const KIND_SALE_SETTLE: u8 = 2;",
  "const KIND_ITEM_CLAIM: u8 = 4;",
  "",
  `// ${BANNER}`,
  `const VK_SALE_SETTLE: vector<u8> = x"${vkSettle}";`,
  "/// blake2b256 of `VK_SALE_SETTLE`.",
  `const VK_SALE_SETTLE_HASH: vector<u8> = x"${blake(vkSettle)}";`,
  `// ${BANNER}`,
  `const VK_ITEM_CLAIM: vector<u8> = x"${vkClaim}";`,
  "/// blake2b256 of `VK_ITEM_CLAIM`.",
  `const VK_ITEM_CLAIM_HASH: vector<u8> = x"${blake(vkClaim)}";`,
  "",
  "public fun kind_sale_settle(): u8 { KIND_SALE_SETTLE }",
  "",
  "public fun kind_item_claim(): u8 { KIND_ITEM_CLAIM }",
  "",
  "public fun sale_settle_vk_hash(): vector<u8> { VK_SALE_SETTLE_HASH }",
  "",
  "public fun item_claim_vk_hash(): vector<u8> { VK_ITEM_CLAIM_HASH }",
  "",
  "public(package) fun verify_sale_settle(publics: vector<u8>, proof: vector<u8>): bool {",
  "    verify(VK_SALE_SETTLE, publics, proof)",
  "}",
  "",
  "public(package) fun verify_item_claim(publics: vector<u8>, proof: vector<u8>): bool {",
  "    verify(VK_ITEM_CLAIM, publics, proof)",
  "}",
  "",
  "fun verify(vk: vector<u8>, publics: vector<u8>, proof: vector<u8>): bool {",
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
  "public fun sale_settle_vk(): vector<u8> { VK_SALE_SETTLE }",
  "",
  "#[test_only]",
  "public fun item_claim_vk(): vector<u8> { VK_ITEM_CLAIM }",
];

const u256s = (xs) => `vector[${xs.join(", ")}]`;
const settleLines = (name, note) => {
  const { m, proof, publics } = S[name];
  return [
    "",
    `/// ${note}`,
    `public fun ${name}_proof(): vector<u8> { x"${proof}" }`,
    `public fun ${name}_n_lock(): u256 { ${m.row.nLock} }`,
    `public fun ${name}_n_dummy(): u256 { ${m.row.nDummy} }`,
    "/// seller_out, fee_out, change, pad: the leaves `room_apply` inserts, in order.",
    `public fun ${name}_leaves(): vector<u256> { ${u256s(m.leaves)} }`,
    `public fun ${name}_item_claim(): u256 { ${m.out.itemClaimC} }`,
    `public fun ${name}_eph(): vector<u256> { ${u256s([m.out.ephX, m.out.ephY, m.out.feeCt])} }`,
    `/// ${OUTPUTS.join(", ")}: the hOut fold.`,
    `public fun ${name}_outs(): vector<u256> { ${u256s(OUTPUTS.map((k) => m.out[k]))} }`,
    `/// ${PUBLICS.join(", ")}.`,
    `public fun ${name}_publics(): vector<u256> { ${u256s(publics)} }`,
  ];
};
const claimLines = (name, note) => [
  "",
  `/// ${note}`,
  `public fun ${name}_proof(): vector<u8> { x"${Ic[name].proof}" }`,
  `public fun ${name}_n(): u256 { ${Ic[name].row.Ni} }`,
];

const fixtures = [
  "/// GENERATED by `circuits/v3/sale_settle/gen-move-fixtures.mjs`. Do not edit.",
  `/// Real SaleSettle(20) and ItemClaim proofs under the keys in \`sale_vk\`. ${BANNER}`,
  `/// One room, sale_key ${SALE_KEY}, posted price ${PRICE}, flat fee F = ${FLAT.feeMin} (bps 1, min = max = F).`,
  "/// Bids (deposits) 150, 300, 260 are Lock5 leaves 0, 1, 2 of one pool tree. Every value comes from the",
  "/// circuits' `ref.mjs` files and `crypto.mjs`, not from Move.",
  "#[test_only]",
  "module essey_v3_sale::sale_fixtures;",
  "",
  `public fun sale_key(): u256 { ${SALE_KEY} }`,
  `public fun price(): u64 { ${PRICE} }`,
  `public fun posted_commit(): u256 { ${postedCommit(C, PRICE, POST_SALT)} }`,
  `public fun fee_commit(): u256 { ${W.input.fee_commit} }`,
  `public fun seller_commit(): u256 { ${sellerCommit(C, W.input.sellerPk, W.input.sellerSecret)} }`,
  `public fun seller_item_fallback(): u256 { ${sellerItemFallback} }`,
  `public fun tree_leaves(): vector<u256> { ${u256s(leaves)} }`,
  `public fun root(): u256 { ${tree.root} }`,
  `public fun relayer_field(): u256 { ${addrField(RELAYER)} }`,
  `public fun no_relayer_field(): u256 { ${addrField(NO_RELAYER)} }`,
  "/// `keccak256(bcs(encs)) mod r` for the four 128-byte ciphertexts 0x11, 0x22, 0x33, 0x44.",
  `public fun enc_hash(): u256 { ${encHash(ENCS)} }`,
  "/// The same for the four ciphertexts with every byte xor 0x44.",
  `public fun other_enc_hash(): u256 { ${encHash(OTHER_ENCS)} }`,
  ...settleLines("winner", "Bid 1 (300), relayer @0x0: seller 225, treasury 25, buyer change 50."),
  ...settleLines(
    "winner_other_encs",
    "The winner settlement proved for the other ciphertexts: finish must refuse it.",
  ),
  ...settleLines(
    "relayer_e1a7",
    "The same settlement proved with relayer 0xe1a7 in hCtx: finish must refuse it.",
  ),
  ...settleLines(
    "second_bid",
    "Bid 2 (260), relayer @0x0: buyer change 10. Its lock nullifier differs from the winner's.",
  ),
  "",
  "/// ItemClaim proofs: recipient 0x17e3 and relayer 0xe1a7 through `addr_field`, roomField the sale_key.",
  `public fun item_recipient(): address { @${RECIPIENT} }`,
  `public fun item_other_recipient(): address { @${OTHER_RECIPIENT} }`,
  ...claimLines("item_winner", "Bid 1's key: opens the winner settlement's item claim."),
  ...claimLines("item_other_recipient", "Bid 1's key, proved for recipient 0x17e4."),
  ...claimLines("item_other_relayer", "Bid 1's key, proved for relayer 0x0."),
  ...claimLines("item_other_room", "Bid 1's key, proved for sale_key + 1: another Ni and hCtx."),
  ...claimLines("item_loser0", "Bid 0's key: a commitment the vault never holds."),
  ...claimLines("item_seller", "The seller's key: opens `seller_item_fallback`, the claim expire sets."),
];
writeFileSync(join(REPO, "move/v3/sale/sources/sale_vk.move"), `${vkModule.join("\n")}\n`);
writeFileSync(join(REPO, "move/v3/sale/tests/sale_fixtures.move"), `${fixtures.join("\n")}\n`);
console.error(`vk blake2b256 settle ${blake(vkSettle)} claim ${blake(vkClaim)}`);
process.exit(0);
