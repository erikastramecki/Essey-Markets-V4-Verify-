// Writes move/v3/loan/sources/loan_offer_vk.move (the kind 12 key) and
// move/v3/loan/tests/loan_offer_fixtures.move (real LoanOffer proofs for offer_tests.move).
//   ESSEY_V3_MANIFEST_KEY_DIR=/srv/essey/keys/testnet-dev node circuits/v3/loan_offer/gen-move-fixtures.mjs
// The manifest key is only read. Only the verifying key and proofs are written.

import { blake2b } from "@noble/hashes/blake2.js";
import { readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { commitmentOf, feeBundle, loadCrypto, nullifierOf } from "../../../scripts/v3/spikes/crypto.mjs";
import { toSuiBytes } from "../../../scripts/v3/spikes/to-sui.mjs";
import { snarkjs } from "../joinsplit/harness.mjs";
import { NO_ADDRESS, RELAYER, ZERO_LEAF } from "../joinsplit/ref.mjs";
import { manifestKey, manifestKeyDir } from "../manifest-key.mjs";
import { loanExt } from "../ref/lext.mjs";
import { BUILD, CIR, REPO, compile, ser, verifyProof } from "../test/kit.mjs";
import {
  LEVELS,
  PUBLIC_ORDER,
  VERIFIER_KIND as KIND,
  loanLockField,
  loanOfferCase,
  loanOfferCtx,
} from "./ref.mjs";

const KEY_DIR = manifestKeyDir([]);
if (!KEY_DIR) throw new Error("set ESSEY_V3_MANIFEST_KEY_DIR to the TEST-ONLY manifest key directory");

const BANNER = "TESTNET-DEV single-party. NOT A CEREMONY. NOT FOR VALUE.";
// What move/v3/loan/tests/offer_tests.move `bidding` leaves: `the_generator_s_kit_values_are_the_kit_s`.
const KIT = {
  loan: "0x9a0e57f118b817d7f60599157cad12d788a8562ee5dd1b098b7c25b25bd83f56",
  poolL: "0xdba72804cc9504a82bbaa13ed4a83a0e2c6219d7e45125cf57fd10cbab957a97",
  otherLoan: "0x0b",
  loanKey: 0x1234n,
  encs: [0x11, 0x33].map((b) => new Uint8Array(128).fill(b)),
};
const OTHER_ENC = new Uint8Array(128).fill(0x22);
const FEE = { bps: 37n, feeMin: 1n, feeMax: 50_000n };
const REQ = {
  principal: 950_000n,
  max_rate_bps: 1000n,
  term_ms: 86_400_000n,
  borrowerSk: 40n,
  collNote0: 41n,
  salt_req: 42n,
  loanKey: KIT.loanKey,
};
// Three input pairs, deposited in this order by offer_tests `begin`, each worth FUNDED.
const PAIRS = [
  [
    { amount: 700_000n, sk: 19n, blind: 20n },
    { amount: 400_000n, sk: 21n, blind: 22n },
  ],
  [
    { amount: 600_000n, sk: 23n, blind: 24n },
    { amount: 500_000n, sk: 25n, blind: 26n },
  ],
  [
    { amount: 800_000n, sk: 27n, blind: 28n },
    { amount: 300_000n, sk: 29n, blind: 30n },
  ],
];
const FUNDED = 1_100_000n;
if (!PAIRS.every(([a, b]) => a.amount + b.amount === FUNDED)) throw new Error("a pair is not FUNDED");

const C = await loadCrypto();

// The Move tree after the three deposits: privacy_v3::merkle_tree with its zero leaf.
const leaves = PAIRS.flat().map((n) => commitmentOf(C, n.amount, n.sk, n.blind));
const zeros = [ZERO_LEAF];
for (let k = 1; k <= LEVELS; k++) zeros.push(C.H([zeros[k - 1], zeros[k - 1]]));
const layers = [leaves];
for (let k = 0; k < LEVELS; k++) {
  const below = layers[k];
  const up = [];
  for (let i = 0; i < below.length; i += 2) up.push(C.H([below[i], below[i + 1] ?? zeros[k]]));
  layers.push(up);
}
const ROOT = layers[LEVELS][0];
const pathOf = (index) => layers.slice(0, LEVELS).map((layer, k) => layer[(index >> k) ^ 1] ?? zeros[k]);

function spendPair(p) {
  const [i0, i1] = [2 * p, 2 * p + 1];
  return {
    root: ROOT,
    n0: nullifierOf(C, leaves[i0], PAIRS[p][0].sk, BigInt(i0)),
    n1: nullifierOf(C, leaves[i1], PAIRS[p][1].sk, BigInt(i1)),
    inPathIndices: [BigInt(i0), BigInt(i1)],
    inPathElements: [pathOf(i0), pathOf(i1)],
  };
}

const le = (v, n) => {
  const out = new Uint8Array(n);
  let x = BigInt(v);
  for (let i = 0; i < n; i++) {
    out[i] = Number(x & 0xffn);
    x >>= 8n;
  }
  return out;
};
const bcsVec = (b) => (b.length < 0x80 ? [b.length, ...b] : [(b.length & 0x7f) | 0x80, b.length >> 7, ...b]);
const blake = (b) => blake2b(Uint8Array.from(b), { dkLen: 32 });

const servers = [
  ...readFileSync(join(REPO, "move/v3/config/sources/seal_servers.move"), "utf8").matchAll(
    /^const KS_\w+: address = @0x([0-9a-f]{64});$/gm,
  ),
].map((m) => [...Buffer.from(m[1], "hex")]);
if (servers.length !== 3) throw new Error("seal_servers.move: expected three key servers");

// loan::offer_key_id: blake2b256(b"ess3/offer" ‖ bcs(loan_key) ‖ bcs(round) ‖ bcs(seq)).
const offerKeyId = (round, seq) =>
  blake([...Buffer.from("ess3/offer", "ascii"), ...le(KIT.loanKey, 32), ...le(round, 8), ...le(seq, 8)]);

// The bytes offer_slash_tests.move `sealed_for` builds, which `loan::pin_offer` accepts for offer `seq` of
// `round` spent with `n0`: a Seal EncryptedObject of the loan package's original testnet id, the pinned set at threshold 2,
// a 208-byte blob and aad = bcs(n0). The layout of lock_bid/gen-move-fixtures.mjs `sealedFor`.
const sealedFor = (round, seq, n0) =>
  Uint8Array.from([
    0,
    ...Buffer.from("7e4f13b2be7d6b09bb8d31168e1885c9292a824694ffa6dbd8bf2a2c8a1eb713", "hex"),
    ...bcsVec([...offerKeyId(round, seq)]),
    3,
    ...servers.flatMap((s, i) => [...s, i + 1]),
    2,
    0,
    0xc0,
    ...new Array(95).fill(0),
    3,
    ...new Array(96).fill(7),
    ...new Array(32).fill(8),
    1,
    ...bcsVec(new Array(208).fill(5)),
    1,
    ...bcsVec([...le(n0, 32)]),
    ...new Array(32).fill(9),
  ]);
const OTHER_SEALED = new Uint8Array(1024).fill(7);

// essey_v3::rows::loan_ext as offer.move calls it: kind 12, the open round, the actual relayer and
// extra = blake2b256(sealed) (0068 §6 0073-1, amends 0033 Q1).
const extOf = ({ sealed = SEALED.main, ...o } = {}) =>
  loanExt({
    kind: KIND,
    loan: KIT.loan,
    poolL: KIT.poolL,
    round: 0,
    relayer: NO_ADDRESS,
    encs: KIT.encs,
    extra: blake2b(sealed, { dkLen: 32 }),
    ...o,
  });

const LENDER = { lenderSk: 44n, ns: 45n, b: 46n, rate_bps: 500n, salt: 47n };
// `seat` is the [round, seq] offer_tests.move offers the case into; its sealed is pinned there.
const ROUND1 = { pair: 1, round: 1n, ext: { round: 1 }, salt: 51n, eph: 8n };
const CASES = {
  main: { pair: 0, eph: 4n, seat: [0, 0] },
  dup: { pair: 1, rate_bps: 600n, salt: 48n, eph: 5n, seat: [0, 1] },
  same_ns: { pair: 2, b: 99n, rate_bps: 700n, salt: 49n, eph: 6n, seat: [0, 1] },
  fee7: { pair: 0, relayer_fee: 7n, ext: { relayer: RELAYER }, salt: 50n, eph: 7n, seat: [0, 0] },
  round1: { ...ROUND1, seat: [1, 0] },
  other_kind: { pair: 0, ext: { kind: 13 }, eph: 9n, seat: [0, 0] },
  other_loan: { pair: 0, ext: { loan: KIT.otherLoan }, eph: 10n, seat: [0, 0] },
  round1_ext: { pair: 0, ext: { round: 1 }, eph: 11n, seat: [0, 0] },
  main_at_15: { pair: 0, eph: 4n, seat: [0, 15] },
  main_in_r1: { pair: 0, eph: 4n, seat: [1, 0] },
  round1_in_r0: { ...ROUND1, seat: [0, 0] },
};
// A case's sealed offer is pinned to its seat and its n0, so cases that share both share it.
const SEALED = Object.fromEntries(
  Object.entries(CASES).map(([name, { pair, seat }]) => [name, sealedFor(...seat, spendPair(pair).n0)]),
);

function offerCase(name, { pair, seat: _seat, ext = {}, ...over }) {
  const [a, b] = PAIRS[pair];
  const extHash = extOf({ ...ext, sealed: SEALED[name] });
  const v = { ...REQ, ...FEE, ...LENDER, relayer_fee: 0n, round: 0n, extHash, ...over };
  const fee = feeBundle(C, { base: 0n, bps: v.bps, feeMin: v.feeMin, feeMax: v.feeMax, eph: v.eph });
  const cAmt = a.amount + b.amount - v.principal - fee.fee - v.relayer_fee;
  const c = loanOfferCase(C, {
    ...v,
    in0: a.amount,
    sk0: a.sk,
    blind0: a.blind,
    in1: b.amount,
    sk1: b.sk,
    blind1: b.blind,
    cAmt,
  });
  const js = spendPair(pair);
  return {
    ...c,
    input: { ...c.input, ...js },
    js,
    publics: [...c.publics.slice(0, 4), js.root, js.n0, js.n1],
  };
}

const built = compile(join(CIR, "loan_offer/loan_offer.circom"), join(BUILD, "refi-loan-offer"));
const { zkey, vkeyPath } = manifestKey("loan_offer", built, KEY_DIR);
const vk = JSON.parse(readFileSync(vkeyPath, "utf8"));
if (vk.nPublic !== PUBLIC_ORDER.length) throw new Error(`LoanOffer key has ${vk.nPublic} public inputs`);

const same = (a, b) => JSON.stringify(ser(a)) === JSON.stringify(ser(b));
const verifies = (name, proofPath, signals) => {
  const path = join(built.dir, `move-${name}-try.json`);
  writeFileSync(path, JSON.stringify(ser(signals)));
  return verifyProof(vkeyPath, path, proofPath);
};

const out = {};
for (const [name, spec] of Object.entries(CASES)) {
  const c = offerCase(name, spec);
  const inputPath = join(built.dir, `move-${name}-input.json`);
  const proofPath = join(built.dir, `move-${name}-proof.json`);
  const publicPath = join(built.dir, `move-${name}-public.json`);
  writeFileSync(inputPath, JSON.stringify(ser(c.input)));
  snarkjs(["groth16", "fullprove", inputPath, built.wasm, zkey, proofPath, publicPath]);
  const signals = JSON.parse(readFileSync(publicPath, "utf8"));
  if (!same(signals, c.publics)) throw new Error(`${name}: public signals`);
  if (!verifies(name, proofPath, c.publics)) throw new Error(`${name}: proof does not verify`);
  const sui = toSuiBytes(vk, JSON.parse(readFileSync(proofPath, "utf8")), signals);
  out[name] = { ...c, proofPath, proof: sui.proof, vk: sui.vk };
}

const { main, dup, same_ns: sameNs, fee7, round1, other_kind: otherKind } = out;
if (dup.row.lock !== main.row.lock) throw new Error("dup does not repeat the main lock");
if (dup.js.n0 === main.js.n0) throw new Error("dup spends the main notes");
if (sameNs.row.lock === main.row.lock || sameNs.v.ns !== main.v.ns)
  throw new Error("same_ns is not same ns, other b");
if (round1.row.lock === main.row.lock) throw new Error("the round 1 lock equals round 0's");

// What offer.move rebuilds from the main proof with one bound value changed: none verifies.
const moveSees = (c, m = {}, p = {}) => {
  const row = { ...c.row, ...p };
  const ctx = loanOfferCtx(C, { ...c.move, ...m }, m.relayer_fee ?? c.move.relayer_fee);
  return [row.lock, row.change, row.fee_note, ctx, p.root ?? c.js.root, p.n0 ?? c.js.n0, p.n1 ?? c.js.n1];
};
const other = (x) => x + 1n;
const tampers = [
  ["req_commit", { req_commit: other(main.move.req_commit) }],
  ["lock_field", { lock_field: loanLockField(C, KIT.loanKey, 1n) }],
  ["offer_commit", { offer_commit: other(main.move.offer_commit) }],
  ["fee_commit", { fee_commit: other(main.move.fee_commit) }],
  ["eph_x", { eph_x: other(main.move.eph_x) }],
  ["eph_y", { eph_y: other(main.move.eph_y) }],
  ["fee_ct", { fee_ct: other(main.move.fee_ct) }],
  ["relayer_fee", { relayer_fee: 7n }],
  ["ext kind", { ext_hash: extOf({ kind: 13 }) }],
  ["ext loan", { ext_hash: extOf({ loan: KIT.otherLoan }) }],
  ["ext pool", { ext_hash: extOf({ poolL: KIT.loan }) }],
  ["ext round", { ext_hash: extOf({ round: 1 }) }],
  ["ext relayer", { ext_hash: extOf({ relayer: RELAYER }) }],
  ["ext enc_change", { ext_hash: extOf({ encs: [OTHER_ENC, KIT.encs[1]] }) }],
  ["ext enc_fee", { ext_hash: extOf({ encs: [KIT.encs[0], OTHER_ENC] }) }],
  ["ext sealed", { ext_hash: extOf({ sealed: OTHER_SEALED }) }],
  ["ext sealed of dup", { ext_hash: extOf({ sealed: SEALED.dup }) }],
  ["ext no extra (0033 Q1)", { ext_hash: extOf({ extra: new Uint8Array() }) }],
];
const publicTampers = ["lock", "change", "fee_note"].map((k) => [k, { [k]: other(main.row[k]) }]);
publicTampers.push(...["root", "n0", "n1"].map((k) => [k, { [k]: other(main.js[k]) }]));
let bound = 0;
for (const [name, m] of tampers) {
  if (verifies(`main-${name}`, main.proofPath, moveSees(main, m))) throw new Error(`main, ${name}: verifies`);
  bound++;
}
for (const [name, p] of publicTampers) {
  if (verifies(`main-${name}`, main.proofPath, moveSees(main, {}, p)))
    throw new Error(`main, ${name}: verifies`);
  bound++;
}
for (const [name, c, m] of [
  ["fee7-unpaid", fee7, { relayer_fee: 0n }],
  ["fee7-direct", fee7, { ext_hash: extOf({ sealed: SEALED.fee7 }) }],
  [
    "round1-in-round-0",
    round1,
    { lock_field: main.move.lock_field, ext_hash: extOf({ sealed: SEALED.round1 }) },
  ],
  ["other-kind-as-12", otherKind, { ext_hash: extOf({ sealed: SEALED.other_kind }) }],
  ["other-loan-as-kit", out.other_loan, { ext_hash: extOf({ sealed: SEALED.other_loan }) }],
  ["round1-ext-in-round-0", out.round1_ext, { ext_hash: extOf({ sealed: SEALED.round1_ext }) }],
  [
    "main-in-round-1",
    out.main_in_r1,
    {
      lock_field: loanLockField(C, KIT.loanKey, 1n),
      ext_hash: extOf({ round: 1, sealed: SEALED.main_in_r1 }),
    },
  ],
  [
    "round1-in-round-0-pinned",
    out.round1_in_r0,
    { lock_field: main.move.lock_field, ext_hash: extOf({ sealed: SEALED.round1_in_r0 }) },
  ],
  ["dup-with-main-sealed", dup, { ext_hash: extOf() }],
  ["same-ns-with-main-sealed", sameNs, { ext_hash: extOf() }],
]) {
  if (verifies(name, c.proofPath, moveSees(c, m))) throw new Error(`${name}: verifies`);
}
console.error(`${bound} bound values: the main proof holds only for its own`);
console.error(`constraints ${JSON.stringify(built.counts)}`);

const vkHex = main.vk;
const vkHash = Buffer.from(blake2b(Buffer.from(vkHex, "hex"), { dkLen: 32 })).toString("hex");
const vkModule = [
  "/// GENERATED on the burst server by `circuits/v3/loan_offer/gen-move-fixtures.mjs`. Do not edit.",
  `/// Kind ${KIND} is LoanOffer, the manifest key: blake2b256 equals its row's vkBytesBlake2b256.`,
  "module essey_v3::loan_offer_vk;",
  "",
  "use sui::groth16;",
  "",
  `const KIND_LOAN_OFFER: u8 = ${KIND};`,
  "",
  `// ${BANNER}`,
  `const VK_LOAN_OFFER: vector<u8> = x"${vkHex}";`,
  "/// blake2b256 of `VK_LOAN_OFFER`.",
  `const VK_LOAN_OFFER_HASH: vector<u8> = x"${vkHash}";`,
  "",
  "public fun kind(): u8 { KIND_LOAN_OFFER }",
  "",
  "public fun vk_hash(): vector<u8> { VK_LOAN_OFFER_HASH }",
  "",
  "public(package) fun verify(publics: vector<u8>, proof: vector<u8>): bool {",
  "    let vk = VK_LOAN_OFFER;",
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
  "public fun vk(): vector<u8> { VK_LOAN_OFFER }",
];

const u256s = (xs) => `vector[${xs.join(", ")}]`;
const hex = (bytes) => Buffer.from(bytes).toString("hex");
const caseLines = (name, note) => {
  const c = out[name];
  return [
    "",
    `/// ${note}`,
    `public fun ${name}_proof(): vector<u8> { x"${c.proof}" }`,
    `public fun ${name}_n0(): u256 { ${c.js.n0} }`,
    `public fun ${name}_n1(): u256 { ${c.js.n1} }`,
    `public fun ${name}_lock(): u256 { ${c.row.lock} }`,
    `public fun ${name}_change(): u256 { ${c.row.change} }`,
    `public fun ${name}_fee_note(): u256 { ${c.row.fee_note} }`,
    `public fun ${name}_eph(): vector<u256> { ${u256s([c.move.eph_x, c.move.eph_y, c.move.fee_ct])} }`,
    `public fun ${name}_commit(): u256 { ${c.move.offer_commit} }`,
    `public fun ${name}_sealed(): vector<u8> { x"${hex(SEALED[name])}" }`,
    `public fun ${name}_ext(): u256 { ${c.move.ext_hash} }`,
    `public fun ${name}_h_ctx(): u256 { ${c.row.hCtx} }`,
  ];
};
const fixtures = [
  "/// GENERATED on the burst server by `circuits/v3/loan_offer/gen-move-fixtures.mjs`. Do not edit.",
  `/// Real LoanOffer proofs under the TEST-ONLY kind ${KIND} key in \`loan_offer_vk\`. ${BANNER}`,
  `/// Three input pairs of ${FUNDED} each lock principal ${REQ.principal}. The offer fee base is 0`,
  `/// (A §6.3), so the loan fee config (37 bps, min 1, max 50_000) charges ${main.fee.fee}.`,
  "/// Every value here comes from `ref.mjs` and `crypto.mjs`, not from Move.",
  "#[test_only]",
  "module essey_v3::loan_offer_fixtures;",
  "",
  `public fun kit_loan(): address { @${KIT.loan} }`,
  `public fun kit_pool_l(): address { @${KIT.poolL} }`,
  `public fun other_loan_id(): address { @${KIT.otherLoan} }`,
  `public fun loan_key(): u256 { ${KIT.loanKey} }`,
  `public fun fee_commit(): u256 { ${main.move.fee_commit} }`,
  `public fun req_commit(): u256 { ${main.move.req_commit} }`,
  `public fun in_notes(): vector<u256> { ${u256s(leaves)} }`,
  `public fun funded(): u64 { ${FUNDED} }`,
  `public fun root(): u256 { ${ROOT} }`,
  ...caseLines("main", "Pair 0, round 0, relayer @0x0, relayer fee 0."),
  ...caseLines("dup", "Pair 1, the main lender key, ns and b: the main lock again."),
  ...caseLines("same_ns", "Pair 2, the main lender key and ns, another b."),
  ...caseLines("fee7", "Pair 0, relayer 0xe1a7 bound in extHash, a relayer fee of 7 taken from the change."),
  ...caseLines("round1", "Pair 1, refi round 1: its lock field and ext."),
  ...caseLines("other_kind", "Pair 0, the ext under kind 13 in place of 12."),
  ...caseLines("other_loan", "Pair 0, the ext of loan `other_loan_id()`."),
  ...caseLines("round1_ext", "Pair 0, round 0's lock field with the ext of round 1."),
  ...caseLines("main_at_15", "The main witness, its sealed pinned to slot 15 of round 0."),
  ...caseLines("main_in_r1", "The main witness, its sealed pinned to slot 0 of refi round 1."),
  ...caseLines("round1_in_r0", "The round1 witness, its sealed pinned to slot 0 of round 0."),
];
writeFileSync(join(REPO, "move/v3/loan/sources/loan_offer_vk.move"), `${vkModule.join("\n")}\n`);
writeFileSync(join(REPO, "move/v3/loan/tests/loan_offer_fixtures.move"), `${fixtures.join("\n")}\n`);
console.error(`vk blake2b256 ${vkHash}`);
process.exit(0);
