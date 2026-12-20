// Writes move/v3/pool/tests/js4_fixtures.move: a TEST-ONLY JS4 key and three real proofs.
//   JS4_KEY_DIR=/srv/essey/keys/js4-testonly node circuits/v3/joinsplit/gen-move-fixtures.mjs
//   ESSEY_V3_MANIFEST_KEY_DIR=<key directory of ceremony-keys.ts> instead: that key, never written.
// The zkey stays in JS4_KEY_DIR, outside the repo. Only the verifying key and proofs are written,
// to a temp file renamed onto the fixture after the last check. Nothing goes to stdout.

import { createHash } from "node:crypto";
import { readFileSync, renameSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { toSuiBytes } from "../../../scripts/v3/spikes/to-sui.mjs";
import { devKeyIsStale, makeDevKey, manifestKey, manifestKeyDir } from "../manifest-key.mjs";
import { BUILD, CIR, REPO, compile, ensurePtau, ser, verifyProof } from "../test/kit.mjs";
import { snarkjs } from "./harness.mjs";
import { js4Cases } from "./ref.mjs";

const MANIFEST_DIR = manifestKeyDir(["JS4_KEY_DIR"]);
const KEY_DIR = MANIFEST_DIR ?? process.env.JS4_KEY_DIR;
if (!KEY_DIR) throw new Error("set JS4_KEY_DIR to a directory outside the repo");
if (KEY_DIR.startsWith(REPO)) throw new Error("JS4_KEY_DIR is inside the repo");

const CASES = {
  fee0: "withdraw_bps100",
  fee7: "withdraw_relayer_fee",
  fee7_witness0: "withdraw_relayer_fee_witness0",
};
const SHARED = ["in_notes", "eph_x", "eph_y", "fee_ct", "fee_commit", "amount", "recipient"];

const built = compile(join(CIR, "joinsplit/js4.circom"), join(BUILD, "a07-js4"));
const zkey = join(KEY_DIR, "js4_final.zkey");
const vkeyPath = MANIFEST_DIR
  ? manifestKey("js4", built, MANIFEST_DIR).vkeyPath
  : join(KEY_DIR, "verification_key.json");
const r1csHash = createHash("sha256").update(readFileSync(built.r1cs)).digest("hex");

// A key belongs to one r1cs. A changed circuit gets a new key, never a reused one.
if (!MANIFEST_DIR && devKeyIsStale(KEY_DIR, "js4", r1csHash)) {
  const key = { r1cs: built.r1cs, r1csHash, ptau: await ensurePtau(16), vkeyPath, label: "js4-testonly" };
  makeDevKey(KEY_DIR, "js4", key, snarkjs);
  console.error(`new TEST-ONLY JS4 key for r1cs ${r1csHash}`);
}
const vk = JSON.parse(readFileSync(vkeyPath, "utf8"));
if (vk.nPublic !== 5) throw new Error(`JS4 key has ${vk.nPublic} public inputs`);

const C = await loadCrypto();
const cases = js4Cases(C);
const same = (a, b) => JSON.stringify(ser(a)) === JSON.stringify(ser(b));
const verifies = (name, proofPath, signals) => {
  const path = join(built.dir, `move-${name}-try.json`);
  writeFileSync(path, JSON.stringify(ser(signals)));
  return verifyProof(vkeyPath, path, proofPath);
};

const out = {};
for (const [name, caseName] of Object.entries(CASES)) {
  const c = cases[caseName];
  const inputPath = join(built.dir, `move-${name}-input.json`);
  const proofPath = join(built.dir, `move-${name}-proof.json`);
  const publicPath = join(built.dir, `move-${name}-public.json`);
  writeFileSync(inputPath, JSON.stringify(ser(c.input)));
  snarkjs(["groth16", "fullprove", inputPath, built.wasm, zkey, proofPath, publicPath]);
  const signals = JSON.parse(readFileSync(publicPath, "utf8"));
  if (!same(signals, c.publics)) throw new Error(`${name}: public signals`);
  if (!verifies(name, proofPath, c.publics)) throw new Error(`${name}: proof does not verify`);
  const sui = toSuiBytes(vk, JSON.parse(readFileSync(proofPath, "utf8")), signals);
  out[name] = { c, proofPath, proof: sui.proof, vk: sui.vk };
}

const ref = out.fee0.c;
for (const { c } of Object.values(out)) {
  for (const k of SHARED) if (!same(c.move[k], ref.move[k])) throw new Error(`cases differ in ${k}`);
  if (!same(c.publics.slice(0, 3), ref.publics.slice(0, 3)))
    throw new Error("cases differ in root, n0 or n1");
}

// What pool.move derives for the fee-0 witness when it pays 7 is the honest fee-7 hCtx.
const cheat = out.fee7_witness0;
const moveSees = [...cheat.c.publics.slice(0, 4), out.fee7.c.publics[4]];
if (verifies("cheat-as-move", cheat.proofPath, moveSees))
  throw new Error("the fee-0 witness verifies against a payout of 7");
console.error("fee7_witness0: valid for its own hCtx, rejected for the hCtx of a payout of 7");
console.error(`constraints ${JSON.stringify(built.counts)}`);

const m = ref.move;
const u256s = (xs) => `vector[${xs.join(", ")}]`;
const lines = [
  "/// GENERATED on the burst server by `circuits/v3/joinsplit/gen-move-fixtures.mjs`.",
  "/// TEST-ONLY single-party dev key for the real JS4 circuit (kind 10). NOT A CEREMONY. NOT FOR VALUE.",
  `/// r1cs sha256 ${r1csHash}. The zkey is outside the repo.`,
  "/// Arkworks-compressed bytes, the layout `sui::groth16` reads. Every case withdraws `amount` to",
  "/// harness FRESH from the two `in_notes` at leaves 0 and 1, protocol fee 100 bps.",
  "#[test_only]",
  "module privacy_v3::js4_fixtures;",
  "",
  `public fun vk(): vector<u8> { x"${out.fee0.vk}" }`,
  `public fun fee_commit(): u256 { ${m.fee_commit} }`,
  `public fun in_notes(): vector<u256> { ${u256s(m.in_notes)} }`,
  `public fun root(): u256 { ${ref.publics[0]} }`,
  `public fun n0(): u256 { ${ref.publics[1]} }`,
  `public fun n1(): u256 { ${ref.publics[2]} }`,
  `public fun eph_x(): u256 { ${m.eph_x} }`,
  `public fun eph_y(): u256 { ${m.eph_y} }`,
  `public fun fee_ct(): u256 { ${m.fee_ct} }`,
  `public fun amount(): u64 { ${m.amount} }`,
  "",
  "/// Relayer fee 0 in the witness and in ext, relayer @0x0.",
  `public fun fee0_proof(): vector<u8> { x"${out.fee0.proof}" }`,
  `public fun fee0_outs(): vector<u256> { ${u256s(out.fee0.c.move.outs)} }`,
  "",
  "/// Relayer fee 7 in the witness and in ext, relayer harness RELAYER.",
  `public fun fee7_proof(): vector<u8> { x"${out.fee7.proof}" }`,
  `public fun fee7_outs(): vector<u256> { ${u256s(out.fee7.c.move.outs)} }`,
  "",
  "/// Relayer fee 0 in the witness (out1 keeps the 7), ext made for fee 7 and harness RELAYER.",
  `public fun fee7_witness0_proof(): vector<u8> { x"${cheat.proof}" }`,
  `public fun fee7_witness0_outs(): vector<u256> { ${u256s(cheat.c.move.outs)} }`,
];
const FIXTURE = join(REPO, "move/v3/pool/tests/js4_fixtures.move");
writeFileSync(`${FIXTURE}.tmp`, `${lines.join("\n")}\n`);
renameSync(`${FIXTURE}.tmp`, FIXTURE);
console.error(`wrote ${FIXTURE}`);
process.exit(0);
