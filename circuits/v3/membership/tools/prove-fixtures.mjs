import { spawnSync } from "node:child_process";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { manifestKey, manifestKeyDir } from "../../manifest-key.mjs";
import { BUILD, compile } from "../../test/kit.mjs";
import {
  EXPIRY,
  ISSUER_KEY,
  KEEPER_ROOM,
  LOAN_KEY,
  N0,
  NULL_SECRET,
  R,
  SENDER,
  loanRoom,
  membershipInput,
  n0Hex,
} from "./common.mjs";

const here = path.dirname(fileURLToPath(import.meta.url));
const root = path.resolve(here, "..");
const snarkjs = path.resolve(here, "../../node_modules/snarkjs/cli.js");
const MANIFEST_DIR = manifestKeyDir(["B08_ZKEY"]);
const fresh = MANIFEST_DIR && compile(path.join(root, "membership.circom"), path.join(BUILD, "b08-manifest"));
const keyed = MANIFEST_DIR && manifestKey("membership", fresh, MANIFEST_DIR);
const wasm = fresh ? fresh.wasm : path.join(root, "build/membership_js/membership.wasm");
const zkey = keyed ? keyed.zkey : process.env.B08_ZKEY;
const vkeyPath = keyed ? keyed.vkeyPath : path.join(root, "verification_key.json");
const outDir = path.join(root, "build/proofs");
if (!zkey) throw new Error("B08_ZKEY must point at the TEST-ONLY zkey (not committed)");
mkdirSync(outDir, { recursive: true });

const Q = 21888242871839275222246405745257275088696311157297823662689037894645226208583n;
const le = (x, n) => {
  const o = new Uint8Array(n);
  for (let i = 0; i < n; i++) o[i] = Number((x >> BigInt(8 * i)) & 0xffn);
  return o;
};
const g1 = ([x, y]) => {
  const b = le(BigInt(x), 32);
  if (BigInt(y) > Q - BigInt(y)) b[31] |= 0x80;
  return b;
};
const g2 = ([[x0, x1], [y0, y1]]) => {
  const b = new Uint8Array([...le(BigInt(x0), 32), ...le(BigInt(x1), 32)]);
  const [c0, c1] = [BigInt(y0), BigInt(y1)];
  const [n0, n1] = [(Q - c0) % Q, (Q - c1) % Q];
  if (c1 > n1 || (c1 === n1 && c0 > n0)) b[63] |= 0x80;
  return b;
};
const hex = (u8) => Buffer.from(u8).toString("hex");

const blake2b256 = (bytes) => {
  const r = spawnSync(
    "python3",
    [
      "-c",
      "import hashlib,sys; print(hashlib.blake2b(bytes.fromhex(sys.argv[1]), digest_size=32).hexdigest())",
      hex(bytes),
    ],
    { encoding: "utf8" },
  );
  if (r.status !== 0) throw new Error(r.stderr);
  return "0x" + r.stdout.trim();
};

// membership.move seal_listing and seal_bid: blake2b256(prefix || room || bcs(seq) || viewer).
const SEAL_BID_SEQ = 3n;
const SEAL_VIEWER = "0x" + "5e".repeat(32);
const addrBytes = (a) => Buffer.from(a.replace(/^0x/, ""), "hex");
const sealList = (room) =>
  blake2b256(Buffer.concat([Buffer.from("essey-v3/seal/list"), addrBytes(room), addrBytes(SEAL_VIEWER)]));
const sealBid = (room, seq) =>
  blake2b256(
    Buffer.concat([Buffer.from("essey-v3/seal/bid"), addrBytes(room), le(seq, 8), addrBytes(SEAL_VIEWER)]),
  );
// membership.move seal_offer: blake2b256(prefix || room || bcs(round) || bcs(seq) || viewer).
const sealOffer = (room, round, seq) =>
  blake2b256(
    Buffer.concat([
      Buffer.from("essey-v3/seal/offer"),
      addrBytes(room),
      le(round, 8),
      le(seq, 8),
      addrBytes(SEAL_VIEWER),
    ]),
  );

function run(args) {
  const result = spawnSync("node", [snarkjs, ...args], { encoding: "utf8" });
  if (result.status !== 0) {
    throw new Error(`${args.join(" ")}\n${result.stdout}\n${result.stderr}`);
  }
}

const cases = {
  sender: { domain: 1n, room: loanRoom(), bind: SENDER, nonce: 0n, epoch: 0n },
  epoch1: { domain: 1n, room: loanRoom(), bind: SENDER, nonce: 0n, epoch: 1n },
  spend: { domain: 2n, room: loanRoom(), bind: n0Hex(N0), nonce: 0n, epoch: 0n },
  deposit: { domain: 1n, room: loanRoom(), bind: SENDER, nonce: 1n, epoch: 0n },
  keeper: { domain: 3n, room: KEEPER_ROOM, bind: SENDER, nonce: 0n, epoch: 0n },
  sender_n0: { domain: 1n, room: loanRoom(), bind: n0Hex(N0), nonce: 0n, epoch: 0n },
  seal_list: { domain: 1n, room: loanRoom(), bind: sealList(loanRoom()), nonce: 0n, epoch: 0n },
  seal_bid: { domain: 1n, room: loanRoom(), bind: sealBid(loanRoom(), SEAL_BID_SEQ), nonce: 0n, epoch: 0n },
  // 0077-1: a listing read takes a fresh nonce; R - 1 is the largest one membership.move accepts.
  seal_list_n1: { domain: 1n, room: loanRoom(), bind: sealList(loanRoom()), nonce: 1n, epoch: 0n },
  seal_list_nmax: { domain: 1n, room: loanRoom(), bind: sealList(loanRoom()), nonce: R - 1n, epoch: 0n },
  seal_bid_n1: {
    domain: 1n,
    room: loanRoom(),
    bind: sealBid(loanRoom(), SEAL_BID_SEQ),
    nonce: 1n,
    epoch: 0n,
  },
  seal_offer: {
    domain: 1n,
    room: loanRoom(),
    bind: sealOffer(loanRoom(), 0n, SEAL_BID_SEQ),
    nonce: 0n,
    epoch: 0n,
  },
};

const proved = {};
for (const [name, spec] of Object.entries(cases)) {
  const built = await membershipInput(spec);
  const inputPath = path.join(outDir, `${name}.input.json`);
  const wtns = path.join(outDir, `${name}.wtns`);
  const proofPath = path.join(outDir, `${name}.proof.json`);
  const publicPath = path.join(outDir, `${name}.public.json`);
  writeFileSync(inputPath, JSON.stringify(built.input, null, 2));
  run(["wtns", "calculate", wasm, inputPath, wtns]);
  run(["groth16", "prove", zkey, wtns, proofPath, publicPath]);
  run(["groth16", "verify", vkeyPath, publicPath, proofPath]);
  const proof = JSON.parse(readFileSync(proofPath, "utf8"));
  const pubs = JSON.parse(readFileSync(publicPath, "utf8"));
  if (pubs.length !== 7) throw new Error(`${name} public inputs ${pubs.length}, want 7`);
  const proofBytes = new Uint8Array([...g1(proof.pi_a), ...g2(proof.pi_b), ...g1(proof.pi_c)]);
  proved[name] = { ...built, proof: hex(proofBytes), pubs };
  console.log(`${name} proof ${proofBytes.length} bytes, publics ${pubs.length}`);
}

const vk = JSON.parse(readFileSync(vkeyPath, "utf8"));
if (vk.nPublic !== 7) throw new Error(`nPublic ${vk.nPublic}, want 7`);
const vkBytes = new Uint8Array([
  ...g1(vk.vk_alpha_1),
  ...g2(vk.vk_beta_2),
  ...g2(vk.vk_gamma_2),
  ...g2(vk.vk_delta_2),
  ...le(BigInt(vk.IC.length), 8),
  ...vk.IC.flatMap((p) => [...g1(p)]),
]);
const vkHex = hex(vkBytes);
const { createHash } = await import("node:crypto");
// blake2b256 via Python so the digest size matches sui::hash::blake2b256.
const hashRun = spawnSync(
  "python3",
  [
    "-c",
    "import hashlib,sys; print(hashlib.blake2b(bytes.fromhex(sys.argv[1]), digest_size=32).hexdigest())",
    vkHex,
  ],
  { encoding: "utf8" },
);
if (hashRun.status !== 0) throw new Error(hashRun.stderr);
const vkHash = hashRun.stdout.trim();

const movePath = path.resolve(here, "../../../../move/v3/pool/sources/membership.move");
const move = readFileSync(movePath, "utf8");
const VK_LINE = /const VK: vector<u8> = x"[0-9a-fA-F]*";/;
if (!VK_LINE.test(move)) throw new Error("membership.move has no VK placeholder");
const next = move
  .replace(VK_LINE, `const VK: vector<u8> = x"${vkHex}";`)
  .replace(/VK_HASH blake2b256 [0-9a-f]{64}/, `VK_HASH blake2b256 ${vkHash}`);
writeFileSync(movePath, next);

const ax = proved.sender.input.issuerAx;
const ay = proved.sender.input.issuerAy;
const funs = (name, row) => `public fun ${name}_proof(): vector<u8> { x"${row.proof}" }
public fun ${name}_tag(): u256 { ${row.tag} }
public fun ${name}_ctx(): u256 { ${row.ctx} }
public fun ${name}_expiry(): u64 { ${row.expiry} }
public fun ${name}_epoch(): u64 { ${row.epoch} }
public fun ${name}_nonce(): u256 { ${row.nonce} }
public fun ${name}_domain(): u8 { ${row.domain} }
public fun ${name}_role(): u8 { ${row.role} }
`;

const fixture = `#[test_only]
/// GENERATED by circuits/v3/membership/tools/prove-fixtures.mjs. TEST-ONLY key, kind 30.
module privacy_v3::membership_fixtures;

public fun vk(): vector<u8> { x"${vkHex}" }
public fun vk_hash(): vector<u8> { x"${vkHash}" }
public fun public_inputs(): u64 { 7 }
public fun loan_key(): u256 { ${LOAN_KEY} }
public fun n0(): u256 { ${N0} }
public fun expiry(): u64 { ${EXPIRY} }
public fun issuer_key_hex(): vector<u8> { x"${ISSUER_KEY}" }
public fun null_secret(): u256 { ${NULL_SECRET} }
public fun ax(): u256 { ${ax} }
public fun ay(): u256 { ${ay} }
public fun sender_address(): address { @${SENDER} }
public fun keeper_room(): address { @${KEEPER_ROOM} }
public fun seal_bid_seq(): u64 { ${SEAL_BID_SEQ} }
public fun seal_viewer(): address { @${SEAL_VIEWER} }

${Object.entries(proved)
  .map(([name, row]) => funs(name, row))
  .join("\n")}
`;
const fixturePath = path.resolve(here, "../../../../move/v3/pool/tests/membership_fixtures.move");
writeFileSync(fixturePath, fixture);
console.log(`vk ${vkBytes.length} bytes blake2b256 ${vkHash}`);
console.log(`wrote ${fixturePath}`);
