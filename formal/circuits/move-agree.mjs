// P4.2.4 item 4 (L3.9) for deposit, js4, funds_read and membership_v4: regenerated entry-valid inputs, the circuit's
// witness publics against the TS model, and #[test_only] Move modules that feed the same values to the Move functions
// that rebuild the publics on chain. No proving key: publics come from the witness (the wasm), and membership_v4's Move
// check verifies the committed v4-pass proofs. Run from a checkout with circuits/v3/node_modules.
//   node formal/circuits/move-agree.mjs <out dir>   writes report.json, agree_pool_tests.move, agree_membership_tests.move

import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { loadCrypto } from "../../scripts/v3/spikes/crypto.mjs";
import { toSuiBytes } from "../../scripts/v3/spikes/to-sui.mjs";
import { depCases } from "../../circuits/v3/deposit/ref.mjs";
import { CASES as FR_CASES, fundsReadCase } from "../../circuits/v3/funds_read/ref.mjs";
import { js4Cases } from "../../circuits/v3/joinsplit/ref.mjs";
import { BUILD, CIR, REPO, compile, witness } from "../../circuits/v3/test/kit.mjs";

const { blake2b } = await import(pathToFileURL(join(CIR, "node_modules/@noble/hashes/blake2.js")).href);
const OUT = process.argv[2];
const C = await loadCrypto();
const report = {};

const builds = new Map();
async function publicsOf(name, src, input) {
  if (!builds.has(name)) builds.set(name, compile(join(CIR, src), join(BUILD, `agree-${name}`)));
  const built = builds.get(name);
  const w = await witness(built, input);
  return w.slice(1, 1 + built.counts.nPublic).map(BigInt);
}

function tally(circuit, rows) {
  const bad = rows.filter((r) => r.got.some((x, i) => x !== r.want[i]));
  report[circuit] = { cases: rows.length, mismatches: bad.map((r) => r.name) };
}

const test = (name, body) => ["", "#[test]", `fun ${name}() {`, ...body, "}"];
const addr = (x) => `@0x${BigInt(x).toString(16).padStart(64, "0")}`;
const hex32 = (x) => BigInt(x).toString(16).padStart(64, "0");

const depRows = [];
const depMove = [];
for (const [name, c] of Object.entries(depCases(C))) {
  depRows.push({ name, got: await publicsOf("deposit", "deposit/deposit.circom", c.input), want: c.publics });
  const m = c.move;
  depMove.push(
    ...test(`deposit_${name}`, [
      `    assert_eq!(pool::h_ctx_dep(${m.value}, pool::dep_fee_base(${m.is_faucet}, ${m.value}), ${m.fee_commit}, ` +
        `${m.eph_x}, ${m.eph_y}, ${m.fee_ct}, ${m.cfg_version}), ${c.publics[2]});`,
    ]),
  );
}
tally("deposit", depRows);

const js4Rows = [];
const js4Move = [];
for (const [name, c] of Object.entries(js4Cases(C))) {
  js4Rows.push({ name, got: await publicsOf("js4", "joinsplit/js4.circom", c.input), want: c.publics });
  const m = c.move;
  const [, , , hOut, hCtx] = c.publics;
  js4Move.push(
    ...test(`js4_${name}`, [
      `    assert_eq!(pool::h_out_js(${m.outs.join(", ")}), ${hOut});`,
      `    assert_eq!(pool::ext_hash(${m.relayer_fee}, ${addr(m.recipient)}, ${addr(m.relayer)}, 0, ${m.ext_kind}), ${m.ext_hash});`,
      `    assert_eq!(pool::public_amount_withdraw(${m.amount}), ${m.public_amount});`,
      `    assert_eq!(pool::h_ctx_js(${m.public_amount}, ${m.ext_hash}, ${m.fee_commit}, ${m.eph_x}, ${m.eph_y}, ` +
        `${m.fee_ct}, ${m.cfg_version}, ${c.input.relayer_fee}), ${hCtx});`,
    ]),
  );
}
tally("js4", js4Rows);

// The kit read of move/v4/pool/tests/funds_read_fixtures.move (circuits/v3/funds_read/gen-move-fixtures.mjs `poolTarget`).
const FR_KIT = {
  room: `0x${"a1".repeat(32)}`,
  viewer: "0xb0b",
  nonce: 7n,
  filler: [11n, 12n, 13n, 14n, 15n, 16n, 17n],
};
const FR_NOTE = { amount: 1_000_000n, sk: 401n, blinding: 402n, index: 5, fee: { F: 100_000n } };
const blake = (parts) => blake2b(Uint8Array.from(Buffer.concat(parts)), { dkLen: 32 });
const le32 = (x) => Buffer.from(hex32(x), "hex").reverse();
const be = (b) => BigInt(`0x${Buffer.from(b).toString("hex")}`);
function bindV4(room, viewer, nonce) {
  const seal = blake([
    Buffer.from("essey-v4/seal/list"),
    Buffer.from(hex32(room), "hex"),
    Buffer.from(hex32(viewer), "hex"),
  ]);
  const d = blake([Buffer.from("essey-v4/seal/funds"), Buffer.from(seal), le32(nonce)]);
  return { bindLo: be(d.subarray(16, 32)), bindHi: be(d.subarray(0, 16)) };
}
const frRows = [];
const frMove = [];
const frCases = {
  ...FR_CASES,
  kit_v3_bind: { ...FR_KIT, ...FR_NOTE },
  kit_v4_bind: { ...FR_KIT, ...FR_NOTE, bind: bindV4(FR_KIT.room, FR_KIT.viewer, FR_KIT.nonce) },
};
for (const [name, over] of Object.entries(frCases)) {
  const c = fundsReadCase(C, over);
  frRows.push({
    name,
    got: await publicsOf("funds_read", "funds_read/funds_read.circom", c.input),
    want: c.publics,
  });
  if (!name.startsWith("kit_")) continue;
  const same = `lo == ${c.input.bindLo} && hi == ${c.input.bindHi}`;
  frMove.push(
    `    let (lo, hi) = membership::funds_bind(&membership::seal_listing(object::id_from_address(${addr(FR_KIT.room)}), ${addr(FR_KIT.viewer)}), ${FR_KIT.nonce});`,
    `    assert!(${name === "kit_v4_bind" ? same : `!(${same})`}); // ${name}`,
  );
}
tally("funds_read", frRows);
const frFixture = readFileSync(join(REPO, "move/v4/pool/tests/funds_read_fixtures.move"), "utf8");
const kit = fundsReadCase(C, { ...FR_KIT, ...FR_NOTE });
const kitPub = kit.publics.map((x) => le32(x).toString("hex")).join("");
report.funds_read.fixture_main_publics_identical = frFixture.includes(
  `public fun main_publics(): vector<u8> { x"${kitPub}" }`,
);
report.funds_read.fixture_main_root_identical = frFixture.includes(
  `public fun main_root(): u256 { ${kit.input.root} }`,
);

// membership_v4: the committed v3api fixture (services/v3api/test/fixtures/make-v4-pass-fixtures.ts), fee_* cases.
const PASS = JSON.parse(readFileSync(join(REPO, "services/v3api/test/fixtures/v4-pass-proofs.json"), "utf8"));
const VK = JSON.parse(readFileSync(join(REPO, "services/v3api/keys/membership_v4.vkey.json"), "utf8"));
const FEE_PARAMS_DOMAIN = BigInt(
  /FEE_PARAMS_DOMAIN =\s*(\d+)n/.exec(readFileSync(join(REPO, "services/v3api/src/config.ts"), "utf8"))[1],
);
const DOM_MCOMMIT = 31397556496005253160862837108n;
const DOM_MTAG = 1871440201759652602215n;
const DOM_MCTX = 1871440201759651492984n;
const MEMBERS = {
  a: [11111111111111111111n, 22222222222222222222n],
  b: [33333333333333333333n, 44444444444444444444n],
};
const halves = (x) => [BigInt(x) & ((1n << 128n) - 1n), BigInt(x) >> 128n];
const FEE_ROOM = (1n << 255n) + FEE_PARAMS_DOMAIN;
const memRows = [];
const memMove = [];
const NOW = BigInt(PASS.nowMs);
const [near, far] = [(NOW / 3_600_000n + 1n) * 3_600_000n, (NOW / 3_600_000n + 2n) * 3_600_000n];
for (const [name, c] of Object.entries(PASS.cases).filter(([n]) => n.startsWith("fee_"))) {
  const [secret, nullSecret] = MEMBERS[name === "fee_b" ? "b" : "a"];
  const domain = name === "fee_spend" ? 2n : 1n;
  const [roomLo, roomHi] = halves(FEE_ROOM);
  const [bindLo, bindHi] = halves(c.nonce);
  const cred = c.credential;
  const input = {
    tag: C.H([DOM_MTAG, nullSecret, roomLo, roomHi, 0n]),
    ctx: C.H([DOM_MCTX, domain, roomLo, roomHi, bindLo, bindHi]),
    horizon_ms: name === "fee_near" ? near : far,
    epoch: BigInt(cred.epoch),
    issuerAx: BigInt(cred.issuerPk.ax),
    issuerAy: BigInt(cred.issuerPk.ay),
    nonce: 0n,
    secret,
    nullSecret,
    roomLo,
    roomHi,
    domain,
    bindLo,
    bindHi,
    sigR8x: BigInt(cred.sig.R8x),
    sigR8y: BigInt(cred.sig.R8y),
    sigS: BigInt(cred.sig.S),
    role: 0n,
    expiry: BigInt(cred.expiryMs),
  };
  const model = [input.tag, input.ctx, input.horizon_ms, input.epoch, input.issuerAx, input.issuerAy, 0n];
  const got = await publicsOf("membership_v4", "../v4/membership/membership_v4.circom", input);
  memRows.push(
    { name, got, want: c.publicInputs.map(BigInt) },
    { name: `${name}/model`, got: model, want: c.publicInputs.map(BigInt) },
  );
  const sui = toSuiBytes(VK, c.proof, c.publicInputs);
  memMove.push(
    ...test(`membership_${name}`, [
      `    let ctx = membership::context_for_testing(${domain}, object::id_from_address(${addr(FEE_ROOM)}), x"${hex32(c.nonce)}");`,
      `    assert_eq!(ctx, ${input.ctx});`,
      `    let lanes = membership::lanes_for_testing(${input.tag}, ctx, ${input.horizon_ms}, ${input.epoch}, ${input.issuerAx}, ${input.issuerAy}, 0);`,
      `    assert_eq!(lanes, x"${sui.pub}");`,
      `    assert!(verifies(lanes, x"${sui.proof}"));`,
    ]),
  );
  report.membership_v4_vk = {
    sui_vk_blake2b: Buffer.from(blake([Buffer.from(sui.vk, "hex")])).toString("hex"),
    sui_vk: sui.vk,
  };
}
tally("membership_v4", memRows);

const pool = [
  "// GENERATED by formal/circuits/move-agree.mjs (P4.2.4 item 4). Circuit publics from the witness, fed to the Move functions.",
  "#[test_only]",
  "module essey_v4_pool::agree_pool_tests;",
  "",
  "use essey_v4_pool::pool;",
  "use std::unit_test::assert_eq;",
  ...depMove,
  ...js4Move,
];
const mem = [
  "// GENERATED by formal/circuits/move-agree.mjs (P4.2.4 item 4). membership_v4 proofs from v4-pass-proofs.json.",
  "#[test_only]",
  "module essey_v4_membership::agree_membership_tests;",
  "",
  "use essey_v4_membership::membership;",
  "use std::unit_test::assert_eq;",
  "use sui::groth16;",
  "",
  "fun verifies(lanes: vector<u8>, proof: vector<u8>): bool {",
  "    let pvk = groth16::prepare_verifying_key(&groth16::bn254(), &membership::vk_bytes());",
  "    groth16::verify_groth16_proof(&groth16::bn254(), &pvk, &groth16::public_proof_inputs_from_bytes(lanes), &groth16::proof_points_from_bytes(proof))",
  "}",
  "",
  "#[test]",
  "fun horizons_are_the_fixture_horizons() {",
  `    let (near, far) = membership::horizons_for_testing(${NOW});`,
  `    assert_eq!(near, ${near});`,
  `    assert_eq!(far, ${far});`,
  "}",
  ...memMove,
  "",
  "#[test]",
  "fun funds_bind_is_the_v4_tagged_bind() {",
  ...frMove,
  "}",
];
mkdirSync(OUT, { recursive: true });
writeFileSync(join(OUT, "agree_pool_tests.move"), `${pool.join("\n")}\n`);
writeFileSync(join(OUT, "agree_membership_tests.move"), `${mem.join("\n")}\n`);
writeFileSync(join(OUT, "report.json"), `${JSON.stringify(report, null, 1)}\n`);
console.log(
  JSON.stringify(Object.fromEntries(Object.entries(report).map(([k, v]) => [k, v.mismatches ?? "-"]))),
);
process.exit(0);
