import { spawnSync } from "node:child_process";
import { existsSync, readFileSync, rmSync, statSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { before, describe, test } from "node:test";
import assert from "node:assert/strict";
import {
  DOM,
  R,
  collLock,
  commitmentOf,
  loadCrypto,
  nullifierOf,
  pkOf,
} from "../../../scripts/v3/spikes/crypto.mjs";
import { OUTPUTS, collLockCase, collLockCtx, collLockPk } from "../coll_lock/ref.mjs";
import {
  BUILD,
  CIR,
  compile,
  ensurePtau,
  expectWitnessFail,
  ser,
  signal,
  verifyProof,
  witness,
  writeText,
} from "./kit.mjs";

const MAIN = join(CIR, "coll_lock/coll_lock.circom");
const MAIN_LINE = "\ncomponent main {public [root, n0, n1]} = CollLock(20);\n";
const U64_MAX = (1n << 64n) - 1n;
const SCALARS = [
  "root",
  "n0",
  "n1",
  "amt",
  "lockPk",
  "b",
  "cAmt",
  "cPk",
  "cBlind",
  "relayer_fee",
  "loanKey",
  "extHash",
  "padPk0",
  "padBlind0",
  "padPk1",
  "padBlind1",
  "base",
  "fee_bps",
  "fee_min",
  "fee_max",
  "fee_pk",
  "tX",
  "tY",
  "fee_salt",
  "cfg_version",
  "eph",
  "q",
  "r",
  "fee_commit",
];
const PAIRS = ["inAmount", "inPrivateKey", "inBlinding", "inPathIndices"];

function checkerSource(src) {
  assert.ok(src.endsWith(MAIN_LINE), "main line anchor");
  const body = src.slice(0, -MAIN_LINE.length);
  const decl = [...OUTPUTS, ...SCALARS].map((s) => `    signal input ${s};`);
  const wire = SCALARS.map((s) => `    c.${s} <== ${s};`);
  const pin = OUTPUTS.map((s) => `    c.${s} === ${s};`);
  return `${body}
template CollLockCheck(levels) {
${decl.join("\n")}
${PAIRS.map((s) => `    signal input ${s}[2];`).join("\n")}
    signal input inPathElements[2][levels];

    component c = CollLock(levels);
${wire.join("\n")}
    for (var i = 0; i < 2; i++) {
${PAIRS.map((s) => `        c.${s}[i] <== ${s}[i];`).join("\n")}
        for (var j = 0; j < levels; j++) c.inPathElements[i][j] <== inPathElements[i][j];
    }
${pin.join("\n")}
}

component main {public [lock, hOut, hCtx, root, n0, n1]} = CollLockCheck(20);
`;
}

function compileChecker(name, src) {
  const file = join(CIR, `coll_lock/_mutant_${name}.circom`);
  writeText(file, checkerSource(src));
  try {
    return compile(file, join(BUILD, `coll_lock_${name}`));
  } finally {
    rmSync(file, { force: true });
  }
}

function mutate(src, from, to) {
  assert.equal(src.split(from).length, 2, `anchor must match once: ${from}`);
  return src.replace(from, to);
}

function pinned(c, over = {}) {
  return { ...c.input, ...c.row, ...over };
}

function respend(C, c, i, over) {
  const at = (k) => over[k] ?? c.input[k][i];
  const [sk, idx] = [at("inPrivateKey"), at("inPathIndices")];
  const commit = commitmentOf(C, at("inAmount"), sk, at("inBlinding"));
  for (const [k, val] of Object.entries(over)) c.input[k] = c.input[k].map((old, j) => (j === i ? val : old));
  c.input[`n${i}`] = nullifierOf(C, commit, sk, idx);
  return c;
}

async function proveAt16(built, input) {
  const bin = join(CIR, "node_modules/.bin/snarkjs");
  const run = (args) => {
    const r = spawnSync(bin, args, { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 });
    assert.equal(r.status, 0, `${args.slice(0, 2).join(" ")}\n${r.stdout}\n${r.stderr}`.slice(-2000));
  };
  const at = (name) => join(built.dir, name);
  const ptau = await ensurePtau(16);
  const zkey = at("final.zkey");
  if (existsSync(zkey) && statSync(zkey).mtimeMs < statSync(built.r1cs).mtimeMs) rmSync(zkey);
  if (!existsSync(zkey)) {
    run(["groth16", "setup", built.r1cs, ptau, at("setup_0000.zkey")]);
    run(["zkey", "contribute", at("setup_0000.zkey"), zkey, "--name=local-dev", "-e=essey-v3-testnet-dev"]);
  }
  run(["zkey", "export", "verificationkey", zkey, at("verification_key.json")]);
  writeFileSync(at("prove-input.json"), JSON.stringify(ser(input)));
  run([
    "groth16",
    "fullprove",
    at("prove-input.json"),
    built.wasm,
    zkey,
    at("proof.json"),
    at("public.json"),
  ]);
  return {
    publicSignals: JSON.parse(readFileSync(at("public.json"), "utf8")).map(BigInt),
    nPublic: JSON.parse(readFileSync(at("verification_key.json"), "utf8")).nPublic,
    ok: verifyProof(at("verification_key.json"), at("public.json"), at("proof.json")),
  };
}

describe("A22 CollLock", { timeout: 900_000 }, () => {
  let C;
  let src;
  let built;
  let checker;
  let honest;

  async function expectOutputs(c) {
    const w = await witness(built, c.input);
    for (const name of OUTPUTS) assert.equal(signal(built, w, name), c.row[name], name);
    await witness(checker, pinned(c));
  }

  before(async () => {
    C = await loadCrypto();
    src = readFileSync(MAIN, "utf8");
    built = compile(MAIN, join(BUILD, "coll_lock"));
    checker = compileChecker("check", src);
    honest = collLockCase(C);
  });

  test("limits: 6 publics, Poseidon arity at most 16, under 2^17 constraints, DOM_CL matches", () => {
    assert.equal(built.counts.publicInputs, 3);
    assert.equal(built.counts.publicOutputs, 3);
    assert.equal(built.counts.nPublic, 6);
    assert.equal(checker.counts.nPublic, 6);
    assert.ok(built.counts.total < 2 ** 17, JSON.stringify(built.counts));
    const libs = ["joinsplit", "merkle", "note", "fee_lane", "range", "ecdh_blind", "divrem", "pad"];
    const text = src + libs.map((f) => readFileSync(join(CIR, `lib/${f}.circom`), "utf8")).join("\n");
    const arities = [...text.matchAll(/Poseidon\((\d+)\)/g)].map((m) => Number(m[1]));
    assert.deepEqual(
      [...src.matchAll(/Poseidon\((\d+)\)/g)].map((m) => Number(m[1])),
      [5, 8],
    );
    assert.ok(Math.max(...arities) <= 16, String(arities));
    const dom = readFileSync(join(CIR, "lib/domains.circom"), "utf8").match(
      /function DOM_CL\(\) \{\s*return (\d+);/,
    );
    assert.equal(BigInt(dom[1]), DOM.CL);
    console.log("A22 constraints", {
      collLock: built.counts,
      checker: checker.counts,
      maxPoseidonArity: Math.max(...arities),
    });
  });

  test("two notes lock, and the outputs match the reference", async () => {
    await expectOutputs(honest);
  });

  test("an E-1 collateral lockPk produces the note the lib collateral gadget opens", async () => {
    const collCheck = compile(join(CIR, "lib/test/coll_check.circom"), join(BUILD, "coll_lock_e1"));
    const borrowerPk = pkOf(C, 30n);
    const c = collLockCase(C, { lockPk: collLockPk(C, 32n, borrowerPk) });
    await expectOutputs(c);
    assert.equal(c.row.lock, collLock(C, 400n, 32n, borrowerPk, 31n).note);
    const opening = { collAmt: 400n, loanKey: 32n, borrowerPk, collBlind: 31n };
    await witness(collCheck, { ...opening, expectedNote: c.row.lock });
    await expectWitnessFail(collCheck, { ...opening, expectedNote: honest.row.lock });
  });

  test("a single-note spend with a zero dummy input skips the dummy's root check", async () => {
    const c = collLockCase(C, { in0: 500n, in1: 0n });
    c.input.inPathElements[1] = c.input.inPathElements[1].map((x) => x + 7n);
    await expectOutputs(c);
    const bad = collLockCase(C);
    bad.input.inPathElements[1] = bad.input.inPathElements[1].map((x) => x + 7n);
    await expectWitnessFail(checker, pinned(bad));
  });

  test("zero change, a relayer fee, and u64 boundary amounts are accepted", async () => {
    await expectOutputs(collLockCase(C, { amt: 500n, cAmt: 0n }));
    await expectOutputs(collLockCase(C, { amt: 390n, relayer_fee: 10n }));
    await expectOutputs(collLockCase(C, { in0: U64_MAX, in1: 0n, amt: U64_MAX, cAmt: 0n }));
    await expectOutputs(collLockCase(C, { in0: U64_MAX, in1: 0n, amt: 0n, cAmt: U64_MAX }));
  });

  test("fee switch: fee 0 at bps 0 and at the 1000 bps cap, and 1001 bps is refused", async () => {
    for (const bps of [0n, 1000n]) {
      const c = collLockCase(C, { bps, feeMin: 5n, feeMax: 50n });
      assert.equal(c.fee.fee, 0n);
      await expectOutputs(c);
    }
    await expectWitnessFail(checker, pinned(collLockCase(C, { bps: 1001n })));
  });

  test("join-split: wrong key, wrong root, wrong nullifier, and the same note twice fail", async () => {
    const otherKey = respend(C, collLockCase(C), 0, { inPrivateKey: 9n });
    assert.notEqual(otherKey.input.n0, honest.input.n0);
    await expectWitnessFail(checker, pinned(otherKey));
    const freeDummy = respend(C, collLockCase(C, { in0: 0n, amt: 100n }), 0, { inPrivateKey: 9n });
    await witness(checker, pinned(freeDummy));
    await expectWitnessFail(checker, pinned(honest, { root: honest.input.root + 1n }));
    await expectWitnessFail(checker, pinned(honest, { n0: honest.input.n0 + 1n }));
    const twice = collLockCase(C, { in0: 300n, in1: 200n, amt: 400n, cAmt: 200n });
    for (const k of [...PAIRS, "inPathElements"]) twice.input[k][1] = twice.input[k][0];
    twice.input.n1 = twice.input.n0;
    await expectWitnessFail(checker, pinned(twice));
  });

  test("a note outside the tree is refused even with its own nullifier recomputed", async () => {
    const outside = respend(C, collLockCase(C), 0, { inBlinding: 99n });
    await expectWitnessFail(checker, pinned(outside));
    const zeroOutside = respend(C, collLockCase(C, { in0: 0n, amt: 100n }), 0, { inBlinding: 99n });
    await witness(checker, pinned(zeroOutside));
  });

  test("an in-tree input of 2^64 or a negative amount is refused with conservation intact", async () => {
    const big = 1n << 64n;
    await expectOutputs(collLockCase(C, { in0: U64_MAX, in1: 1n, amt: U64_MAX, cAmt: 1n }));
    await expectWitnessFail(checker, pinned(collLockCase(C, { in0: big, in1: 0n, amt: U64_MAX, cAmt: 1n })));
    await expectWitnessFail(
      checker,
      pinned(collLockCase(C, { in0: 300n, in1: big, amt: U64_MAX, cAmt: 301n })),
    );
    await expectWitnessFail(checker, pinned(collLockCase(C, { in0: R - 100n, in1: 600n })));
  });

  test("a path index of 2^20 or more is refused with the nullifier recomputed for it", async () => {
    const top = 1n << 20n;
    for (const [i, idx] of [
      [0, top],
      [1, top + 1n],
      [0, 2n * top],
      [0, R - top],
    ]) {
      const c = respend(C, collLockCase(C), i, { inPathIndices: idx });
      assert.notEqual(c.input[`n${i}`], honest.input[`n${i}`]);
      await expectWitnessFail(checker, pinned(c));
    }
  });

  test("lock: a different amt, lockPk or blind does not open the pinned lock", async () => {
    await expectWitnessFail(checker, pinned(honest, { lockPk: 4243n }));
    await expectWitnessFail(checker, pinned(honest, { b: 32n }));
    const more = collLockCase(C, { in0: 301n, amt: 401n });
    await witness(checker, pinned(more));
    await expectWitnessFail(checker, pinned(more, { lock: honest.row.lock }));
  });

  test("change: a different cAmt, cPk or blind does not open the pinned change", async () => {
    await expectWitnessFail(checker, pinned(honest, { cPk: 34n }));
    await expectWitnessFail(checker, pinned(honest, { cBlind: 35n }));
    const more = collLockCase(C, { in0: 301n, cAmt: 101n });
    await witness(checker, pinned(more));
    await expectWitnessFail(checker, pinned(more, { hOut: honest.row.hOut }));
  });

  test("hOut binds the change, the fee note and both pads, in that order", async () => {
    const pads = collLockCase(C, { padPk0: 61n, padBlind1: 64n });
    assert.equal(pads.leaves.change, honest.leaves.change);
    assert.equal(pads.leaves.pad0, C.H([0n, 61n, 52n]));
    assert.notEqual(pads.row.hOut, honest.row.hOut);
    await expectOutputs(pads);
    await expectWitnessFail(checker, pinned(pads, { hOut: honest.row.hOut }));
    const swapped = collLockCase(C, { padPk0: 53n, padBlind0: 54n, padPk1: 51n, padBlind1: 52n });
    await expectWitnessFail(checker, pinned(swapped, { hOut: honest.row.hOut }));
    const mutant = compileChecker(
      "pads",
      mutate(
        src,
        "    ho.inputs[3] <== pad0.out;\n    ho.inputs[4] <== pad1.out;\n",
        "    ho.inputs[3] <== pad1.out;\n    ho.inputs[4] <== pad0.out;\n",
      ),
    );
    await witness(mutant, pinned(swapped, { hOut: honest.row.hOut }));
  });

  test("ranges: amt, cAmt and relayer_fee at 2^64 or negative fail with conservation intact", async () => {
    const big = 1n << 64n;
    const funded = { in0: U64_MAX, in1: U64_MAX };
    await expectOutputs(collLockCase(C, { ...funded, amt: U64_MAX, cAmt: U64_MAX }));
    await expectWitnessFail(checker, pinned(collLockCase(C, { ...funded, amt: big, cAmt: big - 2n })));
    await expectWitnessFail(checker, pinned(collLockCase(C, { ...funded, amt: big - 2n, cAmt: big })));
    await expectWitnessFail(
      checker,
      pinned(
        collLockCase(C, {
          ...funded,
          amt: big - 2n,
          cAmt: 0n,
          relayer_fee: big,
        }),
      ),
    );
    await expectWitnessFail(checker, pinned(collLockCase(C, { amt: R - 100n, cAmt: 600n })));
    await expectWitnessFail(checker, pinned(collLockCase(C, { amt: 600n, cAmt: R - 100n })));
  });

  test("conservation: inflating the lock or the change fails, and the mutant lets both through", async () => {
    const lockMore = collLockCase(C, { amt: 401n });
    const changeMore = collLockCase(C, { cAmt: 101n });
    await expectWitnessFail(checker, pinned(lockMore));
    await expectWitnessFail(checker, pinned(changeMore));
    const mutant = compileChecker(
      "cons",
      mutate(src, "    js.sumIns === amt + cAmt + lane.fee + relayer_fee;\n", ""),
    );
    await witness(mutant, pinned(lockMore));
    await witness(mutant, pinned(changeMore));
  });

  test("relayer_fee = -1 cannot fund extra change, and the unranged mutant lets it through", async () => {
    const wrap = collLockCase(C, { cAmt: 101n, relayer_fee: R - 1n });
    await expectWitnessFail(checker, pinned(wrap));
    const mutant = compileChecker("rf", mutate(src, "    rf.in <== relayer_fee;\n", "    rf.in <== 0;\n"));
    await witness(mutant, pinned(wrap));
  });

  test("base must be 0, and the mutant without that line takes a fee base", async () => {
    const idle = collLockCase(C, { base: 100n });
    assert.deepEqual(idle.row, honest.row);
    const charged = collLockCase(C, {
      base: 10_000n,
      bps: 1000n,
      feeMax: 10_000n,
      amt: 0n,
      cAmt: 0n,
      in0: 1000n,
      in1: 0n,
    });
    assert.equal(charged.fee.fee, 1000n);
    await expectWitnessFail(checker, pinned(idle));
    await expectWitnessFail(checker, pinned(charged));
    const mutant = compileChecker("base", mutate(src, "    base === 0;\n", ""));
    await witness(mutant, pinned(idle));
    await witness(mutant, pinned(charged));
  });

  test("lockPk binding: the mutant that drops it opens one lock under two keys", async () => {
    const other = pinned(honest, { lockPk: 4243n });
    await expectWitnessFail(checker, other);
    const mutant = compileChecker("pk", mutate(src, "    lk.pk <== lockPk;\n", "    lk.pk <== 0;\n"));
    const lock = C.H([400n, 0n, 31n]);
    await witness(mutant, pinned(honest, { lock }));
    await witness(mutant, { ...other, lock });
  });

  test("hCtx binds loanKey, extHash, fee_commit and the ephemeral key", async () => {
    await expectWitnessFail(checker, pinned(honest, { loanKey: 33n }));
    await expectWitnessFail(checker, pinned(honest, { extHash: 36n }));
    const otherCfg = collLockCase(C, { feeMin: 5n });
    assert.equal(otherCfg.leaves.fee_note, honest.leaves.fee_note);
    assert.notEqual(otherCfg.row.hCtx, honest.row.hCtx);
    await witness(checker, pinned(otherCfg));
    await expectWitnessFail(checker, pinned(otherCfg, { hCtx: honest.row.hCtx }));
    const otherEph = collLockCase(C, { eph: 5n });
    assert.notEqual(otherEph.leaves.fee_note, honest.leaves.fee_note);
    await expectWitnessFail(checker, pinned(otherEph, { hCtx: honest.row.hCtx }));
    await expectWitnessFail(checker, pinned(otherEph, { hOut: honest.row.hOut }));
    await expectWitnessFail(checker, pinned(honest, { fee_commit: honest.input.fee_commit + 1n }));
    const mutant = compileChecker(
      "ctx",
      mutate(src, "    hc.inputs[1] <== loanKey;\n", "    hc.inputs[1] <== 0;\n"),
    );
    const hCtx = collLockCtx(C, { ...honest.v, loanKey: 0n }, honest.fee, 0n);
    await witness(mutant, pinned(honest, { hCtx }));
    await witness(mutant, pinned(honest, { hCtx, loanKey: 33n }));
  });

  test("hCtx binds relayer_fee: fee 7 matches a payout of 7, and a fee 0 witness does not", async () => {
    const seven = collLockCase(C, { amt: 393n, relayer_fee: 7n });
    const zero = collLockCase(C, { amt: 400n, relayer_fee: 0n });
    const paid7 = collLockCtx(C, seven.v, seven.fee, 7n);
    const paid0 = collLockCtx(C, seven.v, seven.fee, 0n);
    assert.equal(seven.row.hCtx, paid7);
    assert.equal(zero.row.hCtx, paid0);
    assert.notEqual(paid7, paid0);
    await expectOutputs(seven);
    await expectOutputs(zero);
    await expectWitnessFail(checker, pinned(seven, { hCtx: paid0 }));
    await expectWitnessFail(checker, pinned(zero, { hCtx: paid7 }));
    const mutant = compileChecker(
      "fee",
      mutate(src, "    hc.inputs[7] <== relayer_fee;\n", "    hc.inputs[7] <== 7;\n"),
    );
    await witness(mutant, pinned(zero, { hCtx: paid7 }));
  });

  test("a local dev Groth16 proof verifies with 6 publics in order, and a swapped lock does not", async () => {
    const proved = await proveAt16(built, honest.input);
    assert.equal(proved.ok, true);
    assert.equal(proved.nPublic, 6);
    assert.deepEqual(proved.publicSignals, honest.publics);
    const tampered = [...proved.publicSignals];
    tampered[0] = collLockCase(C, { lockPk: 4243n }).row.lock;
    const tamperedPath = join(built.dir, "public-tampered.json");
    writeText(tamperedPath, JSON.stringify(tampered.map(String)));
    assert.equal(
      verifyProof(join(built.dir, "verification_key.json"), tamperedPath, join(built.dir, "proof.json")),
      false,
    );
  });
});
