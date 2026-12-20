import { readFileSync, rmSync } from "node:fs";
import { join } from "node:path";
import { before, describe, test } from "node:test";
import assert from "node:assert/strict";
import { DOM, R, commitmentOf, loadCrypto, lock4, nullifierOf } from "../../../scripts/v3/spikes/crypto.mjs";
import { domainReturn, fixtureDoc, loadFixtures, poseidonArities, proveBig } from "../joinsplit/harness.mjs";
import {
  CASES,
  OUTPUTS,
  PUBLIC_ORDER,
  U64_MAX,
  VERIFIER_KIND,
  bidCommit,
  lockBidCase,
  lockBidCtx,
  lockBidFixtures,
  lockBidOuts,
  publicAmountFor,
} from "../lock_bid/ref.mjs";
import { BUILD, CIR, compile, expectWitnessFail, signal, witness, writeText } from "./kit.mjs";

const MAIN = join(CIR, "lock_bid/lock_bid.circom");
const FIXTURES = join(CIR, "lock_bid/fixtures.json");
const MAIN_LINE = "\ncomponent main {public [root, publicAmount, extHash, n0, n1]} = LockBid(20);\n";
const BIG = 1n << 64n;
const SCALARS = [
  "root",
  "publicAmount",
  "extHash",
  "n0",
  "n1",
  "amount",
  "ownerPk",
  "ns",
  "b",
  "roomField",
  "v",
  "s",
  "chg",
  "pkC",
  "bC",
  "relayer_fee",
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

// The same circuit with hOuts and hCtx pinned as public inputs, so a test can hold the
// digests Move would rebuild and ask whether a witness opens them.
function checkerSource(src) {
  assert.ok(src.endsWith(MAIN_LINE), "main line anchor");
  const body = src.slice(0, -MAIN_LINE.length);
  const decl = [...OUTPUTS, ...SCALARS].map((s) => `    signal input ${s};`);
  const wire = SCALARS.map((s) => `    c.${s} <== ${s};`);
  const pin = OUTPUTS.map((s) => `    c.${s} === ${s};`);
  return `${body}
template LockBidCheck(levels) {
${decl.join("\n")}
${PAIRS.map((s) => `    signal input ${s}[2];`).join("\n")}
    signal input inPathElements[2][levels];

    component c = LockBid(levels);
${wire.join("\n")}
    for (var i = 0; i < 2; i++) {
${PAIRS.map((s) => `        c.${s}[i] <== ${s}[i];`).join("\n")}
        for (var j = 0; j < levels; j++) c.inPathElements[i][j] <== inPathElements[i][j];
    }
${pin.join("\n")}
}

component main {public [${PUBLIC_ORDER.join(", ")}]} = LockBidCheck(20);
`;
}

function compileChecker(name, src) {
  const file = join(CIR, `lock_bid/_mutant_${name}.circom`);
  writeText(file, checkerSource(src));
  try {
    return compile(file, join(BUILD, `lock_bid_${name}`));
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

describe("C3 LockBid", { timeout: 900_000 }, () => {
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

  function mutant(name, from, to) {
    return compileChecker(name, mutate(src, from, to));
  }

  before(async () => {
    C = await loadCrypto();
    src = readFileSync(MAIN, "utf8");
    built = compile(MAIN, join(BUILD, "lock_bid"));
    checker = compileChecker("check", src);
    honest = lockBidCase(C);
  });

  test("limits: 7 publics, Poseidon arity at most 16, under 2^17 constraints, DOM_BID matches", () => {
    assert.equal(built.counts.publicInputs, 5);
    assert.equal(built.counts.publicOutputs, 2);
    assert.equal(built.counts.nPublic, 7);
    assert.equal(checker.counts.nPublic, 7);
    assert.ok(built.counts.total < 2 ** 17, JSON.stringify(built.counts));
    const own = [...src.replace(/\/\/.*$/gm, "").matchAll(/Poseidon\((\d+)\)/g)].map((m) => Number(m[1]));
    assert.deepEqual(own, [3, 7, 3]);
    const arities = poseidonArities(MAIN);
    assert.ok(arities.length > 0 && Math.max(...arities) <= 16, String(arities));
    assert.equal(DOM.BID, domainReturn("DOM_BID"));
    assert.equal(DOM.LOCK, domainReturn("DOM_LOCK"));
    console.log("C3 constraints", {
      lockBid: built.counts,
      checker: checker.counts,
      maxPoseidonArity: Math.max(...arities),
    });
  });

  test("the committed fixtures are what the reference produces", () => {
    const doc = fixtureDoc("lock_bid", VERIFIER_KIND, PUBLIC_ORDER, lockBidFixtures(C));
    assert.deepEqual(loadFixtures(FIXTURES), doc);
  });

  test("every fixture case satisfies the circuit and yields the reference publics", async () => {
    const fixtures = loadFixtures(FIXTURES).cases;
    for (const [name, over] of Object.entries(CASES)) {
      const c = lockBidCase(C, over);
      await expectOutputs(c);
      assert.deepEqual(c.publics.map(String), fixtures[name].publics, name);
    }
  });

  test("a zero dummy input skips its root check, and a funded one does not", async () => {
    const c = lockBidCase(C, CASES.single_note);
    c.input.inPathElements[1] = c.input.inPathElements[1].map((x) => x + 7n);
    await expectOutputs(c);
    const bad = lockBidCase(C);
    bad.input.inPathElements[1] = bad.input.inPathElements[1].map((x) => x + 7n);
    await expectWitnessFail(checker, pinned(bad));
  });

  test("join-split: wrong key, root, nullifier, an outside note and the same note twice fail", async () => {
    const otherKey = respend(C, lockBidCase(C), 0, { inPrivateKey: 9n });
    assert.notEqual(otherKey.input.n0, honest.input.n0);
    await expectWitnessFail(checker, pinned(otherKey));
    await expectWitnessFail(checker, pinned(honest, { root: honest.input.root + 1n }));
    await expectWitnessFail(checker, pinned(honest, { n0: honest.input.n0 + 1n }));
    await expectWitnessFail(checker, pinned(honest, { n1: honest.input.n1 + 1n }));
    const outside = respend(C, lockBidCase(C), 0, { inBlinding: 99n });
    await expectWitnessFail(checker, pinned(outside));
    const twice = lockBidCase(C, { chg: 200n });
    for (const k of [...PAIRS, "inPathElements"]) twice.input[k][1] = twice.input[k][0];
    twice.input.n1 = twice.input.n0;
    await expectWitnessFail(checker, pinned(twice));
  });

  test("an in-tree input of 2^64 or a negative input is refused with conservation intact", async () => {
    await expectWitnessFail(checker, pinned(lockBidCase(C, { in0: BIG, in1: 0n, amount: U64_MAX, chg: 1n })));
    await expectWitnessFail(checker, pinned(lockBidCase(C, { in0: R - 100n, in1: 600n })));
  });

  test("lock: the E-2 opening is bound, and N is not a public signal", async () => {
    const opened = lock4(C, 83n, honest.v.ownerPk, 81n, 400n, 82n);
    assert.equal(honest.rows.lock, opened.lock);
    assert.ok(!honest.publics.includes(opened.N));
    for (const over of [{ ownerPk: 5n }, { ns: 82n }, { b: 83n }]) {
      const other = lockBidCase(C, over);
      assert.notEqual(other.rows.lock, honest.rows.lock);
      assert.equal(other.row.hCtx, honest.row.hCtx);
      await witness(checker, pinned(other));
      await expectWitnessFail(checker, pinned(other, { hOuts: honest.row.hOuts }));
    }
    const more = lockBidCase(C, { in0: 301n, amount: 401n });
    await witness(checker, pinned(more));
    await expectWitnessFail(checker, pinned(more, { hOuts: honest.row.hOuts }));
  });

  test("lock: a wrong roomField is refused, and the mutant opens one lock in two rooms", async () => {
    const other = lockBidCase(C, { roomField: 84n });
    assert.notEqual(other.rows.lock, honest.rows.lock);
    await expectWitnessFail(checker, pinned(other, { hOuts: honest.row.hOuts }));
    const free = mutant("room", "    L.field <== roomField;\n", "    L.field <== 0;\n");
    const lock = lock4(C, 0n, honest.v.ownerPk, 81n, 400n, 82n).lock;
    const hOuts = lockBidOuts(C, { ...honest.rows, lock });
    await witness(free, pinned(honest, { hOuts }));
    await witness(free, pinned(other, { hOuts }));
  });

  test("commit: a different v or s does not open the pinned bid commitment", async () => {
    assert.equal(honest.rows.commit, C.H([DOM.BID, 250n, 84n]));
    for (const over of [{ v: 249n }, { s: 85n }]) {
      const other = lockBidCase(C, over);
      await witness(checker, pinned(other));
      await expectWitnessFail(checker, pinned(other, { hOuts: honest.row.hOuts }));
    }
    const untagged = mutant("tag", "    commit.inputs[0] <== DOM_BID();\n", "    commit.inputs[0] <== 0;\n");
    const hOuts = lockBidOuts(C, { ...honest.rows, commit: C.H([0n, 250n, 84n]) });
    await expectWitnessFail(checker, pinned(honest, { hOuts }));
    await witness(untagged, pinned(honest, { hOuts }));
  });

  test("deposit covers the bid: v = amount passes, v = amount + 1 fails, the mutant lets it through", async () => {
    await expectOutputs(lockBidCase(C, { v: 400n }));
    const over = lockBidCase(C, { v: 401n });
    await expectWitnessFail(checker, pinned(over));
    await expectWitnessFail(checker, pinned(lockBidCase(C, { v: U64_MAX })));
    const uncovered = mutant("cover", "    cover.lo <== v;\n", "    cover.lo <== 0;\n");
    await witness(uncovered, pinned(over));
  });

  test("v = -1 passes the cover check alone, so the v range refuses it; the mutant accepts", async () => {
    const negative = lockBidCase(C, { v: R - 1n });
    assert.equal(negative.rows.commit, bidCommit(C, R - 1n, 84n));
    await expectWitnessFail(checker, pinned(negative));
    const unranged = mutant("vrange", "    vR.in <== v;\n", "    vR.in <== 0;\n");
    await witness(unranged, pinned(negative));
  });

  test("ranges: amount and chg at 2^64 or negative fail with conservation intact", async () => {
    const funded = { in0: U64_MAX, in1: U64_MAX };
    await expectOutputs(lockBidCase(C, { ...funded, amount: U64_MAX, chg: U64_MAX }));
    await expectWitnessFail(checker, pinned(lockBidCase(C, { ...funded, amount: BIG, chg: BIG - 2n })));
    await expectWitnessFail(checker, pinned(lockBidCase(C, { ...funded, amount: BIG - 2n, chg: BIG })));
    await expectWitnessFail(checker, pinned(lockBidCase(C, { amount: 600n, chg: R - 100n })));
    await expectWitnessFail(checker, pinned(lockBidCase(C, { amount: R - 100n, chg: 600n, v: 0n })));
  });

  test("change: a different chg, pkC or blind does not open the pinned change", async () => {
    for (const over of [{ pkC: 86n }, { bC: 87n }, { in0: 301n, chg: 101n }]) {
      const other = lockBidCase(C, over);
      assert.notEqual(other.rows.change, honest.rows.change);
      await witness(checker, pinned(other));
      await expectWitnessFail(checker, pinned(other, { hOuts: honest.row.hOuts }));
    }
  });

  test("conservation: inflating the lock or the change fails, and the mutant lets both through", async () => {
    const lockMore = lockBidCase(C, { amount: 401n });
    const changeMore = lockBidCase(C, { chg: 101n });
    await expectWitnessFail(checker, pinned(lockMore));
    await expectWitnessFail(checker, pinned(changeMore));
    const loose = mutant("cons", "    js.sumIns + publicAmount === amount + chg + lane.fee;\n", "");
    await witness(loose, pinned(lockMore));
    await witness(loose, pinned(changeMore));
  });

  test("relayer_fee = -1 cannot mint one coin of change, and the unranged mutant lets it through", async () => {
    const wrap = lockBidCase(C, { chg: 101n, relayer_fee: R - 1n });
    assert.equal(wrap.input.publicAmount, 1n);
    await expectWitnessFail(checker, pinned(wrap));
    const unranged = mutant("rf", "    rf.in <== relayer_fee;\n", "    rf.in <== 0;\n");
    await witness(unranged, pinned(wrap));
  });

  test("publicAmount is minus the relayer fee: a deposit-like or fee-free value fails", async () => {
    const mint = lockBidCase(C, { amount: 405n, publicAmount: 5n });
    const keepFee = lockBidCase(C, { relayer_fee: 7n, publicAmount: 0n });
    await expectWitnessFail(checker, pinned(mint));
    await expectWitnessFail(checker, pinned(keepFee));
    const untied = mutant("pub", "    publicAmount + relayer_fee === 0;\n", "");
    await witness(untied, pinned(mint));
    await witness(untied, pinned(keepFee));
  });

  test("fee base must be 0, and the mutant without that line takes a fee base", async () => {
    const idle = lockBidCase(C, { base: 100n });
    assert.deepEqual(idle.row, honest.row);
    const charged = lockBidCase(C, {
      base: 10_000n,
      bps: 1000n,
      feeMax: 10_000n,
      in0: 1000n,
      in1: 0n,
      amount: 0n,
      v: 0n,
      chg: 0n,
    });
    assert.equal(charged.fee.fee, 1000n);
    await expectWitnessFail(checker, pinned(idle));
    await expectWitnessFail(checker, pinned(charged));
    const based = mutant("base", "    base === 0;\n", "");
    await witness(based, pinned(idle));
    await witness(based, pinned(charged));
  });

  test("fee switch: fee 0 at bps 0 and at the 1000 bps cap, and 1001 bps is refused", async () => {
    for (const bps of [0n, 1000n]) {
      const c = lockBidCase(C, { bps, feeMin: 5n, feeMax: 50n });
      assert.equal(c.fee.fee, 0n);
      assert.equal(c.rows.fee_note, honest.rows.fee_note);
      await expectOutputs(c);
    }
    await expectWitnessFail(checker, pinned(lockBidCase(C, { bps: 1001n })));
  });

  test("hOuts binds the fee note, the ephemeral key and fee_ct; hCtx binds fee_commit and the room", async () => {
    const otherEph = lockBidCase(C, { eph: 5n });
    assert.notEqual(otherEph.rows.fee_note, honest.rows.fee_note);
    assert.equal(otherEph.row.hCtx, honest.row.hCtx);
    await witness(checker, pinned(otherEph));
    await expectWitnessFail(checker, pinned(otherEph, { hOuts: honest.row.hOuts }));
    for (const term of ["fee_note", "ephX", "ephY", "fee_ct"]) {
      const hOuts = lockBidOuts(C, { ...honest.rows, [term]: honest.rows[term] + 1n });
      await expectWitnessFail(checker, pinned(honest, { hOuts }));
    }
    const otherCfg = lockBidCase(C, { feeMin: 5n });
    assert.equal(otherCfg.row.hOuts, honest.row.hOuts);
    assert.notEqual(otherCfg.row.hCtx, honest.row.hCtx);
    await witness(checker, pinned(otherCfg));
    await expectWitnessFail(checker, pinned(otherCfg, { hCtx: honest.row.hCtx }));
    await expectWitnessFail(checker, pinned(honest, { fee_commit: honest.input.fee_commit + 1n }));
    const otherRoom = lockBidCase(C, { roomField: 84n });
    await expectWitnessFail(checker, pinned(otherRoom, { hCtx: honest.row.hCtx }));
    const roomless = mutant("ctx", "    hc.inputs[0] <== roomField;\n", "    hc.inputs[0] <== 0;\n");
    const hCtx = lockBidCtx(C, 0n, honest.fee.fee_commit, 0n);
    await witness(roomless, pinned(honest, { hCtx }));
    await witness(roomless, pinned(otherRoom, { hCtx }));
  });

  test("hCtx binds relayer_fee: fee 7 matches a payout of 7, and a fee 0 witness does not", async () => {
    const seven = lockBidCase(C, CASES.relayer_fee_7);
    const zero = lockBidCase(C);
    const paid7 = lockBidCtx(C, 83n, seven.fee.fee_commit, 7n);
    const paid0 = lockBidCtx(C, 83n, seven.fee.fee_commit, 0n);
    assert.equal(seven.input.publicAmount, R - 7n);
    assert.equal(seven.row.hCtx, paid7);
    assert.equal(zero.row.hCtx, paid0);
    assert.notEqual(paid7, paid0);
    await expectOutputs(seven);
    await expectOutputs(zero);
    await expectWitnessFail(checker, pinned(seven, { hCtx: paid0 }));
    await expectWitnessFail(checker, pinned(zero, { hCtx: paid7 }));
    await expectWitnessFail(checker, pinned(zero, { publicAmount: publicAmountFor(7n) }));
    const unbound = mutant("fee", "    hc.inputs[2] <== relayer_fee;\n", "    hc.inputs[2] <== 7;\n");
    await witness(unbound, pinned(zero, { hCtx: paid7 }));
  });

  test("a local dev Groth16 proof verifies with 7 publics in order, and a changed public does not", async () => {
    const proved = await proveBig(built, honest.input);
    assert.equal(proved.ok, true);
    assert.equal(proved.nPublic, 7);
    assert.deepEqual(proved.publicSignals.map(BigInt), honest.publics);
    for (let i = 0; i < 7; i++) {
      const tampered = [...proved.publicSignals];
      tampered[i] = String(BigInt(tampered[i]) + 1n);
      assert.equal(proved.verifyWith(tampered), false, PUBLIC_ORDER[i]);
    }
  });
});
