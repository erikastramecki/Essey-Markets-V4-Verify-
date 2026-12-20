import { readFileSync, rmSync } from "node:fs";
import { join } from "node:path";
import { before, describe, test } from "node:test";
import assert from "node:assert/strict";
import { DOM, R, commitmentOf, loadCrypto, nullifierOf, pkOf } from "../../../scripts/v3/spikes/crypto.mjs";
import { domainReturn, fixtureDoc, loadFixtures, poseidonArities } from "../joinsplit/harness.mjs";
import {
  KIND,
  OUTPUTS,
  PUBLIC_ORDER,
  flatHasWitness,
  lenderRecover,
  loanRepayCase,
  loanRepayCases,
  repayCtx,
} from "../loan_repay/ref.mjs";
import { BUILD, CIR, compile, expectWitnessFail, signal, witness, writeText } from "./kit.mjs";

const MAIN = join(CIR, "loan_repay/loan_repay.circom");
const FIXTURES = join(CIR, "loan_repay/fixtures.json");
const MAIN_LINE = "\ncomponent main {public [root, n0, n1]} = LoanRepay(20);\n";
const CONSERVATION = "    js.sumIns === owed + lane.fee + cAmt + relayer_fee;\n";
const U64_MAX = (1n << 64n) - 1n;
const FLAT50 = { bps: 1n, feeMin: 50n, feeMax: 50n };
const SCALARS = [
  "root",
  "n0",
  "n1",
  "principal",
  "rate",
  "owed",
  "maturity_s",
  "borrowerPk",
  "lenderPk",
  "encX",
  "encY",
  "salt_t",
  "eL",
  "cAmt",
  "cPk",
  "cBlind",
  "padPk",
  "padBlind",
  "relayer_fee",
  "extHash",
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
template LoanRepayCheck(levels) {
${decl.join("\n")}
${PAIRS.map((s) => `    signal input ${s}[2];`).join("\n")}
    signal input inPathElements[2][levels];

    component c = LoanRepay(levels);
${wire.join("\n")}
    for (var i = 0; i < 2; i++) {
${PAIRS.map((s) => `        c.${s}[i] <== ${s}[i];`).join("\n")}
        for (var j = 0; j < levels; j++) c.inPathElements[i][j] <== inPathElements[i][j];
    }
${pin.join("\n")}
}

component main {public [${PUBLIC_ORDER.join(", ")}]} = LoanRepayCheck(20);
`;
}

function compileChecker(name, src) {
  const file = join(CIR, `loan_repay/_mutant_${name}.circom`);
  writeText(file, checkerSource(src));
  try {
    return compile(file, join(BUILD, `loan_repay_${name}`));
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

describe("A11 LoanRepay", { timeout: 900_000 }, () => {
  let C;
  let src;
  let built;
  let checker;
  let honest;

  const mutant = (name, from, to) => compileChecker(name, mutate(src, from, to));

  async function expectOutputs(c) {
    const w = await witness(built, c.input);
    for (const name of OUTPUTS) assert.equal(signal(built, w, name), c.row[name], name);
    await witness(checker, pinned(c));
  }

  before(async () => {
    C = await loadCrypto();
    src = readFileSync(MAIN, "utf8");
    built = compile(MAIN, join(BUILD, "loan_repay"));
    checker = compileChecker("check", src);
    honest = loanRepayCase(C);
  });

  test("limits: 8 publics, Poseidon arity at most 16, under 2^17 constraints, no division", () => {
    assert.equal(built.counts.publicInputs, 3);
    assert.equal(built.counts.publicOutputs, 5);
    assert.equal(built.counts.nPublic, 8);
    assert.equal(checker.counts.nPublic, 8);
    assert.ok(built.counts.total < 2 ** 17, JSON.stringify(built.counts));
    const code = src.replace(/\/\/.*$/gm, "");
    assert.deepEqual(
      [...code.matchAll(/Poseidon\((\d+)\)/g)].map((m) => Number(m[1])),
      [2, 10],
    );
    const arities = poseidonArities(MAIN);
    assert.ok(Math.max(...arities) <= 16, String(arities));
    assert.equal(/DivRem|<--|\//.test(code.replace(/include "[^"]+";/g, "")), false);
    const lane = readFileSync(join(CIR, "lib/fee_flat.circom"), "utf8").replace(/\/\/.*$/gm, "");
    assert.equal(/DivRem|<--/.test(lane), false);
    assert.equal(domainReturn("DOM_A3"), DOM.A3);
    assert.equal(domainReturn("DOM_LBLIND"), DOM.LBLIND);
    console.log("A11 constraints", {
      loanRepay: built.counts,
      checker: checker.counts,
      maxPoseidonArity: Math.max(...arities),
      widthRule: "FeeFlat: no division; the rate cap compares 78-bit values",
    });
  });

  test("the committed fixtures are what the reference produces, and the circuit agrees", async () => {
    const cases = loanRepayCases(C);
    assert.deepEqual(loadFixtures(FIXTURES), fixtureDoc("loan_repay", KIND, PUBLIC_ORDER, cases));
    for (const [name, c] of Object.entries(cases)) {
      const w = await witness(built, c.input);
      OUTPUTS.forEach((out, i) => assert.equal(signal(built, w, out), c.publics[i], `${name} ${out}`));
      assert.deepEqual(c.publics.slice(5), [c.input.root, c.input.n0, c.input.n1], name);
      assert.equal(c.publics[4], repayCtx(C, c.move), name);
    }
  });

  test("a repay pays the lender exactly owed, and the lender recovers the note from repay_eph", async () => {
    await expectOutputs(honest);
    const blind = lenderRecover(C, honest.v.encSk, honest.move.eLx, honest.move.eLy);
    assert.equal(blind, honest.lender.blind);
    assert.equal(honest.row.lender_note, C.H([500n, pkOf(C, 61n), blind]));
    assert.notEqual(lenderRecover(C, 7n, honest.move.eLx, honest.move.eLy), blind);
    assert.equal(honest.row.hCtx, repayCtx(C, honest.move));
  });

  test("a single-note repay with a zero dummy input, and zero change, are accepted", async () => {
    const c = loanRepayCase(C, { in0: 600n, in1: 0n });
    c.input.inPathElements[1] = c.input.inPathElements[1].map((x) => x + 7n);
    await expectOutputs(c);
    const exact = loanRepayCase(C, { in0: 500n, in1: 0n });
    assert.equal(exact.input.cAmt, 0n);
    await expectOutputs(exact);
    const bad = loanRepayCase(C);
    bad.input.inPathElements[1] = bad.input.inPathElements[1].map((x) => x + 7n);
    await expectWitnessFail(checker, pinned(bad));
  });

  test("flat fee: F at any live bps from owed = 10 F up, 0 at bps 0, no witness under 10 F or for a rate config", async () => {
    const off = loanRepayCase(C, { bps: 0n, feeMin: 5n, feeMax: 50n });
    assert.equal(off.fee.fee, 0n);
    assert.equal(off.input.cAmt, 100n);
    await expectOutputs(off);
    const flat = loanRepayCase(C, FLAT50);
    assert.equal(flat.fee.fee, 50n);
    assert.equal(flat.input.cAmt, 50n);
    assert.equal(flat.row.lender_note, honest.row.lender_note);
    await expectOutputs(flat);
    const top = loanRepayCase(C, { ...FLAT50, bps: 1000n });
    assert.equal(top.row.fee_note, flat.row.fee_note);
    assert.notEqual(top.row.hCtx, flat.row.hCtx);
    await expectOutputs(top);
    const wide = loanRepayCase(C, { ...FLAT50, in0: 1_000_000n, owed: 900_000n, principal: 800_000n });
    assert.equal(wide.fee.fee, 50n);
    await expectOutputs(wide);
    const under = loanRepayCase(C, { bps: 1n, feeMin: 51n, feeMax: 51n });
    assert.equal(flatHasWitness({ base: 500n, bps: 1n, feeMin: 51n, feeMax: 51n }), false);
    await expectWitnessFail(checker, pinned(under));
    await expectWitnessFail(checker, pinned(loanRepayCase(C, { bps: 37n, feeMin: 7n, feeMax: 50n })));
    await expectWitnessFail(checker, pinned(loanRepayCase(C, { ...FLAT50, bps: 1001n })));
    await expectWitnessFail(checker, pinned(flat, { q: 1n }));
    await expectWitnessFail(checker, pinned(flat, { r: 1n }));
  });

  test("fee on top: a witness that keeps the fee as change fails, and the mutant lets it through", async () => {
    const kept = loanRepayCase(C, { ...FLAT50, cAmt: 100n });
    assert.equal(kept.fee.fee, 50n);
    await expectWitnessFail(checker, pinned(kept));
    const free = mutant("fee", CONSERVATION, "    js.sumIns === owed + cAmt + relayer_fee;\n");
    await witness(free, pinned(kept));
  });

  test("fee base is owed: a base raised to pass the 10% rule fails, and the mutant lets it through", async () => {
    const raised = loanRepayCase(C, { ...FLAT50, owed: 400n, base: 500n });
    assert.equal(raised.fee.fee, 50n);
    assert.equal(raised.input.cAmt, 150n);
    await expectWitnessFail(checker, pinned(raised));
    await expectWitnessFail(checker, pinned(loanRepayCase(C, { base: 499n })));
    const loose = mutant("base", "    base === owed;\n", "");
    await witness(loose, pinned(raised));
  });

  test("the lane is on: a mutant that switches it off lets a flat-fee repay through with no fee", async () => {
    const free = loanRepayCase(C, { ...FLAT50, cAmt: 100n });
    const zero = loanRepayCase(C, { ...FLAT50, bps: 0n });
    free.row.fee_note = zero.row.fee_note;
    free.row.hCtx = repayCtx(C, { ...free.move, fee_ct: zero.move.fee_ct });
    await expectWitnessFail(checker, pinned(free));
    const off = mutant("on", "    lane.on <== 1;\n", "    lane.on <== 0;\n");
    await witness(off, pinned(free));
  });

  test("conservation: extra change or a short input fails, and the mutant lets both through", async () => {
    const more = loanRepayCase(C, { cAmt: 101n });
    const short = loanRepayCase(C, { in0: 399n, cAmt: 100n });
    await expectWitnessFail(checker, pinned(more));
    await expectWitnessFail(checker, pinned(short));
    const loose = mutant("cons", CONSERVATION, "");
    await witness(loose, pinned(more));
    await witness(loose, pinned(short));
  });

  test("relayer_fee = -1 cannot fund extra change, and the unranged mutant lets it through", async () => {
    const wrap = loanRepayCase(C, { cAmt: 101n, relayer_fee: R - 1n });
    await expectWitnessFail(checker, pinned(wrap));
    const loose = mutant("rf", "    rf.in <== relayer_fee;\n", "    rf.in <== 0;\n");
    await witness(loose, pinned(wrap));
  });

  test("ranges: owed, cAmt and relayer_fee at 2^64 or negative fail with conservation intact", async () => {
    const big = 1n << 64n;
    const funded = { in0: U64_MAX, in1: U64_MAX };
    await expectOutputs(loanRepayCase(C, { ...funded, owed: U64_MAX, cAmt: U64_MAX }));
    await expectWitnessFail(checker, pinned(loanRepayCase(C, { ...funded, owed: big, cAmt: big - 2n })));
    await expectWitnessFail(checker, pinned(loanRepayCase(C, { ...funded, owed: big - 2n, cAmt: big })));
    await expectWitnessFail(
      checker,
      pinned(loanRepayCase(C, { ...funded, owed: big - 2n, cAmt: 0n, relayer_fee: big })),
    );
    await expectWitnessFail(checker, pinned(loanRepayCase(C, { owed: R - 100n, cAmt: 700n })));
    await expectWitnessFail(checker, pinned(loanRepayCase(C, { owed: 700n, cAmt: R - 100n })));
  });

  test("terms: every field of the opening moves hCtx, so another loan's terms_commit refuses it", async () => {
    const others = [
      { principal: 1001n },
      { rate: 501n },
      { maturity_s: 1_700_000_001n },
      { borrowerSk: 59n },
      { lenderSk: 58n },
      { encSk: 7n },
      { salt_t: 63n },
      { owed: 499n },
    ];
    for (const over of others) {
      const c = loanRepayCase(C, over);
      assert.notEqual(c.move.terms_commit, honest.move.terms_commit, JSON.stringify(Object.keys(over)));
      await witness(checker, pinned(c));
      await expectWitnessFail(checker, pinned(c, { hCtx: honest.row.hCtx }));
    }
  });

  test("underpaying: owed 1 against the loan's hCtx fails, and the mutants without the binding accept", async () => {
    const one = loanRepayCase(C, { owed: 1n });
    assert.equal(one.input.cAmt, 599n);
    await expectWitnessFail(checker, pinned(one, { hCtx: honest.row.hCtx }));
    const noOwed = mutant("owed", "    terms.owed <== owed;\n", "    terms.owed <== 500;\n");
    await witness(noOwed, pinned(one, { hCtx: honest.row.hCtx }));
    const noTerms = mutant("terms", "    hc.inputs[1] <== terms.terms;\n", "    hc.inputs[1] <== 0;\n");
    const hCtx = repayCtx(C, { ...honest.move, terms_commit: 0n });
    await witness(noTerms, pinned(honest, { hCtx }));
    await witness(noTerms, pinned(one, { hCtx }));
  });

  test("lender note: another amount, key or blind does not open it, and each mutant does", async () => {
    const { lenderPk } = honest.terms;
    const { blind } = honest.lender;
    const zeroAmt = pinned(honest, { lender_note: C.H([0n, lenderPk, blind]) });
    const toPayer = pinned(honest, { lender_note: C.H([500n, honest.v.cPk, blind]) });
    const openBlind = pinned(honest, { lender_note: C.H([500n, lenderPk, C.H([DOM.LBLIND, 0n])]) });
    for (const bad of [zeroAmt, toPayer, openBlind]) await expectWitnessFail(checker, bad);
    await witness(mutant("lamt", "    ln.amount <== owed;\n", "    ln.amount <== 0;\n"), zeroAmt);
    await witness(mutant("lpk", "    ln.pk <== lenderPk;\n", "    ln.pk <== cPk;\n"), toPayer);
    await witness(
      mutant("lblind", "    rL.inputs[1] <== blind.Sx;\n", "    rL.inputs[1] <== 0;\n"),
      openBlind,
    );
  });

  test("ECDH: another eL moves the note and hCtx, and the mutant hides the ephemeral from hCtx", async () => {
    const other = loanRepayCase(C, { eL: 7n });
    assert.notEqual(other.row.lender_note, honest.row.lender_note);
    assert.notEqual(other.row.hCtx, honest.row.hCtx);
    await expectOutputs(other);
    await expectWitnessFail(checker, pinned(other, { lender_note: honest.row.lender_note }));
    await expectWitnessFail(checker, pinned(other, { hCtx: honest.row.hCtx }));
    const stale = repayCtx(C, { ...other.move, eLx: honest.move.eLx });
    await expectWitnessFail(checker, pinned(other, { hCtx: stale }));
    const loose = mutant("eph", "    hc.inputs[3] <== blind.Ex;\n", "    hc.inputs[3] <== 0;\n");
    const hidden = (c) => pinned(c, { hCtx: repayCtx(C, { ...c.move, eLx: 0n }) });
    await witness(loose, hidden(other));
    const flipped = loanRepayCase(C, { eL: 7n });
    flipped.move.eLy = honest.move.eLy;
    await expectWitnessFail(checker, pinned(flipped, { hCtx: repayCtx(C, flipped.move) }));
  });

  test("ECDH: eL = 0, an identity, low-order or off-curve lender key are refused by the gadget", async () => {
    await expectWitnessFail(built, { ...honest.input, eL: 0n });
    await expectWitnessFail(built, { ...honest.input, encX: 0n, encY: 1n });
    await expectWitnessFail(built, { ...honest.input, encX: 0n, encY: R - 1n });
    await expectWitnessFail(built, { ...honest.input, encX: honest.input.encX + 1n });
    await witness(built, honest.input);
  });

  test("change and pad: other openings fail, and a pad with value 1 passes only on the mutant", async () => {
    await expectWitnessFail(checker, pinned(honest, { cPk: 64n }));
    await expectWitnessFail(checker, pinned(honest, { cBlind: 65n }));
    const more = loanRepayCase(C, { in0: 401n });
    assert.equal(more.input.cAmt, 101n);
    await witness(checker, pinned(more));
    await expectWitnessFail(checker, pinned(more, { change: honest.row.change }));
    await expectWitnessFail(checker, pinned(honest, { padPk: 66n }));
    await expectWitnessFail(checker, pinned(honest, { padBlind: 67n }));
    const minted = pinned(honest, { pad: C.H([1n, 65n, 66n]) });
    await expectWitnessFail(checker, minted);
    await witness(mutant("pad", "    pd.amount <== 0;\n", "    pd.amount <== 1;\n"), minted);
  });

  test("hCtx binds extHash, fee_commit, fee_ct and the fee ephemeral key", async () => {
    await expectWitnessFail(checker, pinned(honest, { extHash: 68n }));
    const otherCfg = loanRepayCase(C, { feeMin: 5n });
    assert.equal(otherCfg.row.fee_note, honest.row.fee_note);
    assert.notEqual(otherCfg.row.hCtx, honest.row.hCtx);
    await witness(checker, pinned(otherCfg));
    await expectWitnessFail(checker, pinned(otherCfg, { hCtx: honest.row.hCtx }));
    const otherEph = loanRepayCase(C, { eph: 5n });
    assert.notEqual(otherEph.row.fee_note, honest.row.fee_note);
    await expectWitnessFail(checker, pinned(otherEph, { hCtx: honest.row.hCtx }));
    await expectWitnessFail(checker, pinned(otherEph, { fee_note: honest.row.fee_note }));
    await expectWitnessFail(checker, pinned(honest, { fee_commit: honest.input.fee_commit + 1n }));
    const noCt = pinned(honest, { hCtx: repayCtx(C, { ...honest.move, fee_ct: 0n }) });
    await expectWitnessFail(checker, noCt);
    await witness(mutant("ct", "    hc.inputs[7] <== lane.fee_ct;\n", "    hc.inputs[7] <== 0;\n"), noCt);
  });

  test("hCtx binds relayer_fee: fee 7 matches a payout of 7, and a fee 0 witness does not", async () => {
    const seven = loanRepayCase(C, { relayer_fee: 7n });
    const cheat = loanRepayCase(C, { relayer_fee: 0n, paidRelayerFee: 7n });
    assert.equal(seven.input.cAmt, 93n);
    assert.equal(cheat.input.cAmt, 100n);
    assert.equal(cheat.move.relayer_fee, 7n);
    const paid7 = repayCtx(C, cheat.move);
    assert.equal(seven.row.hCtx, paid7);
    assert.notEqual(cheat.row.hCtx, paid7);
    await expectOutputs(seven);
    await expectOutputs(cheat);
    await expectWitnessFail(checker, pinned(cheat, { hCtx: paid7 }));
    await expectWitnessFail(checker, pinned(seven, { hCtx: cheat.row.hCtx }));
    const loose = mutant("rfctx", "    hc.inputs[9] <== relayer_fee;\n", "    hc.inputs[9] <== 7;\n");
    await witness(loose, pinned(cheat, { hCtx: paid7 }));
  });

  test("join-split: wrong key, root, nullifier, a non-member, 2^64 in, and one note twice fail", async () => {
    const otherKey = respend(C, loanRepayCase(C), 0, { inPrivateKey: 9n });
    assert.notEqual(otherKey.input.n0, honest.input.n0);
    await expectWitnessFail(checker, pinned(otherKey));
    const outside = respend(C, loanRepayCase(C), 0, { inBlinding: 99n });
    await expectWitnessFail(checker, pinned(outside));
    await expectWitnessFail(checker, pinned(honest, { root: honest.input.root + 1n }));
    await expectWitnessFail(checker, pinned(honest, { n0: honest.input.n0 + 1n }));
    await expectWitnessFail(checker, pinned(honest, { n1: honest.input.n1 + 1n }));
    const big = loanRepayCase(C, { in0: 1n << 64n, in1: 0n, owed: U64_MAX, cAmt: 1n });
    await expectWitnessFail(checker, pinned(big));
    const twice = loanRepayCase(C, { in0: 400n, in1: 200n, cAmt: 300n });
    for (const k of [...PAIRS, "inPathElements"]) twice.input[k][1] = twice.input[k][0];
    twice.input.n1 = twice.input.n0;
    await expectWitnessFail(checker, pinned(twice));
  });
});
