import { readFileSync, rmSync } from "node:fs";
import { join } from "node:path";
import { before, describe, test } from "node:test";
import assert from "node:assert/strict";
import {
  DOM,
  R,
  commitmentOf,
  loadCrypto,
  lock4,
  nullifierOf,
  point,
} from "../../../scripts/v3/spikes/crypto.mjs";
import { domainReturn, fixtureDoc, loadFixtures, poseidonArities } from "../joinsplit/harness.mjs";
import {
  FIXTURE_CASES,
  OUTPUTS,
  PAIRS,
  PUBLIC_ORDER,
  SCALARS,
  VERIFIER_KIND,
  loanOfferCase,
  loanOfferCtx,
  loanOfferFixtures,
} from "../loan_offer/ref.mjs";
import { BUILD, CIR, compile, expectWitnessFail, signal, witness, writeText } from "./kit.mjs";

const MAIN = join(CIR, "loan_offer/loan_offer.circom");
const FIXTURES = join(CIR, "loan_offer/fixtures.json");
const MAIN_LINE = "\ncomponent main {public [root, n0, n1]} = LoanOffer(20);\n";
const U64_MAX = (1n << 64n) - 1n;
const BIG = 1n << 64n;
const HINTS = ["encPrimeX", "encPrimeY"];
const TIMES_8 = "    d3.xout === encX;\n    d3.yout === encY;\n";
const SMALL_ORDERS = [8n, 4n, 8n, 2n, 8n, 4n, 8n];

function powMod(base, exp, m) {
  let out = 1n;
  for (let b = base % m, e = exp; e > 0n; e >>= 1n, b = (b * b) % m) if (e & 1n) out = (out * b) % m;
  return out;
}

// Q8 = l * Generator has order 8 because the curve has 8 * l points; k * Q8 for k = 1..7 is every
// small-order point but the identity. A mixed point is the honest key plus one of them.
function encPoints(C, honestSk) {
  const { baby } = C;
  const l = baby.subOrder;
  const xy = (p) => [baby.F.toObject(p[0]), baby.F.toObject(p[1])];
  const times = (p, k) => baby.mulPointEscalar(p, k);
  const isIdentity = (p) => xy(p).join() === "0,1";
  const q8 = times(baby.Generator, l);
  const honest = point(C, honestSk).point;
  const small = [1n, 2n, 3n, 4n, 5n, 6n, 7n].map((k) => times(q8, k));
  const mixed = small.map((t) => baby.addPoint(honest, t));
  const inv8 = powMod(8n, l - 2n, l);
  return { baby, l, xy, times, isIdentity, honest, small, mixed, inv8 };
}

function hintedSource(src) {
  return HINTS.reduce(
    (out, name, i) =>
      mutate(out, `signal ${name} <-- mulByInv8Coord(encX, encY, ${i});`, `signal input ${name};`),
    src,
  );
}

function checkerSource(src, hints) {
  assert.ok(src.endsWith(MAIN_LINE), "main line anchor");
  const body = src.slice(0, -MAIN_LINE.length);
  const decl = [...OUTPUTS, ...SCALARS, ...hints].map((s) => `    signal input ${s};`);
  const wire = [...SCALARS, ...hints].map((s) => `    c.${s} <== ${s};`);
  const pin = OUTPUTS.map((s) => `    c.${s} === ${s};`);
  return `${body}
template LoanOfferCheck(levels) {
${decl.join("\n")}
${PAIRS.map((s) => `    signal input ${s}[2];`).join("\n")}
    signal input inPathElements[2][levels];

    component c = LoanOffer(levels);
${wire.join("\n")}
    for (var i = 0; i < 2; i++) {
${PAIRS.map((s) => `        c.${s}[i] <== ${s}[i];`).join("\n")}
        for (var j = 0; j < levels; j++) c.inPathElements[i][j] <== inPathElements[i][j];
    }
${pin.join("\n")}
}

component main {public [${PUBLIC_ORDER.join(", ")}]} = LoanOfferCheck(20);
`;
}

function compileChecker(name, src, hints = []) {
  const file = join(CIR, `loan_offer/_mutant_${name}.circom`);
  writeText(file, checkerSource(src, hints));
  try {
    return compile(file, join(BUILD, `a09-loan-offer-${name}`));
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

describe("A09 LoanOffer", { timeout: 900_000 }, () => {
  let C;
  let src;
  let built;
  let checker;
  let honest;
  let E;
  let loose8;

  const make = (over) => loanOfferCase(C, over);
  const refuses = (c, over) => expectWitnessFail(checker, pinned(c, over));
  const mutant = (name, from, to) => compileChecker(name, mutate(src, from, to));
  const withKey = (p) => make({ encX: E.xy(p)[0], encY: E.xy(p)[1] });
  const hinted = (name, from, to) => compileChecker(name, mutate(hintedSource(src), from, to), HINTS);
  const hint = (p) => ({ encPrimeX: E.xy(p)[0], encPrimeY: E.xy(p)[1] });
  const without8 = () => (loose8 ??= mutant("sub8", TIMES_8, ""));
  const ctxWith = (c, over, paidFee = c.v.relayer_fee) => loanOfferCtx(C, { ...c.move, ...over }, paidFee);

  async function expectOutputs(c) {
    const w = await witness(built, c.input);
    for (const name of OUTPUTS) assert.equal(signal(built, w, name), c.row[name], name);
    await witness(checker, pinned(c));
  }

  before(async () => {
    C = await loadCrypto();
    src = readFileSync(MAIN, "utf8");
    built = compile(MAIN, join(BUILD, "a09-loan-offer"));
    checker = compileChecker("check", src);
    honest = make();
    E = encPoints(C, honest.v.encSk);
  });

  test("limits: 7 publics, Poseidon arity at most 16, under 2^17 constraints, domains match", () => {
    assert.equal(built.counts.publicInputs, 3);
    assert.equal(built.counts.publicOutputs, 4);
    assert.equal(built.counts.nPublic, 7);
    assert.equal(checker.counts.nPublic, 7);
    assert.ok(built.counts.nPublic <= 8);
    assert.ok(built.counts.total < 2 ** 17, JSON.stringify(built.counts));
    const own = [...src.replace(/\/\/.*$/gm, "").matchAll(/Poseidon\((\d+)\)/g)].map((m) => Number(m[1]));
    assert.deepEqual(own, [6, 2, 5, 3, 10]);
    const arities = poseidonArities(MAIN);
    assert.ok(Math.max(...arities) <= 16, String(arities));
    for (const name of ["A1", "OFFER", "ROUND", "LOCK", "LNULL"]) {
      assert.equal(DOM[name], domainReturn(`DOM_${name}`), name);
    }
    console.log("A09 constraints", {
      loanOffer: built.counts,
      checker: checker.counts,
      maxPoseidonArity: Math.max(...arities),
    });
  });

  test("the committed fixtures are what the reference produces", () => {
    const doc = fixtureDoc("loan_offer", VERIFIER_KIND, PUBLIC_ORDER, loanOfferFixtures(C));
    assert.deepEqual(loadFixtures(FIXTURES), doc);
  });

  test("every fixture satisfies the circuit and yields the reference outputs", async () => {
    for (const [name, over] of Object.entries(FIXTURE_CASES)) {
      const c = make(over);
      assert.equal(c.fee.fee, 0n, name);
      await expectOutputs(c);
    }
    assert.equal(make(FIXTURE_CASES.refi_round_1).row.change, honest.row.change);
    assert.notEqual(make(FIXTURE_CASES.refi_round_1).row.lock, honest.row.lock);
  });

  test("a1_rate_gt_max_fails, and the mutant without the comparison takes rate 1001 over max 1000", async () => {
    const over = make({ rate_bps: 1001n });
    await refuses(over);
    await refuses(make({ rate_bps: 1n, max_rate_bps: 0n }));
    await witness(mutant("le", "    le.out === 1;\n", ""), pinned(over));
  });

  test("rate_bps = -1 passes the comparison alone, and only its 14-bit range refuses it", async () => {
    const negative = make({ rate_bps: R - 1n, max_rate_bps: 100n });
    await refuses(negative);
    await refuses(make({ rate_bps: 16_384n, max_rate_bps: 16_383n }));
    await witness(mutant("rate", "    rateR.in <== rate_bps;\n", "    rateR.in <== 0;\n"), pinned(negative));
  });

  test("max_rate_bps of 2^14 is refused by its range, and the unranged mutant takes it", async () => {
    const wide = make({ max_rate_bps: 16_384n });
    await refuses(wide);
    await refuses(make({ max_rate_bps: R - 1n }));
    await witness(mutant("max", "    maxR.in <== max_rate_bps;\n", "    maxR.in <== 0;\n"), pinned(wide));
  });

  test("principal 0 is refused, and the mutant without the non-zero check locks nothing", async () => {
    const empty = make({ principal: 0n, cAmt: 1000n });
    await refuses(empty);
    await witness(mutant("nz", "    nz.out === 0;\n", ""), pinned(empty));
  });

  test("ranges: principal, cAmt and relayer_fee at 2^64 or negative fail with conservation intact", async () => {
    const funded = { in0: U64_MAX, in1: 2n };
    await expectOutputs(make({ ...funded, principal: U64_MAX, cAmt: 2n }));
    await refuses(make({ ...funded, principal: BIG, cAmt: 1n }));
    await refuses(make({ ...funded, principal: 1n, cAmt: BIG }));
    await refuses(make({ ...funded, principal: 1n, cAmt: 0n, relayer_fee: BIG }));
    await refuses(make({ principal: R - 100n, cAmt: 1100n }));
    await refuses(make({ principal: 1100n, cAmt: R - 100n }));
  });

  test("relayer_fee = -1 cannot fund extra change, and the unranged mutant lets it through", async () => {
    const wrap = make({ cAmt: 401n, relayer_fee: R - 1n });
    await refuses(wrap);
    await witness(mutant("rf", "    rf.in <== relayer_fee;\n", "    rf.in <== 0;\n"), pinned(wrap));
  });

  test("a1_overspend_fails: a larger lock or change fails, and the mutant lets both through", async () => {
    const lockMore = make({ principal: 601n });
    const changeMore = make({ cAmt: 401n });
    await refuses(lockMore);
    await refuses(changeMore);
    await refuses(make({ relayer_fee: 1n }));
    const free = mutant("cons", "    js.sumIns === principal + cAmt + lane.fee + relayer_fee;\n", "");
    await witness(free, pinned(lockMore));
    await witness(free, pinned(changeMore));
  });

  test("a1_lock_amount_ne_principal_fails: the lock holds the request's principal and no other amount", async () => {
    const { lenderPk, ns, b } = honest.v;
    const lock = lock4(C, honest.move.lock_field, lenderPk, ns, 601n, b).lock;
    await refuses(honest, { lock });
    const loose = mutant("amt", "    L.amount <== principal;\n", "    L.amount <== principal + 1;\n");
    await witness(loose, pinned(honest, { lock }));
  });

  test("a1_wrong_req_commit_fails: every request field moves hCtx, and the mutant drops the request", async () => {
    for (const k of ["term_ms", "borrowerPk", "collNote0", "salt_req", "max_rate_bps"]) {
      await refuses(honest, { [k]: honest.input[k] + 1n });
    }
    const more = make({ principal: 601n, in0: 701n });
    await witness(checker, pinned(more));
    assert.equal(ctxWith(more, { req_commit: honest.move.req_commit }), honest.row.hCtx);
    await refuses(more, { hCtx: honest.row.hCtx });
    const unbound = mutant("req", "    hc.inputs[1] <== req.out;\n", "    hc.inputs[1] <== 0;\n");
    const hCtx = ctxWith(honest, { req_commit: 0n });
    await witness(unbound, pinned(honest, { hCtx }));
    await witness(unbound, pinned(honest, { hCtx, term_ms: honest.input.term_ms + 1n }));
  });

  test("a1_wrong_lockfield_fails: another round or loan key moves the lock and hCtx", async () => {
    const { lenderPk, ns, b, principal } = honest.v;
    for (const other of [make({ round: 1n }), make({ loanKey: 44n })]) {
      await witness(checker, pinned(other));
      assert.notEqual(other.move.lock_field, honest.move.lock_field);
      await refuses(other, { lock: honest.row.lock });
      await refuses(other, { hCtx: honest.row.hCtx });
    }
    const other = make({ round: 1n });
    const noCtx = mutant("lfctx", "    hc.inputs[2] <== lf.out;\n", "    hc.inputs[2] <== 0;\n");
    const hCtx = ctxWith(honest, { lock_field: 0n });
    assert.equal(hCtx, ctxWith(other, { lock_field: 0n }));
    await witness(noCtx, pinned(honest, { hCtx }));
    await witness(noCtx, pinned(other, { hCtx }));
    const noField = mutant("lflock", "    L.field <== lf.out;\n", "    L.field <== 0;\n");
    const lock = lock4(C, 0n, lenderPk, ns, principal, b).lock;
    await witness(noField, pinned(honest, { lock }));
    await witness(noField, pinned(other, { lock }));
  });

  test("offerCommit binds rate, salt, lenderPk and the enc key into hCtx", async () => {
    await refuses(honest, { rate_bps: 499n });
    await refuses(honest, { salt: 48n });
    const otherEnc = make({ encSk: 7n });
    await witness(checker, pinned(otherEnc));
    await refuses(otherEnc, { hCtx: honest.row.hCtx });
    const otherLender = make({ lenderSk: 45n });
    await witness(checker, pinned(otherLender));
    await refuses(otherLender, { hCtx: honest.row.hCtx });
    await refuses(otherLender, { lock: honest.row.lock });
    const unbound = mutant("offer", "    hc.inputs[3] <== offer.out;\n", "    hc.inputs[3] <== 0;\n");
    const hCtx = ctxWith(honest, { offer_commit: 0n });
    await witness(unbound, pinned(honest, { hCtx }));
    await witness(unbound, pinned(honest, { hCtx, rate_bps: 499n, salt: 48n }));
  });

  test("a1_enc_not_on_curve_fails, and 8 * P' = enc with P' on the curve refuses it without BabyCheck(enc)", async () => {
    const offCurve = make({ encY: point(C, 6n)[1] + 1n });
    await refuses(offCurve);
    const loose = mutant(
      "curve",
      "    on.x <== encX;\n    on.y <== encY;\n",
      "    on.x <== 0;\n    on.y <== 1;\n",
    );
    await expectWitnessFail(loose, pinned(offCurve));
  });

  test("a1_enc_identity_fails, and the mutant without NotIdentity takes it past the subgroup check", async () => {
    const identity = make({ encX: 0n, encY: 1n });
    await refuses(identity);
    await witness(mutant("ident", "    id.x <== encX;\n", "    id.x <== 1;\n"), pinned(identity));
  });

  test("the 7 small-order points and the 7 mixed points are on the curve and outside the prime-order subgroup", () => {
    const { baby, l, xy, times, isIdentity } = E;
    assert.equal(baby.order, 8n * l);
    assert.deepEqual(
      E.small.map((p) => [1n, 2n, 4n, 8n].find((n) => isIdentity(times(p, n)))),
      SMALL_ORDERS,
    );
    assert.deepEqual(xy(E.small[3]), [0n, R - 1n]);
    assert.deepEqual(xy(E.mixed[3]), [R - xy(E.honest)[0], R - xy(E.honest)[1]]);
    assert.equal(new Set([...E.small, ...E.mixed].map((p) => xy(p).join())).size, 14);
    assert.equal(isIdentity(times(E.honest, l)), true);
    for (const p of [...E.small, ...E.mixed]) {
      assert.equal(baby.inCurve(p), true);
      assert.equal(isIdentity(p), false);
      assert.equal(isIdentity(times(p, l)), false);
      assert.equal(isIdentity(times(p, 8n * l)), true);
    }
  });

  test("a1_enc_low_order_fails: each of the 7 small-order keys is refused, and the mutant without 8 * P' = enc takes them", async () => {
    for (const p of E.small) await refuses(withKey(p));
    for (const p of E.small) await witness(without8(), pinned(withKey(p)));
  });

  test("a1_enc_mixed_order_fails: honest key plus each small-order point is refused, and the same mutant takes them", async () => {
    for (const p of E.mixed) await refuses(withKey(p));
    await expectOutputs(make({ encSk: 401n }));
    await expectOutputs(make({ encSk: E.l - 1n }));
    for (const p of E.mixed) await witness(without8(), pinned(withKey(p)));
  });

  test("a chosen hint does not help: off-curve P', a P' matching x only and a P' with 4 * P' = enc are refused", async () => {
    const plain = compileChecker("hint", hintedSource(src), HINTS);
    await witness(plain, pinned(honest, hint(E.times(E.honest, E.inv8))));

    const order2 = withKey(E.small[3]);
    const zeta = powMod(5n, (R - 1n) / 16n, R);
    assert.equal(powMod(zeta, 8n, R), R - 1n);
    const offCurve = { encPrimeX: 0n, encPrimeY: zeta };
    await expectWitnessFail(plain, pinned(order2, offCurve));
    const noCheck = hinted(
      "prime",
      "    onPrime.x <== encPrimeX;\n    onPrime.y <== encPrimeY;\n",
      "    onPrime.x <== 0;\n    onPrime.y <== 1;\n",
    );
    await witness(noCheck, pinned(order2, offCurve));

    const flipped = withKey(E.mixed[3]);
    const xOnly = hint(E.times(E.honest, (E.inv8 * (E.l - 1n)) % E.l));
    await expectWitnessFail(plain, pinned(flipped, xOnly));
    await witness(hinted("suby", "    d3.yout === encY;\n", ""), pinned(flipped, xOnly));

    const quarter = hint(E.small[0]);
    assert.deepEqual(E.xy(E.times(E.small[0], 4n)), [0n, R - 1n]);
    await expectWitnessFail(plain, pinned(order2, quarter));
    const twoDoubles = hinted("dbl", TIMES_8, "    d2.xout === encX;\n    d2.yout === encY;\n");
    await witness(twoDoubles, pinned(order2, quarter));
  });

  test("fee switch: fee 0 at bps 0 and at the 1000 bps cap, and 1001 bps is refused", async () => {
    for (const bps of [0n, 1000n]) {
      const c = make({ bps, feeMin: 5n, feeMax: 50n });
      assert.equal(c.fee.fee, 0n);
      assert.equal(c.row.fee_note, honest.row.fee_note);
      await expectOutputs(c);
    }
    await refuses(make({ bps: 1001n }));
  });

  test("base must be 0, and the mutant without that line takes a fee base", async () => {
    const idle = make({ base: 100n });
    assert.deepEqual(idle.row, honest.row);
    const charged = make({ base: 10_000n, bps: 1000n, feeMax: 10_000n, in0: 2000n, in1: 0n });
    assert.equal(charged.fee.fee, 1000n);
    await refuses(idle);
    await refuses(charged);
    const based = mutant("base", "    base === 0;\n", "");
    await witness(based, pinned(idle));
    await witness(based, pinned(charged));
  });

  test("hCtx binds extHash, fee_commit, the ephemeral key and fee_ct", async () => {
    await refuses(honest, { extHash: 51n });
    await refuses(honest, { hCtx: ctxWith(honest, { fee_ct: honest.move.fee_ct + 1n }) });
    const otherCfg = make({ feeMin: 5n });
    assert.equal(otherCfg.row.fee_note, honest.row.fee_note);
    assert.notEqual(otherCfg.row.hCtx, honest.row.hCtx);
    await witness(checker, pinned(otherCfg));
    await refuses(otherCfg, { hCtx: honest.row.hCtx });
    const otherEph = make({ eph: 5n });
    assert.notEqual(otherEph.row.fee_note, honest.row.fee_note);
    await refuses(otherEph, { hCtx: honest.row.hCtx });
    await refuses(otherEph, { fee_note: honest.row.fee_note });
    await refuses(honest, { fee_commit: honest.input.fee_commit + 1n });
  });

  test("hCtx binds relayer_fee: fee 7 matches a payout of 7, and a fee 0 witness does not", async () => {
    const seven = make({ cAmt: 393n, relayer_fee: 7n });
    const zero = make({ cAmt: 400n, relayer_fee: 0n });
    const paid7 = ctxWith(seven, {}, 7n);
    const paid0 = ctxWith(seven, {}, 0n);
    assert.equal(seven.row.hCtx, paid7);
    assert.equal(zero.row.hCtx, paid0);
    assert.notEqual(paid7, paid0);
    await expectOutputs(seven);
    await expectOutputs(zero);
    await refuses(seven, { hCtx: paid0 });
    await refuses(zero, { hCtx: paid7 });
    const unbound = mutant("fee", "    hc.inputs[9] <== relayer_fee;\n", "    hc.inputs[9] <== 7;\n");
    await witness(unbound, pinned(zero, { hCtx: paid7 }));
  });

  test("join-split: wrong key, wrong root, wrong nullifier, a non-member and the same note twice fail", async () => {
    const otherKey = respend(C, make(), 0, { inPrivateKey: 9n });
    assert.notEqual(otherKey.input.n0, honest.input.n0);
    await refuses(otherKey);
    await refuses(respend(C, make(), 0, { inBlinding: 99n }));
    await refuses(honest, { root: honest.input.root + 1n });
    await refuses(honest, { n0: honest.input.n0 + 1n });
    await refuses(make({ in0: BIG, in1: 0n, principal: U64_MAX, cAmt: 1n }));
    const twice = make({ in0: 700n, in1: 300n, principal: 1000n, cAmt: 400n });
    for (const k of [...PAIRS, "inPathElements"]) twice.input[k][1] = twice.input[k][0];
    twice.input.n1 = twice.input.n0;
    await refuses(twice);
  });

  test("lock and change: a different ns, blind or change key does not open the pinned commitments", async () => {
    await refuses(honest, { ns: 46n });
    await refuses(honest, { b: 47n });
    await refuses(honest, { cPk: 49n });
    await refuses(honest, { cBlind: 50n });
    const more = make({ in0: 701n, cAmt: 401n });
    await witness(checker, pinned(more));
    await refuses(more, { change: honest.row.change });
  });
});
