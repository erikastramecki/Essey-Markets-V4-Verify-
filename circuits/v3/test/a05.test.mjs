import { readFileSync, rmSync } from "node:fs";
import { join } from "node:path";
import { before, describe, test } from "node:test";
import assert from "node:assert/strict";
import {
  DENOM, MAX_TERM_MS, U64, divrem, interestCircuit, interestInput, owedMove,
} from "../ref/interest.mjs";
import {
  BUILD, CIR, compile, expectWitnessFail, prove, signal, verifyProof, witness, writeText,
} from "./kit.mjs";

const YEAR_MS = 31_536_000n * 1000n;

function rng(seed) {
  let s = seed >>> 0;
  return () => {
    s = (Math.imul(1664525, s) + 1013904223) >>> 0;
    return s;
  };
}

function randBelow(next, max) {
  if (max <= 0n) throw new Error("max");
  const cap = 1n << 64n;
  const limit = (cap / max) * max;
  for (;;) {
    const x = (BigInt(next()) << 32n) + BigInt(next());
    if (x < limit) return x % max;
  }
}

describe("A05 interest and divrem", { timeout: 900_000 }, () => {
  let d64;
  let d96;
  let interest;

  before(async () => {
    d64 = compile(join(CIR, "lib/test/divrem64_main.circom"), join(BUILD, "divrem64"));
    d96 = compile(join(CIR, "lib/test/divrem96_main.circom"), join(BUILD, "divrem96"));
    interest = compile(join(CIR, "lib/test/interest_main.circom"), join(BUILD, "interest"));
  });

  test("public signals stay within the Sui cap of 8", () => {
    assert.ok(d64.counts.nPublic <= 8, JSON.stringify(d64.counts));
    assert.ok(d96.counts.nPublic <= 8, JSON.stringify(d96.counts));
    assert.ok(interest.counts.nPublic <= 8, JSON.stringify(interest.counts));
    assert.equal(interest.counts.publicOutputs, 2);
    console.log("A05 constraints", {
      divrem64: d64.counts,
      divrem96: d96.counts,
      interest: interest.counts,
    });
  });

  test("reference matches the Move owed unit vectors that fit in 90 days", () => {
    assert.equal(owedMove(10_000_000n, 800n, 1_000n, 1_000n + 31_536_000n), 10_800_000n);
    assert.equal(owedMove(10_000_000n, 800n, 1_000n, 1_001n), 10_000_001n);
    assert.equal(owedMove(10_000_000n, 800n, 1_000n, 1_000n), 10_000_000n);
    assert.equal(owedMove(10_000_000n, 800n, 1_000n, 999n), 10_000_000n);
    assert.equal(owedMove(31_536_000n, 10_000n, 0n, 1n), 31_536_001n);
    assert.equal(owedMove(31_536_000n, 10_000n, 0n, 2n), 31_536_002n);
    assert.equal(owedMove(10_000_000n, 800n, 0n, 2n * 31_536_000n), 11_600_000n);
    assert.equal(owedMove(U64, 100_000n, 0n, 10n * 31_536_000n), U64);
    assert.equal(DENOM, 315_360_000_000n);
    assert.equal(MAX_TERM_MS, 7_776_000_000n);
    assert.ok(YEAR_MS > MAX_TERM_MS);
  });

  test("divrem honest vectors match the reference and the witness", async () => {
    const cases = [
      [0n, 1n],
      [999n, 1000n],
      [1000n, 1000n],
      [1001n, 1000n],
      [315_360_000_000n, 315_360_000_000n],
      [U64, 1000n],
      [1n, U64],
    ];
    for (const [num, den] of cases) {
      const { q, r } = divrem(num, den);
      assert.equal(q * den + r, num);
      assert.ok(r < den);
      const w = await witness(d64, { num, den, q, r });
      assert.equal(signal(d64, w, "ok"), 1n);
    }
  });

  test("divrem rejects a bad quotient, a bad remainder, r >= den, and den = 0", async () => {
    const { q, r } = divrem(1001n, 1000n);
    await expectWitnessFail(d64, { num: 1001n, den: 1000n, q: q + 1n, r });
    await expectWitnessFail(d64, { num: 1001n, den: 1000n, q, r: r + 1n });
    await expectWitnessFail(d64, { num: 6n, den: 3n, q: 1n, r: 3n });
    await expectWitnessFail(d64, { num: 0n, den: 0n, q: 0n, r: 0n });
  });

  test("divrem rejects a quotient at 2^nb", async () => {
    const big = 1n << 64n;
    await expectWitnessFail(d64, { num: big, den: 1n, q: big, r: 0n });
  });

  test("DivRem(96) accepts a quotient that DivRem(64) refuses", async () => {
    const q = 1n << 64n;
    await expectWitnessFail(d64, { num: q, den: 1n, q, r: 0n });
    const w = await witness(d96, { num: q, den: 1n, q, r: 0n });
    assert.equal(signal(d96, w, "ok"), 1n);
  });

  test("64 random divrem witnesses match the reference", async () => {
    const next = rng(0xA051);
    for (let i = 0; i < 64; i++) {
      const den = randBelow(next, U64) + 1n;
      const num = randBelow(next, 1n << 64n);
      const { q, r } = divrem(num, den);
      if (q >= (1n << 64n)) continue;
      const w = await witness(d64, { num, den, q, r });
      assert.equal(signal(d64, w, "ok"), 1n);
    }
  });

  test("in-range Move vectors satisfy the interest witness", async () => {
    const cases = [
      [10_000_000n, 800n, 1000n, 10_000_001n],
      [10_000_000n, 800n, 0n, 10_000_000n],
      [10_000_000n, 800n, 999n, 10_000_000n],
      [31_536_000n, 10_000n, 1000n, 31_536_001n],
      [31_536_000n, 10_000n, 2000n, 31_536_002n],
      [0n, 10_000n, MAX_TERM_MS, 0n],
      [1n, 0n, MAX_TERM_MS, 1n],
      [U64, 0n, MAX_TERM_MS, U64],
    ];
    for (const [p, rate, term, owed] of cases) {
      const { row, input } = interestInput(p, rate, term);
      assert.equal(row.owed, owed);
      assert.equal(row.owed, owedMove(p, rate, 0n, row.term_s));
      const w = await witness(interest, input);
      assert.equal(signal(interest, w, "owed"), owed);
      assert.equal(signal(interest, w, "term_s"), term / 1000n);
    }
  });

  test("flooring term_ms drops the leftover milliseconds", async () => {
    // 394_200_000 * 800 = D, so one second ceilings to +1 and two seconds to +2.
    const principal = 394_200_000n;
    const one = interestInput(principal, 800n, 1999n);
    assert.equal(one.row.term_s, 1n);
    assert.equal(one.row.r_term, 999n);
    assert.equal(one.row.owed, owedMove(principal, 800n, 0n, 1n));
    assert.equal(one.row.owed, principal + 1n);
    assert.equal(owedMove(principal, 800n, 0n, 2n), principal + 2n);
    const w = await witness(interest, one.input);
    assert.equal(signal(interest, w, "owed"), one.row.owed);
    assert.equal(signal(interest, w, "term_s"), 1n);
  });

  test("1000 random vectors match Move and the witness", async () => {
    const next = rng(0xA05);
    let n = 0;
    let guard = 0;
    while (n < 1000) {
      guard += 1;
      if (guard > 20000) throw new Error("could not sample 1000 in-range vectors");
      const principal = randBelow(next, 1n << 64n);
      const rate = randBelow(next, 10_001n);
      const term = randBelow(next, MAX_TERM_MS + 1n);
      const { row, input } = interestInput(principal, rate, term);
      if (row.owed > U64) continue;
      assert.equal(row.owed, owedMove(principal, rate, 0n, row.term_s));
      const w = await witness(interest, input);
      assert.equal(signal(interest, w, "owed"), row.owed);
      assert.equal(signal(interest, w, "term_s"), row.term_s);
      n += 1;
    }
    assert.equal(n, 1000);
  });

  test("the largest 90-day 10000 bps principal fits, and one more does not", async () => {
    let lo = 0n;
    let hi = U64;
    while (lo < hi) {
      const mid = (lo + hi + 1n) / 2n;
      if (interestCircuit(mid, 10_000n, MAX_TERM_MS).owed <= U64) lo = mid;
      else hi = mid - 1n;
    }
    const ok = interestInput(lo, 10_000n, MAX_TERM_MS);
    assert.ok(ok.row.owed <= U64);
    const w = await witness(interest, ok.input);
    assert.equal(signal(interest, w, "owed"), ok.row.owed);
    const over = interestInput(lo + 1n, 10_000n, MAX_TERM_MS);
    assert.ok(over.row.owed > U64);
    await expectWitnessFail(interest, over.input);
  });

  test("term above 90 days, 2^64, rate above 10000, and 2^64 principal fail", async () => {
    await expectWitnessFail(interest, interestInput(1n, 1n, MAX_TERM_MS + 1n).input);
    await expectWitnessFail(interest, interestInput(1n, 1n, 1n << 64n).input);
    await expectWitnessFail(interest, interestInput(1n, 10_001n, 1000n).input);
    await expectWitnessFail(interest, interestInput(1n, 16_383n, 1000n).input);
    await expectWitnessFail(interest, interestInput(1n << 64n, 0n, 0n).input);
  });

  test("an out-of-range or negative remainder cannot inflate term_s, owed, or maturity", async () => {
    const P = 21888242871839275222246405745257275088548364400416034343698204186575808495617n;
    const D = DENOM;
    // One extra second: q = 2, r = p-1000, term_ms stays 1000.
    // 2*1000 + (p-1000) ≡ 1000. term_s = 2 still fits in 23 bits, and the
    // ceiling below is the honest one for that inflated term, so only the
    // 64-bit remainder check refuses it.
    const oneExtra = 2n + D - 1n;
    await expectWitnessFail(interest, {
      principal: 1n,
      rate_bps: 1n,
      term_ms: 1000n,
      q_term: 2n,
      r_term: P - 1000n,
      q_intr: oneExtra / D,
      r_intr: oneExtra % D,
    });
    await expectWitnessFail(interest, {
      principal: 1n,
      rate_bps: 1n,
      term_ms: 1000n,
      q_term: 1n,
      r_term: 1n << 64n,
      q_intr: 0n,
      r_intr: D - 1n,
    });

    // Largest LessThan(64) bypass: k = t*1000 <= 2^64-1000, t ≈ 1.844e16.
    // Maturity now_s + term_s moves by that many seconds, and owed stays in u64
    // for principal = rate = 1, so the owed range check would not catch it.
    const t = ((1n << 64n) - 1000n) / 1000n;
    const k = t * 1000n;
    assert.ok(k <= (1n << 64n) - 1000n);
    assert.ok(t > 18_000_000_000_000_000n);
    const termS = 1n + t;
    const numAdj = termS + D - 1n;
    const qIntr = numAdj / D;
    const rIntr = numAdj % D;
    const owed = 1n + qIntr;
    assert.ok(owed <= U64);
    const nowS = 1_700_000_000n;
    assert.ok(nowS + termS - (nowS + 1n) > 18_000_000_000_000_000n);
    await expectWitnessFail(interest, {
      principal: 1n,
      rate_bps: 1n,
      term_ms: 1000n,
      q_term: termS,
      r_term: P - k,
      q_intr: qIntr,
      r_intr: rIntr,
    });

    // Wrapped interest remainder. rate 0 ⇒ numAdj = D-1 and the true quotient
    // is 0. q_intr = 5, r_intr = p-(4*D+1) still satisfies the field equation
    // and LessThan(96), and owed = 105 fits in 64 bits.
    await expectWitnessFail(interest, {
      principal: 100n,
      rate_bps: 0n,
      term_ms: 0n,
      q_term: 0n,
      r_term: 0n,
      q_intr: 5n,
      r_intr: P - (4n * D + 1n),
    });
  });

  test("a tampered ceiling quotient fails, and a full-range debt is unprovable", async () => {
    const { input } = interestInput(31_536_000n, 10_000n, 1000n);
    input.q_intr -= 1n;
    await expectWitnessFail(interest, input);
    const saturated = interestInput(U64, 10_000n, MAX_TERM_MS);
    assert.ok(saturated.row.owed > U64);
    assert.equal(owedMove(U64, 10_000n, 0n, MAX_TERM_MS / 1000n), U64);
    await expectWitnessFail(interest, saturated.input);
  });

  test("dropping the remainder check lets r = den through", async () => {
    const src = readFileSync(join(CIR, "lib/divrem.circom"), "utf8");
    const mutated = src.replace("        lt64.out === 1;\n", "        signal ltSink <== lt64.out;\n");
    assert.notEqual(mutated, src);
    const file = join(CIR, "lib/_mutant_divrem.circom");
    const main = join(CIR, "lib/test/_mutant_divrem_main.circom");
    writeText(file, mutated);
    writeText(main, `pragma circom 2.1.6;
include "../_mutant_divrem.circom";
template M() {
    signal input num; signal input den; signal input q; signal input r; signal output ok;
    component d = DivRem(64);
    d.num <== num; d.den <== den; d.q <== q; d.r <== r; ok <== 1;
}
component main = M();
`);
    try {
      const built = compile(main, join(BUILD, "divrem-mutant"));
      await expectWitnessFail(d64, { num: 6n, den: 3n, q: 1n, r: 3n });
      const w = await witness(built, { num: 6n, den: 3n, q: 1n, r: 3n });
      assert.equal(signal(built, w, "ok"), 1n);
    } finally {
      rmSync(file, { force: true });
      rmSync(main, { force: true });
    }
  });

  test("dropping the owed range check lets a saturating debt through", async () => {
    const src = readFileSync(join(CIR, "lib/interest.circom"), "utf8");
    const mutated = src.replace(
      "    component ob = Num2Bits(64);\n    ob.in <== owed;\n",
      "",
    );
    assert.notEqual(mutated, src);
    const file = join(CIR, "lib/_mutant_interest.circom");
    const main = join(CIR, "lib/test/_mutant_interest_main.circom");
    writeText(file, mutated);
    writeText(main, `pragma circom 2.1.6;
include "../_mutant_interest.circom";
template M() {
    signal input principal; signal input rate_bps; signal input term_ms;
    signal input q_term; signal input r_term; signal input q_intr; signal input r_intr;
    signal output owed; signal output term_s;
    component g = Interest();
    g.principal <== principal; g.rate_bps <== rate_bps; g.term_ms <== term_ms;
    g.q_term <== q_term; g.r_term <== r_term; g.q_intr <== q_intr; g.r_intr <== r_intr;
    owed <== g.owed; term_s <== g.term_s;
}
component main = M();
`);
    try {
      const built = compile(main, join(BUILD, "interest-mutant"));
      const saturated = interestInput(U64, 10_000n, MAX_TERM_MS);
      await expectWitnessFail(interest, saturated.input);
      const w = await witness(built, saturated.input);
      assert.equal(signal(built, w, "owed"), saturated.row.owed);
      assert.ok(signal(built, w, "owed") > U64);
    } finally {
      rmSync(file, { force: true });
      rmSync(main, { force: true });
    }
  });

  test("a local dev Groth16 proof verifies an honest interest witness", async () => {
    const { row, input } = interestInput(10_000_000n, 800n, 1000n);
    const proved = await prove(interest, input);
    assert.equal(proved.ok, true);
    assert.ok(proved.nPublic <= 8);
    assert.equal(BigInt(proved.publicSignals[0]), row.owed);
    const tamperedPath = join(interest.dir, "public-tampered.json");
    const tampered = [...proved.publicSignals];
    tampered[0] = (row.owed + 1n).toString();
    writeText(tamperedPath, JSON.stringify(tampered));
    assert.equal(verifyProof(
      join(interest.dir, "verification_key.json"),
      tamperedPath,
      join(interest.dir, "proof.json"),
    ), false);
  });
});
