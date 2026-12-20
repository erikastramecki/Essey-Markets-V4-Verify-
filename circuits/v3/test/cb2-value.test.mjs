import { join } from "node:path";
import { before, describe, test } from "node:test";
import assert from "node:assert/strict";
import { loadCrypto } from "../../../scripts/v3/spikes/crypto.mjs";
import { inputsFor } from "../../../scripts/v3/spikes/inputs.mjs";
import { BUILD, CIR, compile, expectWitnessFail, signal, witness } from "./kit.mjs";

const P = 21888242871839275222246405745257275088548364400416034343698204186575808495617n;
const mod = (x) => ((x % P) + P) % P;

function build(file, id) {
  return compile(join(CIR, file), join(BUILD, "cb2-value", id));
}

// A second solution of num = q*den + r over the field: q*den + r = num + P as integers.
function wrapped(num, den) {
  const r = (num + P) % den;
  return { q: (num + P - r) / den, r };
}

describe("CB-2 ValueAt", { timeout: 900_000 }, () => {
  const down = { amount: 10n ** 9n, price: 200_000_000n, c_dec: 9n, l_dec: 6n, expo: 8n };
  const downN = down.amount * down.price * 10n ** 6n;
  const downD = 10n ** 17n;
  const downV = downN / downD;
  const deep = { amount: 10n ** 18n, price: 2_000_000_000n, c_dec: 18n, l_dec: 6n, expo: 8n };
  const deepN = deep.amount * deep.price * 10n ** 6n;
  const deepD = 10n ** 26n;
  const up = { amount: 10n ** 10n, price: 200_000_000n, c_dec: 10n, l_dec: 18n, expo: 8n };
  const upN = up.amount * up.price * 10n ** 18n;
  const upD = 10n ** 18n;
  let built;

  before(() => {
    built = build("lib/test/value_at_check.circom", "value_at");
  });

  test("ValueAt accepts the honest quotient of every market used below", async () => {
    assert.equal(downN % downD, 0n);
    const w = await witness(built, { ...down, q: downV, r: 0n });
    assert.equal(signal(built, w, "v"), 2_000_000n);
    await witness(built, { ...deep, q: deepN / deepD, r: deepN % deepD });
    await witness(built, { ...up, q: upN / upD, r: upN % upD });
    await witness(built, { amount: 1n, price: 1n, c_dec: 0n, l_dec: 0n, expo: 18n, q: 0n, r: 1n });
  });

  test("ValueAt rejects a negative remainder that rounds the value up", async () => {
    const big = 10n ** 12n;
    await expectWitnessFail(built, { ...down, q: big, r: mod(downN - big * downD) });
  });

  test("ValueAt rejects a remainder of minus the divisor that rounds the value up by one", async () => {
    await expectWitnessFail(built, { ...down, q: downV + 1n, r: mod(-downD) });
  });

  test("ValueAt rejects a field wrap on the down arm", async () => {
    const bad = wrapped(deepN, deepD);
    assert.ok(bad.q >= 1n << 128n && bad.q < 1n << 188n && bad.r < deepD);
    await expectWitnessFail(built, { ...deep, ...bad });
  });

  test("ValueAt rejects a remainder above the divisor that rounds the value to zero", async () => {
    assert.ok(downN < 1n << 120n);
    await expectWitnessFail(built, { ...down, q: 0n, r: downN });
  });

  test("ValueAt rejects a remainder equal to the divisor", async () => {
    await expectWitnessFail(built, { ...down, q: downV - 1n, r: downD });
  });

  test("ValueAt rejects a wrapped quotient on the up arm", async () => {
    const bad = wrapped(upN, upD);
    assert.ok(bad.q >= 1n << 188n && bad.r < upD);
    await expectWitnessFail(built, { ...up, ...bad });
  });

  test("ValueAt rejects expo above 18", async () => {
    await expectWitnessFail(built, { amount: 1n, price: 1n, c_dec: 0n, l_dec: 0n, expo: 19n, q: 0n, r: 1n });
  });
});

describe("CB-2 CollFor", { timeout: 900_000 }, () => {
  const mkt = { value: 945_000_000n, price: 200_000_000n, c_dec: 9n, l_dec: 6n, expo: 8n };
  const num = mkt.value * 10n ** 11n;
  const den = mkt.price;
  const out = num / den;
  const thin = { value: 1n << 63n, price: 200_000_000_000n, c_dec: 0n, l_dec: 18n, expo: 8n };
  const thinDen = thin.price * 10n ** 10n;
  let built;

  before(() => {
    built = build("lib/test/coll_for_check.circom", "coll_for");
  });

  test("CollFor accepts the honest quotient of every market used below", async () => {
    assert.equal(num % den, 0n);
    const w = await witness(built, { ...mkt, q: out, r: 0n });
    assert.equal(signal(built, w, "out"), 472_500_000_000n);
    await witness(built, { ...thin, q: thin.value / thinDen, r: thin.value % thinDen });
  });

  test("CollFor rejects a negative remainder that rounds the seize up", async () => {
    const big = 10n ** 15n;
    await expectWitnessFail(built, { ...mkt, q: big, r: mod(num - big * den) });
  });

  test("CollFor rejects a remainder of minus the divisor that rounds the seize up by one", async () => {
    await expectWitnessFail(built, { ...mkt, q: out + 1n, r: mod(-den) });
  });

  test("CollFor rejects a field wrap on the denominator arm", async () => {
    const bad = wrapped(thin.value, thinDen);
    assert.ok(bad.q >= 1n << 64n && bad.q < 1n << 184n && bad.r < thinDen);
    await expectWitnessFail(built, { ...thin, ...bad });
  });

  test("CollFor rejects a remainder above the divisor that rounds the seize to zero", async () => {
    assert.ok(num < 1n << 124n);
    await expectWitnessFail(built, { ...mkt, q: 0n, r: num });
  });

  test("CollFor rejects a remainder equal to the divisor", async () => {
    await expectWitnessFail(built, { ...mkt, q: out - 1n, r: den });
  });
});

describe("CB-2 Min184 and OverLine", { timeout: 900_000 }, () => {
  let min;
  let line;

  before(() => {
    min = build("lib/test/cb2_min184_check.circom", "min184");
    line = build("lib/test/cb2_over_line_check.circom", "over_line");
  });

  test("Min184 and OverLine accept honest inputs at their bounds", async () => {
    const top = (1n << 184n) - 1n;
    assert.equal(signal(min, await witness(min, { a: top, b: 5n }), "out"), 5n);
    assert.equal(signal(min, await witness(min, { a: 1n, b: top }), "out"), 1n);
    assert.equal(signal(line, await witness(line, { v: 1n, owed: 2n, liq_bps: 10_000n }), "over"), 1n);
  });

  test("Min184 rejects a wrapped a that would be returned as the minimum", async () => {
    await expectWitnessFail(min, { a: P - 1n, b: 5n });
  });

  test("Min184 rejects a wrapped b that would be returned as the minimum", async () => {
    await expectWitnessFail(min, { a: 1n, b: P - 1n });
  });

  test("OverLine rejects liq_bps above 10000", async () => {
    await expectWitnessFail(line, { v: 1n, owed: 2n, liq_bps: 10_001n });
  });
});

describe("CB-2 ValueAt inside loan_refi", { timeout: 900_000 }, () => {
  const mkt = {
    collAmt: 10n ** 10n,
    pClaim: 200_000_000n,
    c_dec: 10n,
    l_dec: 18n,
    expo: 8n,
    ltv_bps: 7_300n,
  };
  const n = mkt.collAmt * mkt.pClaim * 10n ** 18n;
  const d = 10n ** 18n;
  // Chosen so that q_v * ltv_bps also wraps to a 201-bit number: the LTV line would hold for any debt.
  const bad = {
    q_v: 19258655337784063665024313477941288413146682892931221383348356428824386493386n,
    r_v: 1564199668609529n,
  };
  let built;
  let base;

  before(async () => {
    built = build("loan_refi/loan_refi.circom", "loan_refi");
    base = { ...inputsFor("loan_refi", await loadCrypto()), ...mkt };
  });

  test("loan_refi accepts the honest collateral value of the 18-decimal market", async () => {
    await witness(built, { ...base, q_v: n / d, r_v: n % d });
  });

  test("loan_refi rejects a wrapped collateral value whose LTV product fits 202 bits", async () => {
    assert.equal(mod(bad.q_v * d + bad.r_v - n), 0n);
    assert.ok(bad.r_v < d && bad.q_v >= 1n << 188n);
    assert.ok(mod(bad.q_v * mkt.ltv_bps) < 1n << 202n);
    await expectWitnessFail(built, { ...base, ...bad });
  });
});
