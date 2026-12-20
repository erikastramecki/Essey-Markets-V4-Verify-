import { cpSync, mkdtempSync, readFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { before, describe, test } from "node:test";
import assert from "node:assert/strict";
import { CIR, compile, expectWitnessFail, signal, witness, writeText } from "./kit.mjs";

const P = 21888242871839275222246405745257275088548364400416034343698204186575808495617n;
const A = 168700n;
const D = 168696n;
const BASE8 = [
  5299619240641551281634865583518297030282874472190772894086521144482721001553n,
  16950150798460657717958625567821834550301663161624707787222815936182638968203n,
];
const ZETA = 14940766826517323942636479241147756311199852622225275649687664389641784935947n;
const E = 987654321n;

const HINT_X = "signal pPrimeX <-- mulByInv8Coord(pubX, pubY, 0);";
const HINT_Y = "signal pPrimeY <-- mulByInv8Coord(pubX, pubY, 1);";

const HINT_MAIN = `pragma circom 2.1.6;
include "../ecdh_blind.circom";

template EcdhHintMain() {
    signal input e;
    signal input pubX;
    signal input pubY;
    signal input pPrimeX;
    signal input pPrimeY;
    signal output Sx;

    component c = EcdhBlind();
    c.e <== e;
    c.pubX <== pubX;
    c.pubY <== pubY;
    c.pPrimeX <== pPrimeX;
    c.pPrimeY <== pPrimeY;
    Sx <== c.Sx;
}

component main = EcdhHintMain();
`;

const mod = (v) => ((v % P) + P) % P;

function inv(v) {
  let out = 1n;
  let base = mod(v);
  for (let exp = P - 2n; exp > 0n; exp >>= 1n) {
    if (exp & 1n) out = mod(out * base);
    base = mod(base * base);
  }
  return out;
}

// circomlib BabyAdd as a rational map, so it also evaluates off the curve.
function babyAdd([x1, y1], [x2, y2]) {
  const tau = mod(x1 * x2 * y1 * y2);
  return [mod((x1 * y2 + y1 * x2) * inv(1n + D * tau)), mod((y1 * y2 - A * x1 * x2) * inv(1n - D * tau))];
}

const dbl = (pt) => babyAdd(pt, pt);
const times8 = (pt) => dbl(dbl(dbl(pt)));
const onCurve = ([x, y]) => mod(A * x * x + y * y) === mod(1n + D * x * x * y * y);

function mulBase8(k) {
  let acc = [0n, 1n];
  let base = BASE8;
  for (let rest = k; rest > 0n; rest >>= 1n) {
    if (rest & 1n) acc = babyAdd(acc, base);
    base = dbl(base);
  }
  return acc;
}

function replaceOnce(src, from, to) {
  assert.equal(src.split(from).length - 1, 1, `anchor must occur exactly once: ${from}`);
  return src.replace(from, to);
}

function libWithHintInputs(dir) {
  cpSync(join(CIR, "lib"), join(dir, "lib"), {
    recursive: true,
    filter: (src) => src !== join(CIR, "lib/test"),
  });
  const file = join(dir, "lib/ecdh_blind.circom");
  const withX = replaceOnce(readFileSync(file, "utf8"), HINT_X, "signal input pPrimeX;");
  writeText(file, replaceOnce(withX, HINT_Y, "signal input pPrimeY;"));
  const main = join(dir, "lib/test/cb2_ecdh_hint_main.circom");
  writeText(main, HINT_MAIN);
  return main;
}

describe("CB-2 EcdhBlind", { timeout: 600_000 }, () => {
  const dir = mkdtempSync(join(tmpdir(), "cb2-ecdh-blind-"));
  const hintPoint = mulBase8(123456789n);
  const pub = times8(hintPoint);
  let plain;
  let hinted;

  before(() => {
    plain = compile(join(CIR, "lib/test/ecdh_check.circom"), join(dir, "plain"));
    hinted = compile(libWithHintInputs(dir), join(dir, "hinted"));
  });

  test("EcdhBlind rejects the identity as the public key", async () => {
    assert.ok(onCurve(pub) && onCurve(hintPoint));
    await witness(plain, { e: E, pubX: pub[0], pubY: pub[1] });

    const message = await expectWitnessFail(plain, { e: E, pubX: 0n, pubY: 1n });
    assert.match(message, /NotIdentity/);
  });

  test("EcdhBlind rejects a forged off-curve subgroup hint", async () => {
    const honest = { e: E, pubX: pub[0], pubY: pub[1], pPrimeX: hintPoint[0], pPrimeY: hintPoint[1] };
    const accepted = await witness(hinted, honest);
    assert.notEqual(signal(hinted, accepted, "Sx"), 0n);

    const order2 = [0n, P - 1n];
    const forged = [0n, ZETA];
    assert.equal(onCurve(order2), true);
    assert.equal(onCurve(forged), false);
    assert.deepEqual(times8(forged), order2);

    const message = await expectWitnessFail(hinted, {
      e: E,
      pubX: order2[0],
      pubY: order2[1],
      pPrimeX: forged[0],
      pPrimeY: forged[1],
    });
    assert.match(message, /BabyCheck/);
  });
});
