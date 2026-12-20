// CB-2 lib mutant list. Each entry is one edit of a scratch copy; nothing here touches the tree.
// `by` names the gate test that must fail, as "<gate file> > <test name>". `equivalent: true` means no
// witness is accepted by the mutant and refused by the merged lib; `reason` cites the file:line that
// forces it. A mark that holds only under a hardness assumption starts its reason with
// "computationally equivalent:" (file U E3).

const DIVREM = "lib/divrem.circom";
const VALUE = "lib/value.circom";
const FEE = "lib/fee_lane.circom";
const ECDH = "lib/ecdh_blind.circom";
const LIQ = "health/health_liq.circom";

const GATE = [
  "circuits/v3/test/cb2-divrem.test.mjs",
  "circuits/v3/test/cb2-value.test.mjs",
  "circuits/v3/test/cb2-fee-lane.test.mjs",
  "circuits/v3/test/cb2-ecdh-blind.test.mjs",
  "circuits/v3/test/cb2-health-liq.test.mjs",
  "circuits/v3/lib/test/soundness.test.ts",
  "circuits/v3/lib/test/witness.test.ts",
  "packages/sdk-v3/test/fees.test.ts",
];
const SOUND_DIVREM = "soundness.test.ts > DivRem rejects a rounded-up quotient";
const SOUND_ECDH =
  "soundness.test.ts > EcdhBlind rejects identity scalars, order-2 keys, and mixed-order keys";

const IN = "\n    ";
const DEEP = "\n        ";
const bits = (name, nb, signal, pad = IN) =>
  `component ${name} = Num2Bits(${nb});${pad}${name}.in <== ${signal};`;
const range = (name, signal) => `component ${name} = Range(64);${IN}${name}.in <== ${signal};`;
const point = (name, kind, x, y) =>
  `component ${name} = ${kind}();${IN}${name}.x <== ${x};${IN}${name}.y <== ${y};`;
const between = (head, line, tail) => [head + line + tail, head + tail];

const entry = (id, file, desc, edit) => ({ id, file, desc, edits: [edit] });
const killed = (judge) => (id, file, desc, edit, test) => ({
  ...entry(id, file, desc, edit),
  expect: "KILLED",
  by: [test.includes(" > ") ? test : `${judge} > ${test}`],
});
const same = (id, file, desc, edit, reason) => ({
  ...entry(id, file, desc, edit),
  expect: "EQUIVALENT",
  equivalent: true,
  reason,
});

const divrem = killed("cb2-divrem.test.mjs");
const D = [
  same(
    "D1",
    DIVREM,
    "DivRem: drop den != 0",
    ["nz.out === 0;", ""],
    "r and den are ranged and LessThan(nb) on (r, den) is forced to 1, so den >= r + 1 >= 1 at every width (lib/divrem.circom:28-35, :39-46, :50-57)",
  ),
  divrem(
    "D2",
    DIVREM,
    "DivRem: drop the division equation",
    ["num === q * den + r;", ""],
    "DivRem(64) rejects an in-range remainder that breaks num = q*den + r",
  ),
  divrem(
    "D3",
    DIVREM,
    "DivRem(64): drop q range",
    [bits("q64", 64, "q", DEEP), ""],
    "DivRem(64) rejects a quotient at 2^64",
  ),
  divrem("D4", DIVREM, "DivRem(64): drop r range", [bits("r64", 64, "r", DEEP), ""], SOUND_DIVREM),
  divrem(
    "D5",
    DIVREM,
    "DivRem(64): drop r < den",
    ["lt64.out === 1;", ""],
    "DivRem(64) rejects a remainder equal to the denominator",
  ),
  divrem(
    "D6",
    DIVREM,
    "DivRem(64): drop den range",
    [bits("d64", 64, "den", DEEP), ""],
    "DivRem(64) rejects a denominator at 2^64 and at 2^65 - 1",
  ),
  divrem(
    "D7",
    DIVREM,
    "DivRem(96): drop r range",
    [bits("r96", 96, "r", DEEP), ""],
    "DivRem(96) rejects a rounded-up quotient",
  ),
  divrem(
    "D8",
    DIVREM,
    "DivRem(96): drop r < den",
    ["lt96.out === 1;", ""],
    "DivRem(96) rejects a remainder equal to the denominator",
  ),
  divrem(
    "D9",
    DIVREM,
    "DivRem(80): drop r range",
    [bits("r80", 80, "r", DEEP), ""],
    "DivRem(80) rejects a rounded-up quotient",
  ),
  divrem(
    "D10",
    DIVREM,
    "DivRem(80): drop q range",
    [bits("q80", 80, "q", DEEP), ""],
    "DivRem(80) rejects a quotient at 2^80",
  ),
  divrem(
    "D11",
    DIVREM,
    "DivRem(80): drop r < den",
    ["lt80.out === 1;", ""],
    "DivRem(80) rejects a remainder equal to the denominator",
  ),
  divrem(
    "D12",
    DIVREM,
    "DivRem(80): drop den range",
    [bits("d80", 80, "den", DEEP), ""],
    "DivRem(80) rejects a denominator at 2^80 and at 2^81 - 1",
  ),
  divrem(
    "D13",
    DIVREM,
    "DivRem(96): drop q range",
    [bits("q96", 96, "q", DEEP), ""],
    "DivRem(96) rejects a quotient at 2^96",
  ),
  divrem(
    "D14",
    DIVREM,
    "DivRem(96): drop den range",
    [bits("d96", 96, "den", DEEP), ""],
    "DivRem(96) rejects a denominator at 2^96 and at 2^97 - 1",
  ),
];

const EXPO_HEAD = `component leE = LessEqThan(5);${IN}leE.in[0] <== expo;${IN}leE.in[1] <== decMax;\n`;
const EXPO_TAIL = [
  "",
  "signal cPlus <== c_dec + expo;",
  "component cPlusB = Num2Bits(6);",
  "cPlusB.in <== cPlus;",
  "signal sumMax <== 36;",
  "component sumMaxB = Num2Bits(6);",
  "sumMaxB.in <== sumMax;",
  "component cPlusLe = LessEqThan(6);",
  "cPlusLe.in[0] <== cPlus;",
  "cPlusLe.in[1] <== sumMax;",
  "cPlusLe.out === 1;",
  "component l6 = Num2Bits(6);",
  "l6.in <== l_dec;",
  "",
  "component up",
]
  .map((line) => (line ? `    ${line}` : line))
  .join("\n");

const value = killed("cb2-value.test.mjs");
const V = [
  value(
    "V1",
    VALUE,
    "ValueAt: drop r range (120)",
    [bits("rB", 120, "r"), ""],
    "ValueAt rejects a negative remainder that rounds the value up",
  ),
  value(
    "V2",
    VALUE,
    "ValueAt: drop down-arm q < 2^128",
    [bits("qDownB", 128, "qDown"), ""],
    "ValueAt rejects a field wrap on the down arm",
  ),
  value(
    "V3",
    VALUE,
    "ValueAt: drop r < powD",
    between("", "rLt.out === 1;\n", `${IN}n === q * powD.out + r;`),
    "ValueAt rejects a remainder above the divisor that rounds the value to zero",
  ),
  value(
    "V4",
    VALUE,
    "ValueAt: drop q < 2^188",
    [bits("qB", 188, "q"), ""],
    "ValueAt rejects a wrapped quotient on the up arm",
  ),
  value(
    "V5",
    VALUE,
    "CollFor: drop r range (124)",
    [bits("rB", 124, "r"), ""],
    "CollFor rejects a negative remainder that rounds the seize up",
  ),
  value(
    "V6",
    VALUE,
    "CollFor: drop denominator-arm q < 2^64",
    [bits("qDownB", 64, "qDown"), ""],
    "CollFor rejects a field wrap on the denominator arm",
  ),
  value(
    "V7",
    VALUE,
    "CollFor: drop r < den",
    between("", "rLt.out === 1;\n", `${IN}num === q * den + r;`),
    "CollFor rejects a remainder above the divisor that rounds the seize to zero",
  ),
  value(
    "V8",
    VALUE,
    "Min184: drop a range",
    [bits("aB", 184, "a"), ""],
    "Min184 rejects a wrapped a that would be returned as the minimum",
  ),
  value(
    "V9",
    VALUE,
    "Min184: drop b range",
    [bits("bB", 184, "b"), ""],
    "Min184 rejects a wrapped b that would be returned as the minimum",
  ),
  same(
    "V10",
    VALUE,
    "OverLine: drop right range",
    [bits("rightB", 202, "right"), ""],
    "right = v * liq_bps with v < 2^188 and liq_bps < 2^14, so right < 2^202 without a field wrap (lib/value.circom:230-235, :245)",
  ),
  value(
    "V11",
    VALUE,
    "OverLine: drop liq_bps <= 10000",
    between("", "bpsLe.out === 1;\n", `${IN}signal left`),
    "OverLine rejects liq_bps above 10000",
  ),
  value(
    "V12",
    VALUE,
    "ValueAt: drop expo <= 18",
    between(EXPO_HEAD, "    leE.out === 1;\n", EXPO_TAIL),
    "ValueAt rejects expo above 18",
  ),
];

const fee = killed("cb2-fee-lane.test.mjs");
const FULL_FEE = "FeeLane rejects a 100% fee forced through fee_min";
const F = [
  fee("F1", FEE, "FeeLane: drop the 10% rate cap", ["feeCap.out === 1;", ""], FULL_FEE),
  same(
    "F2",
    FEE,
    "FeeLane: drop feeScaled range",
    [bits("feeScaledR", 78, "feeScaled"), ""],
    "fee < 2^64 and feeScaled = fee * 10000, so feeScaled < 2^78 (lib/fee_lane.circom:104-107)",
  ),
  same(
    "F3",
    FEE,
    "FeeLane: drop rateCap range",
    [bits("rateCapR", 78, "rateCap"), ""],
    "base < 2^64 and bpsMax is the constant 1000, so rateCap < 2^74 (lib/fee_lane.circom:47-48, :55, :108; lib/domains.circom:211-213)",
  ),
  fee(
    "F4",
    FEE,
    "FeeLane: drop fee_bps <= 1000",
    ["bpsLe.out === 1;", ""],
    "FeeLane rejects a 1001 bps config whose clamped fee is under the rate cap",
  ),
  fee(
    "F5",
    FEE,
    "FeeLane: drop fee_commit binding",
    ["commit.out === fee_commit;", ""],
    "FeeLane rejects a 1 bps witness whose fee_commit binds a 37 bps config",
  ),
  fee(
    "F6",
    FEE,
    "FeeLane: drop bps==0 -> fee 0",
    ["fee <== (1 - z.out) * clamped;", "fee <== clamped;"],
    "FeeLane rejects a non-zero fee under a fee-off config",
  ),
  same(
    "F7",
    FEE,
    "FeeLane: drop fee range",
    [bits("feeR", 64, "fee"), ""],
    "fee is 0, lo, cap or q, each ranged to 64 bits (lib/fee_lane.circom:70-71, :76-77, :83-84, :92-102)",
  ),
  same(
    "F8",
    FEE,
    "FeeLane: drop q range before clamp",
    [bits("qR", 64, "q"), ""],
    "DivRem(64) ranges the same q to 64 bits (lib/fee_lane.circom:64-67, lib/divrem.circom:26-27)",
  ),
  fee(
    "F9",
    FEE,
    "FeeLane: drop fee_min range",
    [bits("minR", 64, "fee_min"), ""],
    "FeeLane rejects fee_min = 2^64",
  ),
  fee(
    "F10",
    FEE,
    "FeeLane: drop fee_max range",
    [bits("maxR", 64, "fee_max"), ""],
    "FeeLane rejects fee_max = 2^64",
  ),
  fee("F11", FEE, "FeeLane: drop base range", [bits("baseR", 64, "base"), ""], "FeeLane rejects base = 2^64"),
  fee(
    "F12",
    FEE,
    "FeeLane: weaken cap to fee <= base",
    ["feeCap.in[1] <== rateCap;", "feeCap.in[1] <== base * 10000;"],
    FULL_FEE,
  ),
];

const ecdh = killed("cb2-ecdh-blind.test.mjs");
const E = [
  ecdh(
    "E1",
    ECDH,
    "EcdhBlind: drop BabyCheck(P')",
    [point("onPrime", "BabyCheck", "pPrimeX", "pPrimeY"), ""],
    "EcdhBlind rejects a forged off-curve subgroup hint",
  ),
  ecdh(
    "E2",
    ECDH,
    "EcdhBlind: drop 8*P' === Pub",
    [`d3.xout === pubX;${IN}d3.yout === pubY;`, ""],
    SOUND_ECDH,
  ),
  ecdh("E3", ECDH, "EcdhBlind: drop the y half of 8*P' === Pub", ["d3.yout === pubY;", ""], SOUND_ECDH),
  same(
    "E4",
    ECDH,
    "EcdhBlind: drop BabyCheck(Pub)",
    [point("on", "BabyCheck", "pubX", "pubY"), ""],
    "P' is on the curve and three doubles force Pub = 8*P', so Pub is on the curve (lib/ecdh_blind.circom:54-67)",
  ),
  ecdh(
    "E5",
    ECDH,
    "EcdhBlind: drop NotIdentity(Pub)",
    [point("id", "NotIdentity", "pubX", "pubY"), ""],
    "EcdhBlind rejects the identity as the public key",
  ),
  same(
    "E6",
    ECDH,
    "EcdhBlind: drop e != 0",
    ["nonzero.out === 0;", ""],
    "e = 0 gives E = (0, 1), which NotIdentity(E) refuses (lib/ecdh_blind.circom:18, :69-75)",
  ),
  ecdh(
    "E7",
    ECDH,
    "EcdhBlind: drop NotIdentity(E)",
    [point("eId", "NotIdentity", "Ex", "Ey"), ""],
    SOUND_ECDH,
  ),
];

const liq = killed("cb2-health-liq.test.mjs");
const H = [
  same(
    "H1",
    LIQ,
    "health_liq: drop the split conservation",
    ["lenderAmt + surplus + q_kf + lane.fee === collAmt;", ""],
    "a linear consequence of the definitions of lenderAmt and surplus (health/health_liq.circom:208, :211)",
  ),
  same(
    "H2",
    LIQ,
    "health_liq: drop lenderAmt range",
    [range("lR", "lenderAmt"), ""],
    "the lender note ranges the same amount to 64 bits (health/health_liq.circom:226-227, lib/note.circom:14-15)",
  ),
  same(
    "H3",
    LIQ,
    "health_liq: drop surplus range",
    [range("sR", "surplus"), ""],
    "the surplus note ranges the same amount to 64 bits (health/health_liq.circom:230-231, lib/note.circom:14-15)",
  ),
  liq(
    "H4",
    LIQ,
    "health_liq: drop fee base = seized",
    ["base === seized.out;", ""],
    "health liquidation rejects a zero fee base that skips the protocol fee",
  ),
  liq(
    "H5",
    LIQ,
    "health_liq: drop fee_bps + keeper_bps <= bonus",
    ["leSum.out === 1;", ""],
    "health liquidation rejects fee plus keeper one bps above the bonus",
  ),
  liq(
    "H6",
    LIQ,
    "health_liq: drop spot over-line",
    ["overS.over === 1;", ""],
    "health liquidation rejects a loan that is healthy at spot",
  ),
  liq(
    "H7",
    LIQ,
    "health_liq: drop ema over-line",
    ["overE.over === 1;", ""],
    "health liquidation rejects a loan that is healthy at ema",
  ),
  same(
    "H8",
    LIQ,
    "health_liq: drop keeper_bps <= 10000",
    ["leK.out === 1;", ""],
    "keeper_bps <= fee_bps + keeper_bps <= bonus_bps <= 10000 (health/health_liq.circom:104-105, :113-116, :121-129)",
  ),
  same(
    "H9",
    LIQ,
    "health_liq: drop target range",
    [range("targetR", "q_target"), ""],
    "CollFor ranges the same q_target to 64 bits (health/health_liq.circom:171, lib/value.circom:195-196)",
  ),
];

export const LIB = { gate: GATE, mutants: [...D, ...V, ...F, ...E, ...H] };
