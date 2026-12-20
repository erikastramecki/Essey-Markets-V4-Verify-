// What DEP must accept and refuse (A08). Same shape as joinsplit/mutants.checks.mjs.

import { depCase, depCases } from "./ref.mjs";

const U64 = 1n << 64n;
const P = 21888242871839275222246405745257275088548364400416034343698204186575808495617n;
const ONE_PERCENT = { bps: 100n, feeMin: 0n, feeMax: 1_000_000_000n };

export function depChecks(C) {
  const checks = Object.entries(depCases(C)).map(([name, c]) => ({
    name: `fixture: ${name}`,
    input: c.input,
    expect: c.publics,
  }));
  const note = { pk: 31n, blind: 32n, base: 100n, fee: ONE_PERCENT };
  // Fee 1 on base 100. At value 2^64 the note amount still fits 64 bits, so only the value range objects.
  checks.push({
    name: "refused: value 2^64",
    input: depCase(C, { ...note, value: U64 }).input,
    expect: "refused",
  });
  checks.push({
    name: "refused: fee above the value",
    input: depCase(C, { ...note, value: 0n }).input,
    expect: "refused",
  });
  // fee_bps = p-1 passes LessEqThan(14) by wrap (sum fits in 15 bits and the high bit is 0)
  // and, with base 0, the division and the fee are 0. Num2Bits(14) is what rejects it.
  // Move stores fee_bps as a u64 bounded by the config setter; this field element is not that u64.
  checks.unshift({
    name: "r3 v3-lib-fee_lane-FeeLane-L53",
    input: depCase(C, {
      value: 0n,
      pk: 31n,
      blind: 32n,
      base: 0n,
      fee: { bps: P - 1n, feeMin: 0n, feeMax: 0n },
    }).input,
    expect: "refused",
  });
  return checks;
}
