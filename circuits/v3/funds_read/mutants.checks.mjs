// What FundsRead must accept and refuse. joinsplit/mutants.run.mjs runs the list against every mutant.

import { readFileSync } from "node:fs";
import { R } from "../../../scripts/v3/spikes/crypto.mjs";
import { CASES, PUBLIC_ORDER, fundsReadCase } from "./ref.mjs";

const FIXTURES = JSON.parse(readFileSync(new URL("./fixtures.json", import.meta.url), "utf8"));
const F = 100_000n;
const U64 = 1n << 64n;
const inverse = (x) => {
  let [result, base, e] = [1n, x % R, R - 2n];
  for (; e > 0n; e >>= 1n, base = (base * base) % R) if (e & 1n) result = (result * base) % R;
  return result;
};
// 10 * TENTH = 1 in the field: a fee_min no u64 config holds, whose floor wraps to 1 without the range.
const TENTH = inverse(10n);

// A public signal no constraint mentions gets a zero term in a Groth16 key: a proof then verifies
// with any value in that slot. A witness cannot show this, so the probe reads the .r1cs.
export function publicWireUse(r1csPath) {
  const buf = readFileSync(r1csPath);
  const sections = new Map();
  let at = 12;
  for (let k = 0; k < buf.readUInt32LE(8); k++) {
    sections.set(buf.readUInt32LE(at), at + 12);
    at += 12 + Number(buf.readBigUInt64LE(at + 4));
  }
  const fieldBytes = buf.readUInt32LE(sections.get(1));
  const counts = sections.get(1) + 4 + fieldBytes;
  const nPublic = buf.readUInt32LE(counts + 4) + buf.readUInt32LE(counts + 8);
  const nCombos = 3 * buf.readUInt32LE(counts + 24);
  const used = new Set();
  at = sections.get(2);
  for (let k = 0; k < nCombos; k++) {
    const n = buf.readUInt32LE(at);
    at += 4;
    for (let t = 0; t < n; t++, at += 4 + fieldBytes) {
      const wire = buf.readUInt32LE(at);
      if (wire >= 1 && wire <= nPublic) used.add(wire);
    }
  }
  const unused = [];
  for (let wire = 1; wire <= nPublic; wire++) if (!used.has(wire)) unused.push(wire);
  return { nPublic, unused };
}

function publicsProbe(built) {
  const { nPublic, unused } = publicWireUse(built.r1cs);
  if (nPublic !== PUBLIC_ORDER.length) return `${nPublic} public signals`;
  return unused.length ? `public wire ${unused.join(", ")} is in no constraint` : null;
}

export function fundsReadChecks(C) {
  const checks = Object.keys(CASES).map((name) => ({
    name: `fixture: ${name}`,
    input: fundsReadCase(C, CASES[name]).input,
    expect: FIXTURES.cases[name].publics.map(BigInt),
  }));
  const accepted = (name, over) => {
    const c = fundsReadCase(C, over);
    checks.push({ name: `accepted: ${name}`, input: c.input, expect: c.publics });
  };
  const refused = (name, input) => checks.push({ name: `refused: ${name}`, input, expect: "refused" });
  const refusedCase = (name, over) => refused(name, fundsReadCase(C, over).input);

  accepted("a non-flat opening floors at 10 * fee_min", {
    amount: 30n,
    fee: { bps: 5n, feeMin: 3n, feeMax: 9n },
  });
  accepted("other note, index, bind and config", {
    amount: 2n * F * 10n,
    sk: 91n,
    blinding: 92n,
    index: 2,
    nonce: 11n,
    viewer: `0x${"0d".repeat(32)}`,
    fee: { F, cfg: 4n },
  });

  const t = fundsReadCase(C, CASES.funds_exact_floor).input;
  refusedCase("one unit under the floor", { amount: 10n * F - 1n, fee: { F } });
  refusedCase("zero note under a rate-0 opening", { amount: 0n, fee: { bps: 0n, feeMin: 0n, feeMax: 0n } });
  refused("note not under the root", { ...t, blinding: t.blinding + 1n });
  refused("root + 1", { ...t, root: t.root + 1n });
  refused("path index 2^20", { ...t, pathIndices: t.pathIndices + (1n << 20n) });
  refusedCase("amount 2^64 in the tree", { amount: U64, fee: { F } });
  refusedCase("fee_min 10^-1 mod r (the floor wraps to 1)", {
    amount: F,
    fee: { bps: 1n, feeMin: TENTH, feeMax: TENTH },
  });
  const six = fundsReadCase(C, { amount: 6n * F, fee: { F } }).input;
  refused("fee_min lowered under the same commit", { ...six, fee_min: F / 2n });
  checks.push({ name: "probe: 4 public signals, each in a constraint", probe: publicsProbe });
  return checks;
}
