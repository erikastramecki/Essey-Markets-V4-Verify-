// What LockBid must accept and refuse (MUT-C3). A check is data: an input and either the public
// signals it must yield or "refused"; a probe reads the compiled constraint file instead.
// joinsplit/mutants.run.mjs runs the list against every mutant, test/mut-c3-checks.test.mjs
// against the merged circuit.

import { readFileSync } from "node:fs";
import { R, commitmentOf, nullifierOf } from "../../../scripts/v3/spikes/crypto.mjs";
import { CASES, PUBLIC_ORDER, U64_MAX, lockBidCase } from "./ref.mjs";

const U64 = 1n << 64n;
const FIXTURES = JSON.parse(readFileSync(new URL("./fixtures.json", import.meta.url), "utf8"));

// A public signal no constraint mentions gets a zero term in a Groth16 key: a proof then verifies
// with any value in that slot. A witness cannot show this, so the check reads the .r1cs.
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

export function lockBidChecks(C) {
  const checks = Object.entries(CASES).map(([name, over]) => ({
    name: `fixture: ${name}`,
    input: lockBidCase(C, over).input,
    expect: FIXTURES.cases[name].publics.map(BigInt),
  }));
  const accepted = (name, c) => checks.push({ name: `accepted: ${name}`, input: c.input, expect: c.publics });
  const refused = (name, input) => checks.push({ name: `refused: ${name}`, input, expect: "refused" });
  const refusedCase = (name, over) => refused(name, lockBidCase(C, over).input);

  const t = lockBidCase(C).input;
  const funded = { in0: U64_MAX, in1: U64_MAX };

  accepted("another room", lockBidCase(C, { roomField: 84n }));
  const z = lockBidCase(C, CASES.single_note);
  z.input.inPathElements[1] = z.input.inPathElements[1].map((x) => x + 7n);
  accepted("zero-amount input with a junk path", z);

  refusedCase("bid one above the deposit", { v: 401n });
  refusedCase("bid -1", { v: R - 1n });
  refusedCase("lock raised by 1", { amount: 401n });
  refusedCase("change raised by 1", { chg: 101n });
  refusedCase("prover keeps the relayer fee", { relayer_fee: 7n });
  refusedCase("publicAmount 5 funds the lock", { amount: 405n, publicAmount: 5n });
  refusedCase("relayer fee 7 paid from nothing", { relayer_fee: 7n, publicAmount: 0n });
  refusedCase("relayer_fee -1 mints one coin of change", { chg: 101n, relayer_fee: R - 1n });
  refusedCase("relayer_fee 2^64", { ...funded, relayer_fee: U64, amount: U64 - 2n, chg: 0n });
  refusedCase("lock amount 2^64", { ...funded, amount: U64, chg: U64 - 2n });
  refusedCase("change 2^64", { ...funded, amount: U64 - 2n, chg: U64 });
  refusedCase("change wraps the field", { amount: 600n, chg: R - 100n });
  refusedCase("fee base 100", { base: 100n });
  refused("fee q 1", { ...t, q: 1n });
  refused("fee r 1", { ...t, r: 1n });

  refused("n0 + 1", { ...t, n0: t.n0 + 1n });
  const twice = lockBidCase(C, { chg: 200n }).input;
  for (const k of ["inAmount", "inPrivateKey", "inBlinding", "inPathIndices", "inPathElements"])
    twice[k] = [twice[k][0], twice[k][0]];
  refused("one note spent in both inputs", { ...twice, n1: twice.n0 });
  const badPath = t.inPathElements.map((row) => [...row]);
  badPath[0][3] += 1n;
  refused("path element changed", { ...t, inPathElements: badPath });
  refused("root + 1", { ...t, root: t.root + 1n });

  // Index 2^20 walks the same path as index 0. If accepted, one note has two nullifiers.
  const far = 1n << 20n;
  const note0 = commitmentOf(C, t.inAmount[0], t.inPrivateKey[0], t.inBlinding[0]);
  refused("path index 2^20 (second nullifier for one note)", {
    ...t,
    inPathIndices: [far, t.inPathIndices[1]],
    n0: nullifierOf(C, note0, t.inPrivateKey[0], far),
  });

  checks.push({ name: "probe: 7 public signals, each in a constraint", probe: publicsProbe });
  return checks;
}
