// What JS4 must accept and refuse (A08). A check is data: an input and either the public
// signals it must yield or "refused". mutants.run.mjs runs the list against every mutant and
// test/a08-checks.test.mjs runs it against the merged circuit.

import { R, feeBundle, nullifierOf } from "../../../scripts/v3/spikes/crypto.mjs";
import { JS4_SPECS, js4Case, js4Cases } from "./ref.mjs";

const U64 = 1n << 64n;
const WIDE = 1_000_000_000n;

export function js4Checks(C) {
  const cases = js4Cases(C);
  const checks = Object.entries(cases).map(([name, c]) => ({
    name: `fixture: ${name}`,
    input: c.input,
    expect: c.publics,
  }));
  const refused = (name, input) => checks.push({ name: `refused: ${name}`, input, expect: "refused" });

  const t = cases.transfer_fee0.input;
  const w = cases.withdraw_bps100.input;
  const fee = cases.withdraw_bps100.fee;
  const rf = cases.transfer_relayer_fee.input;
  const sum = t.inAmount[0] + t.inAmount[1];
  const feeAt = (base) => feeBundle(C, { base, bps: 100n, feeMin: 0n, feeMax: WIDE }).inputs;

  const z = cases.withdraw_zero_input;
  const junk = z.input.inPathElements.map((row) => [...row]);
  junk[1][3] += 1n;
  checks.push({
    name: "accepted: zero-amount input with a junk path",
    input: { ...z.input, inPathElements: junk },
    expect: z.publics,
  });

  refused("withdraw flag 2", { ...t, withdraw: 2n });
  refused("transfer with publicAmount 5", { ...t, publicAmount: 5n, outAmount1: t.outAmount1 + 5n });
  refused("transfer with wd 100", { ...t, wd: 100n, base: 100n });
  refused("withdraw fee base under the amount paid out", {
    ...w,
    ...feeAt(1n),
    wd: 1n,
    outAmount1: w.outAmount1 + fee,
  });
  refused("withdraw with fee base 0", { ...w, ...feeAt(0n), outAmount1: w.outAmount1 + fee });
  refused("out0 raised by 1000", { ...w, outAmount0: w.outAmount0 + 1_000n });
  refused("prover keeps the protocol fee", { ...w, outAmount1: w.outAmount1 + fee });
  refused("prover keeps the relayer fee", { ...rf, outAmount1: rf.outAmount1 + rf.relayer_fee });
  refused("relayer_fee R - 10", { ...t, relayer_fee: R - 10n, outAmount1: t.outAmount1 + 10n });

  const half = { amount: U64 / 2n, sk: 2n, blind: 3n };
  const full = { ...JS4_SPECS.transfer_fee0, ins: [half, { ...half, sk: 4n, blind: 5n }] };
  const none = { amount: 0n, pk: 21n, blind: 22n };
  refused("relayer_fee 2^64", js4Case(C, { ...full, out0: none, witnessFee: U64 }).input);
  refused("out0 2^64", js4Case(C, { ...full, out0: { ...none, amount: U64 } }).input);
  refused("out amounts wrap the field", { ...t, outAmount0: U64, outAmount1: (sum - U64 + R) % R });

  refused("n0 + 1", { ...t, n0: t.n0 + 1n });
  refused("one note spent in both inputs", {
    ...t,
    n1: t.n0,
    inAmount: [t.inAmount[0], t.inAmount[0]],
    inPrivateKey: [t.inPrivateKey[0], t.inPrivateKey[0]],
    inBlinding: [t.inBlinding[0], t.inBlinding[0]],
    inPathIndices: [t.inPathIndices[0], t.inPathIndices[0]],
    inPathElements: [t.inPathElements[0], t.inPathElements[0]],
    outAmount1: 2n * t.inAmount[0] - t.outAmount0,
  });
  const badPath = t.inPathElements.map((row) => [...row]);
  badPath[0][3] += 1n;
  refused("path element changed", { ...t, inPathElements: badPath });
  refused("root + 1", { ...t, root: t.root + 1n });

  // Index 2^20 walks the same path as index 0. If accepted, one note has two nullifiers.
  const far = 1n << 20n;
  const note0 = cases.transfer_fee0.move.in_notes[0];
  refused("path index 2^20 (second nullifier for one note)", {
    ...t,
    inPathIndices: [far, t.inPathIndices[1]],
    n0: nullifierOf(C, note0, t.inPrivateKey[0], far),
  });
  return checks;
}
