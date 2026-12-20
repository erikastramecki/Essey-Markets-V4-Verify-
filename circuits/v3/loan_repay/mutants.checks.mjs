// What LoanRepay must accept and refuse (MUT-A11). Same shape as joinsplit/mutants.checks.mjs:
// joinsplit/mutants.run.mjs runs the list against every mutant, test/mut-a11-checks.test.mjs
// against the merged circuit.

import { R, commitmentOf, nullifierOf } from "../../../scripts/v3/spikes/crypto.mjs";
import { loanRepayCase, loanRepayCases } from "./ref.mjs";

const U64 = 1n << 64n;
const FUNDED = { in0: 700_000n, in1: 400_000n, owed: 1_000_000n, principal: 950_000n };
const FULL = { in0: U64 - 1n, in1: U64 - 1n, owed: U64 - 2n };
const OTHER = {
  in0: 5_000n,
  sk0: 29n,
  blind0: 30n,
  in1: 3_000n,
  sk1: 31n,
  blind1: 32n,
  principal: 6_000n,
  rate: 700n,
  owed: 7_000n,
  maturity_s: 1_800_000_000n,
  borrowerSk: 70n,
  lenderSk: 71n,
  encSk: 8n,
  salt_t: 72n,
  eL: 7n,
  cPk: 73n,
  cBlind: 74n,
  padPk: 75n,
  padBlind: 76n,
  relayer_fee: 3n,
  extHash: 68n,
  bps: 100n,
  feeMin: 500n,
  feeMax: 500n,
  eph: 5n,
};
const FLAT_100K = { bps: 1n, feeMin: 100_000n, feeMax: 100_000n };

const publicCount = (built) => (built.counts.nPublic === 8 ? null : `${built.counts.nPublic} public signals`);

export function loanRepayChecks(C) {
  const cases = loanRepayCases(C);
  const checks = Object.entries(cases).map(([name, c]) => ({
    name: `fixture: ${name}`,
    input: c.input,
    expect: c.publics,
  }));
  const accepted = (name, input, expect) => checks.push({ name: `accepted: ${name}`, input, expect });
  const refused = (name, input) => checks.push({ name: `refused: ${name}`, input, expect: "refused" });
  const witnessOf = (over) => loanRepayCase(C, { ...FUNDED, ...over }).input;

  const z = cases.repay_exact_no_change;
  const junk = z.input.inPathElements.map((row) => [...row]);
  junk[1][3] += 1n;
  accepted("zero-amount input with a junk path", { ...z.input, inPathElements: junk }, z.publics);
  const other = loanRepayCase(C, OTHER);
  accepted("other terms, keys, ephemerals, ext and relayer fee", other.input, other.publics);
  const rateOff = loanRepayCase(C, { ...FUNDED, bps: 0n, feeMin: 5n, feeMax: 50n });
  accepted("rate 0 with min 5 and max 50", rateOff.input, rateOff.publics);

  refused("fee base raised past the 10% rule", witnessOf({ ...FLAT_100K, owed: 900_000n, base: 1_000_000n }));
  refused("change raised by 1", witnessOf({ cAmt: 100_001n }));
  refused("prover keeps the protocol fee", witnessOf({ ...FLAT_100K, cAmt: 100_000n }));
  refused("prover keeps the relayer fee", witnessOf({ relayer_fee: 7n, cAmt: 100_000n }));
  refused("relayer_fee R - 1 funds extra change", witnessOf({ relayer_fee: R - 1n, cAmt: 100_001n }));
  refused("relayer_fee 2^64", witnessOf({ ...FULL, cAmt: 0n, relayer_fee: U64 }));
  refused("change 2^64", witnessOf({ ...FULL, cAmt: U64 }));
  refused("change wraps the field", witnessOf({ owed: 1_200_000n, cAmt: R - 100_000n }));

  const t = cases.repay_fee0.input;
  refused("n0 + 1", { ...t, n0: t.n0 + 1n });
  refused("one note spent in both inputs", {
    ...t,
    n1: t.n0,
    inAmount: [t.inAmount[0], t.inAmount[0]],
    inPrivateKey: [t.inPrivateKey[0], t.inPrivateKey[0]],
    inBlinding: [t.inBlinding[0], t.inBlinding[0]],
    inPathIndices: [t.inPathIndices[0], t.inPathIndices[0]],
    inPathElements: [t.inPathElements[0], t.inPathElements[0]],
    cAmt: 2n * t.inAmount[0] - t.owed,
  });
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

  // With n1 private, witness[1..8] is unchanged: only the compiled public count shows it.
  checks.push({ name: "probe: 8 public signals", probe: publicCount });
  return checks;
}
