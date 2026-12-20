// What CollLock must accept and refuse (MUT-COLL). Same shape as loan_repay/mutants.checks.mjs:
// joinsplit/mutants.run.mjs runs the list against every mutant.

import { R, commitmentOf, nullifierOf } from "../../../scripts/v3/spikes/crypto.mjs";
import { collLockCase } from "./ref.mjs";

const U64 = 1n << 64n;
const FULL = { in0: U64 - 1n, in1: U64 - 1n };
const FEE_ON = { bps: 37n, feeMin: 2n, feeMax: 500n, relayer_fee: 7n, cAmt: 93n };
const OTHER = {
  in0: 5_000n,
  sk0: 29n,
  blind0: 30n,
  in1: 3_000n,
  sk1: 31n,
  blind1: 32n,
  amt: 7_000n,
  lockPk: 77n,
  b: 78n,
  cAmt: 997n,
  cPk: 73n,
  cBlind: 74n,
  relayer_fee: 3n,
  loanKey: 0x77n,
  extHash: 68n,
  padPk0: 61n,
  padBlind0: 62n,
  padPk1: 63n,
  padBlind1: 64n,
  bps: 100n,
  feeMin: 1n,
  feeMax: 900n,
  eph: 5n,
  cfg: 2n,
};

const publicCount = (built) => (built.counts.nPublic === 6 ? null : `${built.counts.nPublic} public signals`);

export function collLockChecks(C) {
  const checks = [];
  const accepted = (name, c) => checks.push({ name: `accepted: ${name}`, input: c.input, expect: c.publics });
  const refused = (name, input) => checks.push({ name: `refused: ${name}`, input, expect: "refused" });
  const witnessOf = (over) => collLockCase(C, over).input;

  const base = collLockCase(C);
  checks.push({ name: "fixture: default", input: base.input, expect: base.publics });
  accepted("fee config on, relayer fee 7", collLockCase(C, FEE_ON));
  accepted("other notes, lock, keys, loan, ext, ephemeral and config", collLockCase(C, OTHER));
  const z = collLockCase(C, { in1: 0n, amt: 200n, cAmt: 100n });
  const junk = z.input.inPathElements.map((row) => [...row]);
  junk[1][3] += 1n;
  checks.push({
    name: "accepted: zero-amount input with a junk path",
    input: { ...z.input, inPathElements: junk },
    expect: z.publics,
  });

  refused("fee base 100 at 10 percent", witnessOf({ base: 100n, bps: 1000n, feeMax: U64 - 1n, cAmt: 90n }));
  refused("fee base 100 with the fee off", witnessOf({ base: 100n }));
  refused("change raised by 1", witnessOf({ cAmt: 101n }));
  refused("lock raised by 1", witnessOf({ amt: 401n }));
  refused("prover keeps the relayer fee", witnessOf({ relayer_fee: 7n }));
  refused("relayer_fee R - 1 funds extra change", witnessOf({ relayer_fee: R - 1n, cAmt: 101n }));
  refused("relayer_fee 2^64", witnessOf({ ...FULL, amt: U64 - 2n, cAmt: 0n, relayer_fee: U64 }));
  refused("change 2^64", witnessOf({ ...FULL, amt: U64 - 2n, cAmt: U64 }));
  refused("lock 2^64", witnessOf({ ...FULL, amt: U64, cAmt: U64 - 2n }));
  refused("change wraps the field", witnessOf({ amt: 600n, cAmt: R - 100n }));
  refused("lock wraps the field", witnessOf({ amt: R - 100n, cAmt: 600n }));
  refused("fee q 1", { ...base.input, q: 1n });
  refused("fee r 1", { ...base.input, r: 1n });

  const t = base.input;
  refused("n0 + 1", { ...t, n0: t.n0 + 1n });
  refused("one note spent in both inputs", {
    ...t,
    n1: t.n0,
    inAmount: [t.inAmount[0], t.inAmount[0]],
    inPrivateKey: [t.inPrivateKey[0], t.inPrivateKey[0]],
    inBlinding: [t.inBlinding[0], t.inBlinding[0]],
    inPathIndices: [t.inPathIndices[0], t.inPathIndices[0]],
    inPathElements: [t.inPathElements[0], t.inPathElements[0]],
    cAmt: 2n * t.inAmount[0] - t.amt,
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

  // With n1 private, witness[1..6] is unchanged: only the compiled public count shows it.
  checks.push({ name: "probe: 6 public signals", probe: publicCount });
  return checks;
}
