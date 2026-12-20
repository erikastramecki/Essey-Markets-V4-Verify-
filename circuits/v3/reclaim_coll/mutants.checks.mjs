// What ReclaimColl must accept and refuse (MUT-SS). Same shape as lock_bid/mutants.checks.mjs:
// joinsplit/mutants.run.mjs runs the list against every mutant, test/mut-ss-checks.test.mjs
// against the merged circuit.

import { readFileSync } from "node:fs";
import { R } from "../../../scripts/v3/spikes/crypto.mjs";
import { reclaimCollCase, reclaimCollCases } from "./ref.mjs";

const FIXTURES = JSON.parse(readFileSync(new URL("./fixtures.json", import.meta.url), "utf8"));
const U64 = 1n << 64n;
const LOCKED = { collAmt: 1_000_000n, loanKey: 0x10a4n };
const TENTH = { bps: 1000n, feeMin: 0n, feeMax: U64 - 1n };
const OTHER = {
  loanKey: 0x77n,
  borrowerSk: 71n,
  collAmt: 12_345n,
  collBlind: 33n,
  outPk: 99n,
  outB: 98n,
  relayerField: 77n,
  eph: 5n,
  bps: 37n,
  feeMax: 50_000n,
};

export function reclaimCollChecks(C) {
  const checks = Object.entries(reclaimCollCases(C)).map(([name, c]) => ({
    name: `fixture: ${name}`,
    input: c.input,
    expect: FIXTURES.cases[name].publics.map(BigInt),
  }));
  const accepted = (name, over) => {
    const c = reclaimCollCase(C, { ...LOCKED, ...over });
    checks.push({ name: `accepted: ${name}`, input: c.input, expect: c.publics });
  };
  const refused = (name, input) => checks.push({ name: `refused: ${name}`, input, expect: "refused" });
  const refusedCase = (name, over) => refused(name, reclaimCollCase(C, { ...LOCKED, ...over }).input);

  const other = reclaimCollCase(C, OTHER);
  checks.push({
    name: "accepted: other loan, owner, amount, output, relayer and ephemeral",
    input: other.input,
    expect: other.publics,
  });
  accepted("other ciphertexts", { encs: [new Uint8Array(128).fill(0x22)] });
  accepted("ciphertext hash r - 1", { encHash: R - 1n });
  accepted("other pads and dummy seed", {
    padPk0: 91n,
    padBlind0: 92n,
    padPk1: 93n,
    padBlind1: 94n,
    dummySeed: R - 2n,
  });

  const t = reclaimCollCase(C, LOCKED).input;
  refusedCase("output raised by 1", { outAmt: LOCKED.collAmt + 1n });
  refusedCase("output lowered by 1", { outAmt: LOCKED.collAmt - 1n });
  refusedCase("relayer fee 1 taken from the output", { relayer_fee: 1n });
  refusedCase("fee base 100 at 10 percent", { ...TENTH, base: 100n });
  refusedCase("fee base 100 with the fee off", { base: 100n });
  refusedCase("lock and output of 2^64", { collAmt: U64 });
  refused("fee q 1", { ...t, q: 1n });
  refused("fee r 1", { ...t, r: 1n });
  return checks;
}
