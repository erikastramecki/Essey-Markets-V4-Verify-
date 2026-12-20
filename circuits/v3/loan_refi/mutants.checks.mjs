// What Z1 LoanRefiSettle must accept and refuse. joinsplit/mutants.run.mjs runs the list against every mutant,
// test/z1-c1-checks.test.mjs against the merged circuit, test/z1-c1-mutants.test.mjs against ref.mjs.

import { readFileSync } from "node:fs";
import {
  OTHER as SETTLE_OTHER,
  atTheLine,
  lockOfRound,
  publicCount,
  withOwnEncPoint,
} from "../loan_settle/mutants.checks.mjs";
import { OUTPUTS, loanRefiCase, loanRefiCases } from "./ref.mjs";

const FIXTURES = JSON.parse(readFileSync(new URL("./fixtures.json", import.meta.url), "utf8"));
const F2 = SETTLE_OTHER.feeMin;

export const OTHER = {
  ...SETTLE_OTHER,
  round: 3n,
  principalOld: 1_500_000n,
  rateOld: 350n,
  owedOld: 1_234_567n,
  maturityOld: 1_749_000_000n,
  lenderSkOld: 412n,
  encScalarOld: 13n,
  saltOld: 413n,
  eP: 9n,
  padPk: 414n,
  padBlind: 415n,
  dummySeed: 416n,
};

export function loanRefiChecks(C) {
  const checks = Object.entries(loanRefiCases(C)).map(([name, c]) => ({
    name: `fixture: ${name}`,
    input: c.input,
    expect: FIXTURES.cases[name].publics.map(BigInt),
  }));
  const accepted = (name, c) => checks.push({ name: `accepted: ${name}`, input: c.input, expect: c.publics });
  const refused = (name, input) => checks.push({ name: `refused: ${name}`, input, expect: "refused" });

  const honest = loanRefiCase(C);
  const underTenF = { bps: 1n, feeMin: F2, feeMax: F2, principal: 10n * F2 - 1n };
  const owed = honest.parts.owed;
  accepted(
    "other loan, round, offer, leaf, old terms, keys, clock, fee config and ext",
    loanRefiCase(C, OTHER),
  );
  accepted("collateral exactly on the LTV line", loanRefiCase(C, atTheLine(owed, 0n)));

  refused("the lock is not in the tree", { ...honest.input, root: honest.input.root + 1n });
  refused("the borrower's own enc point under the lender's lock", withOwnEncPoint(C, honest.input));
  refused("a round-0 lock of the same loan", lockOfRound(C, honest, 0n));
  refused("round 0", loanRefiCase(C, { round: 0n }).input);
  refused("base 10 F for a principal under 10 F", {
    ...loanRefiCase(C, { ...underTenF, owedOld: 300_000n }).input,
    base: 10n * F2,
  });
  refused("principal one unit under 10 F", loanRefiCase(C, { ...underTenF, owedOld: 300_000n }).input);
  refused("one unit over the LTV line", loanRefiCase(C, atTheLine(owed, -1n)).input);
  refused(
    "owed over the line, principal under it",
    loanRefiCase(C, atTheLine(honest.input.principal, 0n)).input,
  );
  refused("relayer_fee 7", loanRefiCase(C, { relayerFee: 7n }).input);
  refused("the payoff and the fee exceed the principal by 1", loanRefiCase(C, { owedOld: 1_000_001n }).input);

  checks.push({ name: `probe: ${OUTPUTS.length} public signals`, probe: publicCount(OUTPUTS.length) });
  return checks;
}
