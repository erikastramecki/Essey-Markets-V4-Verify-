// What Z1 LoanSettle must accept and refuse. joinsplit/mutants.run.mjs runs the list against every mutant,
// test/z1-c1-checks.test.mjs against the merged circuit, test/z1-c1-mutants.test.mjs against ref.mjs.

import { readFileSync } from "node:fs";
import { point } from "../../../scripts/v3/spikes/crypto.mjs";
import { OUTPUTS, lockField, loanSettleCase, loanSettleCases, offerOf, offerTree } from "./ref.mjs";

const FIXTURES = JSON.parse(readFileSync(new URL("./fixtures.json", import.meta.url), "utf8"));
const F2 = 60_000n;

// No value equals the fixtures'; the flat fee is on.
export const OTHER = {
  loanKey: 302n,
  principal: 2_345_678n,
  maxRate: 900n,
  termMs: 172_800_500n,
  borrowerSk: 303n,
  collAmt: 7_000_001n,
  collBlind: 304n,
  saltReq: 305n,
  pkB: 306n,
  blindB: 307n,
  e: 6n,
  now: 1_750_000_125n,
  extHash: 4242n,
  bps: 1n,
  feeMin: F2,
  feeMax: F2,
  eph: 7n,
  cfg: 2n,
  treasurySk: 10n,
  feeSk: 5n,
  feeSalt: 12n,
  before: 5,
  offer: { lenderSk: 311n, encScalar: 412n, ns: 513n, unlockS: 1_750_100_015n },
  ltv: 9000n,
  padPk0: 320n,
  padBlind0: 321n,
  padPk1: 322n,
  padBlind1: 323n,
  dummySeed: 324n,
};

/** The honest input with its lock rebuilt under another round's field and put in the tree. */
export function lockOfRound(C, c, round) {
  const offer = offerOf(C, lockField(C, c.input.loanKey, round), c.input.principal, c.v.offer);
  const tree = offerTree(C, offer.lock, c.v.before, c.input.loanKey);
  return { ...c.input, lockIndex: tree.index, lockPath: tree.path, root: tree.root };
}

/** The honest input with the lock untouched but a borrower-chosen enc point (ruling R5). */
export function withOwnEncPoint(C, input) {
  const own = point(C, 777n);
  return { ...input, encX: own[0], encY: own[1] };
}

/** Collateral with value exactly `owed + by` at price 1 and no decimals, line at 100%. */
export const atTheLine = (owed, by) => ({
  pClaim: 1n,
  cDec: 0n,
  lDec: 0n,
  expo: 0n,
  ltv: 10_000n,
  collAmt: owed + by,
});

export const publicCount = (n) => (built) =>
  built.counts.nPublic === n ? null : `${built.counts.nPublic} public signals`;

export function loanSettleChecks(C) {
  const checks = Object.entries(loanSettleCases(C)).map(([name, c]) => ({
    name: `fixture: ${name}`,
    input: c.input,
    expect: FIXTURES.cases[name].publics.map(BigInt),
  }));
  const accepted = (name, c) => checks.push({ name: `accepted: ${name}`, input: c.input, expect: c.publics });
  const refused = (name, input) => checks.push({ name: `refused: ${name}`, input, expect: "refused" });

  const honest = loanSettleCase(C);
  const owed = honest.parts.owed;
  accepted("other loan, offer, leaf, keys, clock, fee config and ext", loanSettleCase(C, OTHER));
  accepted("collateral exactly on the LTV line", loanSettleCase(C, atTheLine(owed, 0n)));

  refused("the lock is not in the tree", { ...honest.input, root: honest.input.root + 1n });
  refused("the borrower's own enc point under the lender's lock", withOwnEncPoint(C, honest.input));
  refused("a round-1 lock of the same loan", lockOfRound(C, honest, 1n));
  const underTenF = { bps: 1n, feeMin: F2, feeMax: F2, principal: 10n * F2 - 1n };
  refused("base 10 F for a principal under 10 F", { ...loanSettleCase(C, underTenF).input, base: 10n * F2 });
  refused("principal one unit under 10 F", loanSettleCase(C, underTenF).input);
  refused("one unit over the LTV line", loanSettleCase(C, atTheLine(owed, -1n)).input);
  refused(
    "owed over the line, principal under it",
    loanSettleCase(C, atTheLine(honest.input.principal, 0n)).input,
  );
  refused("relayer_fee 7", loanSettleCase(C, { relayerFee: 7n }).input);

  checks.push({ name: `probe: ${OUTPUTS.length} public signals`, probe: publicCount(OUTPUTS.length) });
  return checks;
}
