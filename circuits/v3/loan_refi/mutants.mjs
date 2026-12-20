// Z1 LoanRefiSettle short mutant list (the owner's Z1 answers, CEREMONY-VPS row: "the short list per circuit").
// Same format as loan_settle/mutants.mjs. MUTANTS.md is this list, one line per mutant.

import { feeFlatMutants, mutant } from "../loan_settle/mutants.mjs";
import { loanRefiChecks } from "./mutants.checks.mjs";

const LR = "loan_refi/loan_refi.circom";
const m = mutant(LR);
const line = (s) => `    ${s}\n`;
const drop = (id, s, by) => m(id, line(s), "", by);
const rewire = (id, to, from, other, by) =>
  m(id, line(`${to} <== ${from};`), line(`${to} <== ${other};`), by);

export const LOAN_REFI_MUTANTS = [
  drop("round-zero-allowed", "roundZ.out === 0;", "refused: round 0"),
  drop("tree-root-off", "tree.root === root;", "refused: the lock is not in the tree"),
  drop(
    "enc-point-free",
    "b === blindH.out;",
    "refused: the borrower's own enc point under the lender's lock",
  ),
  rewire("path-index-zero", "tree.pathIndices", "lockIndex", "0"),
  rewire("lock-round-0", "lf.inputs[2]", "round", "0", "refused: a round-0 lock of the same loan"),
  rewire("lock-amount-is-collateral", "lock.amount", "principal", "collAmt"),
  rewire("lock-unlock-zero", "lock.unlock_s", "unlock_s", "0"),
  rewire("nlock-is-the-leaf", "nLock", "lock.N", "lock.lock"),
  rewire("rate-not-posted", "intr.rate_bps", "max_rate_bps", "0"),
  m(
    "terms-owed-maturity-swapped",
    line("terms.owed <== intr.owed;") + line("terms.maturity_s <== maturity;"),
    line("terms.owed <== maturity;") + line("terms.maturity_s <== intr.owed;"),
  ),
  m(
    "old-terms-owed-maturity-swapped",
    line("termsOld.owed <== owedOld;") + line("termsOld.maturity_s <== maturityOld;"),
    line("termsOld.owed <== maturityOld;") + line("termsOld.maturity_s <== owedOld;"),
  ),
  rewire("old-terms-lender-is-new", "termsOld.lenderPk", "lenderPkOld", "lenderPk"),
  drop("base-free", "base === principal;", "refused: base 10 F for a principal under 10 F"),
  rewire("fee-off", "lane.on", "1", "0", "fixture: flat_fee"),
  m(
    "rest-keeps-the-fee",
    line("signal paySum <== owedOld + lane.fee;"),
    line("signal paySum <== owedOld;"),
    "fixture: flat_fee",
  ),
  rewire("payoff-amount-zero", "payNote.amount", "owedOld", "0"),
  drop("ltv-off", "ltv.over === 0;", "refused: one unit over the LTV line"),
  rewire(
    "ltv-on-principal",
    "ltv.owed",
    "intr.owed",
    "principal",
    "refused: owed over the line, principal under it",
  ),
  rewire("old-price-digest-constant", "hold.inputs[3]", "priceH.out", "0"),
  rewire("pad-pk-zero", "pad.pk", "padPk", "0"),
  rewire("hout-payoff-is-pad", "ho.inputs[4]", "payNote.out", "pad.out"),
  rewire("dummy-seed-zero", "dummy.seed", "dummySeed", "0"),
  drop("relayer-fee-free", "relayer_fee === 0;", "refused: relayer_fee 7"),
  ...feeFlatMutants(),
];

export const LOAN_REFI = {
  main: LR,
  nPublic: 7,
  mutants: LOAN_REFI_MUTANTS,
  checks: loanRefiChecks,
  scratch: "/srv/essey/wt/Z1-mut/loan_refi",
  sources: ["lib", "loan_refi"],
};
