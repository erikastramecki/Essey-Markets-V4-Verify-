// Z1 LoanSettle short mutant list (the owner's Z1 answers, CEREMONY-VPS row: "the short list per circuit").
// Each entry is one edit of a scratch copy. `by` names the check in mutants.checks.mjs that must turn red;
// without it any check may. MUTANTS.md is this list, one line per mutant (test/z1-c1-mutants.test.mjs).

import { loanSettleChecks } from "./mutants.checks.mjs";

const LS = "loan_settle/loan_settle.circom";

export const mutant = (file) => (id, find, replace, by) => ({
  id,
  file,
  edits: [[find, replace]],
  ...(by ? { by: [by] } : {}),
});
const m = mutant(LS);
const line = (s) => `    ${s}\n`;
const drop = (id, s, by) => m(id, line(s), "", by);
const rewire = (id, to, from, other, by) =>
  m(id, line(`${to} <== ${from};`), line(`${to} <== ${other};`), by);

export const LOAN_SETTLE_MUTANTS = [
  drop("tree-root-off", "tree.root === root;", "refused: the lock is not in the tree"),
  drop(
    "enc-point-free",
    "b === blindH.out;",
    "refused: the borrower's own enc point under the lender's lock",
  ),
  rewire("path-index-zero", "tree.pathIndices", "lockIndex", "0"),
  rewire("lock-round-1", "lf.inputs[2]", "0", "1", "refused: a round-1 lock of the same loan"),
  rewire("lock-field-is-loan-key", "lock.field", "lf.out", "loanKey"),
  rewire("lock-amount-is-collateral", "lock.amount", "principal", "collAmt"),
  rewire("lock-unlock-zero", "lock.unlock_s", "unlock_s", "0"),
  rewire("nlock-is-the-leaf", "nLock", "lock.N", "lock.lock"),
  rewire("rate-not-posted", "intr.rate_bps", "max_rate_bps", "0"),
  m(
    "terms-owed-maturity-swapped",
    line("terms.owed <== intr.owed;") + line("terms.maturity_s <== maturity;"),
    line("terms.owed <== maturity;") + line("terms.maturity_s <== intr.owed;"),
  ),
  rewire("terms-rate-zero", "terms.rate_bps", "max_rate_bps", "0"),
  drop("base-free", "base === principal;", "refused: base 10 F for a principal under 10 F"),
  rewire("fee-off", "lane.on", "1", "0", "fixture: flat_fee"),
  m(
    "net-keeps-the-fee",
    line("signal net <== principal - lane.fee;"),
    line("signal net <== principal;"),
    "fixture: flat_fee",
  ),
  drop("ltv-off", "ltv.over === 0;", "refused: one unit over the LTV line"),
  rewire(
    "ltv-on-principal",
    "ltv.owed",
    "intr.owed",
    "principal",
    "refused: owed over the line, principal under it",
  ),
  rewire("ctx-price-digest-constant", "hc.inputs[8]", "priceH.out", "0"),
  rewire("pad0-pk-zero", "pad0.pk", "padPk0", "0"),
  rewire("hout-pad1-is-pad0", "ho.inputs[5]", "pad1.out", "pad0.out"),
  rewire("dummy-seed-zero", "dummy.seed", "dummySeed", "0"),
  drop("relayer-fee-free", "relayer_fee === 0;", "refused: relayer_fee 7"),
  ...feeFlatMutants(),
];

/** Scope §3.5's two FeeFlat mutations (lib/fee_flat.circom:72, :61), one copy per list that uses FeeFlat. */
export function feeFlatMutants() {
  const ff = mutant("lib/fee_flat.circom");
  return [
    ff("fee-flat-cap-off", line("feeCap.out === 1;"), "", "refused: principal one unit under 10 F"),
    ff("fee-flat-fee-is-q", line("fee <== live * fee_min;"), line("fee <== live * q;"), "fixture: flat_fee"),
  ];
}

export const LOAN_SETTLE = {
  main: LS,
  nPublic: 6,
  mutants: LOAN_SETTLE_MUTANTS,
  checks: loanSettleChecks,
  scratch: "/srv/essey/wt/Z1-mut/loan_settle",
  sources: ["lib", "loan_settle"],
};

/** One MUTANTS.md line: the id, the anchor it replaces, the replacement and the check that must kill it. */
export function mdLine({ id, file, edits, by }) {
  const show = (s) => `\`${s.trim().replace(/\n\s*/g, " / ")}\``;
  const [find, replace] = edits[0];
  const where = file.startsWith("lib/") ? ` (${file})` : "";
  return `- ${id}${where}: ${show(find)} -> ${replace.trim() ? show(replace) : "(deleted)"}; killed by ${by ? by[0] : "any check"}`;
}
