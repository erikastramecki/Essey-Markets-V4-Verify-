// LoanRepay mutant list (MUT-A11). Each entry is one edit of a scratch copy; nothing here touches
// the tree. `by` names the check in mutants.checks.mjs that must turn red; without it any check may.
// `equivalent: true` marks a mutant that cannot be killed; `reason` is the source line that makes it so.

import { JS4_MUTANTS } from "../joinsplit/mutants.mjs";
import { loanRepayChecks } from "./mutants.checks.mjs";

const LR = "loan_repay/loan_repay.circom";
const MAIN = "component main {public [root, n0, n1]}";
const PUBLICS = "probe: 8 public signals";
const CONSERVE = "    js.sumIns === owed + lane.fee + cAmt + relayer_fee;\n";
const RELAYER_RANGE = "    component rf = U64();\n    rf.in <== relayer_fee;\n";

// The Terms2 wires, in their order in loan_repay.circom: [label, source, Terms2 port].
const TERMS = [
  ["owed", "owed", "owed"],
  ["maturity", "maturity_s", "maturity_s"],
  ["borrower", "borrowerPk", "borrowerPk"],
  ["lender", "lenderPk", "lenderPk"],
  ["principal", "principal", "principal"],
  ["rate", "rate", "rate_bps"],
  ["enc-x", "encX", "encX"],
  ["enc-y", "encY", "encY"],
  ["salt", "salt_t", "salt_t"],
];
const CTX = [
  ["domain", "DOM_A3()"],
  ["terms", "terms.terms"],
  ["fee-commit", "fee_commit"],
  ["lender-eph-x", "blind.Ex"],
  ["lender-eph-y", "blind.Ey"],
  ["fee-eph-x", "lane.ephX"],
  ["fee-eph-y", "lane.ephY"],
  ["fee-ct", "lane.fee_ct"],
  ["ext", "extHash"],
  ["relayer-fee", "relayer_fee"],
];
const LIB_BY = {
  "nullifier-unchecked": ["refused: n0 + 1"],
  "dup-nullifier-allowed": ["refused: one note spent in both inputs"],
  "root-check-off": ["refused: path element changed", "refused: root + 1"],
  "root-check-against-itself": ["refused: path element changed"],
  "root-check-on-zero-notes": ["accepted: zero-amount input with a junk path"],
  "note-range-off": ["refused: change 2^64", "refused: change wraps the field"],
  "u64-is-65-bits": ["refused: change 2^64", "refused: relayer_fee 2^64"],
  "path-index-21-bits": ["refused: path index 2^20 (second nullifier for one note)"],
};

const m = (id, edits, more = {}) => ({ id, file: LR, edits, ...more });
const wire = (to, from, other) => [[`${to} <== ${from};\n`, `${to} <== ${other};\n`]];
const swap = (a, b, x, y) => [
  [`    ${a} <== ${x};\n    ${b} <== ${y};\n`, `    ${a} <== ${y};\n    ${b} <== ${x};\n`],
];
const twice = (name) => wire(`js.${name}[i]`, `${name}[i]`, `${name}[0]`);

function hashTerms(prefix, slot, terms) {
  const unbound = terms.map(([label, from], k) => m(`${prefix}-${label}-unbound`, wire(slot(k), from, "0")));
  const swapped = terms
    .slice(1)
    .map(([label, from], k) =>
      m(`${prefix}-${terms[k][0]}-${label}-swapped`, swap(slot(k), slot(k + 1), terms[k][1], from)),
    );
  return [...unbound, ...swapped];
}

const JOIN_SPLIT = [
  m("js-root-is-n0", wire("js.root", "root", "n0")),
  m("nullifier-wires-swapped", swap("js.nullifier[0]", "js.nullifier[1]", "n0", "n1")),
  m("in-amount-first-twice", twice("inAmount")),
  m("in-key-first-twice", twice("inPrivateKey")),
  m("in-blinding-first-twice", twice("inBlinding")),
  m("in-index-first-twice", twice("inPathIndices")),
  m("in-path-first-twice", wire("js.inPathElements[i][j]", "inPathElements[i][j]", "inPathElements[0][j]")),
  m("root-not-public", [[MAIN, "component main {public [n0, n1]}"]]),
  m("n0-not-public", [[MAIN, "component main {public [root, n1]}"]]),
  m("n1-not-public", [[MAIN, "component main {public [root, n0]}"]], { by: [PUBLICS] }),
];

const LENDER = [
  ...hashTerms("terms", (k) => `terms.${TERMS[k][2]}`, TERMS),
  m("ecdh-scalar-is-fee-eph", wire("blind.e", "eL", "eph")),
  m("ecdh-pub-swapped", swap("blind.pubX", "blind.pubY", "encX", "encY")),
  m("lender-blind-domain", wire("rL.inputs[0]", "DOM_LBLIND()", "DOM_FBLIND()")),
  m("lender-blind-secret-unbound", wire("rL.inputs[1]", "blind.Sx", "0")),
  m("lender-blind-from-public-eph", wire("rL.inputs[1]", "blind.Sx", "blind.Ex")),
  m("lender-amount-is-principal", wire("ln.amount", "owed", "principal")),
  m("lender-amount-is-change", wire("ln.amount", "owed", "cAmt")),
  m("lender-pk-is-borrower", wire("ln.pk", "lenderPk", "borrowerPk")),
  m("lender-pk-is-payer", wire("ln.pk", "lenderPk", "cPk")),
  m("lender-blind-is-change-blind", wire("ln.blinding", "rL.out", "cBlind")),
  m("lender-pk-blind-swapped", swap("ln.pk", "ln.blinding", "lenderPk", "rL.out")),
  m("lender-note-is-its-blind", wire("lender_note", "ln.out", "rL.out")),
];

const FEE = [
  m("base-free", [["    base === owed;\n", ""]], { by: ["refused: fee base raised past the 10% rule"] }),
  m("base-is-principal", [["    base === owed;\n", "    base === principal;\n"]]),
  m("lane-on-off", wire("lane.on", "1", "0"), { by: ["fixture: repay_fee_flat"] }),
  m("lane-bps-forced-live", wire("lane.fee_bps", "fee_bps", "1"), {
    by: ["accepted: rate 0 with min 5 and max 50"],
  }),
  m("lane-base-zero", wire("lane.base", "base", "0")),
  m("lane-base-is-owed", wire("lane.base", "base", "owed"), {
    equivalent: true,
    reason: "loan_repay.circom:105 `base === owed;` forces the two wires to one value",
  }),
  m("lane-bps-zero", wire("lane.fee_bps", "fee_bps", "0")),
  m("lane-min-max-swapped", swap("lane.fee_min", "lane.fee_max", "fee_min", "fee_max")),
  m("lane-pk-zero", wire("lane.fee_pk", "fee_pk", "0")),
  m("lane-treasury-point-swapped", swap("lane.tX", "lane.tY", "tX", "tY")),
  m("lane-salt-zero", wire("lane.fee_salt", "fee_salt", "0")),
  m("lane-version-zero", wire("lane.cfg_version", "cfg_version", "0")),
  m("lane-eph-is-lender-scalar", wire("lane.eph", "eph", "eL")),
  m("lane-q-r-swapped", swap("lane.q", "lane.r", "q", "r"), {
    equivalent: true,
    reason: "../lib/fee_flat.circom:38 `q === 0;` and the next line fix both q and r to 0",
  }),
  m("lane-commit-zero", wire("lane.fee_commit", "fee_commit", "0")),
  m("fee-note-is-lender-note", wire("fee_note", "lane.fee_note", "ln.out")),
];

const CHANGE_AND_PAD = [
  m("change-amount-is-in0", wire("ch.amount", "cAmt", "inAmount[0]")),
  m("change-pk-blind-swapped", swap("ch.pk", "ch.blinding", "cPk", "cBlind")),
  m("change-is-lender-note", wire("change", "ch.out", "ln.out")),
  m("pad-amount-one", wire("pd.amount", "0", "1")),
  m("pad-pk-blind-swapped", swap("pd.pk", "pd.blinding", "padPk", "padBlind")),
  m("pad-is-change", wire("pad", "pd.out", "ch.out")),
];

const CONSERVATION = [
  m("relayer-fee-range-off", [[RELAYER_RANGE, ""]], {
    by: ["refused: relayer_fee R - 1 funds extra change", "refused: relayer_fee 2^64"],
  }),
  m("relayer-fee-range-65", [["    component rf = U64();\n", "    component rf = Range(65);\n"]], {
    by: ["refused: relayer_fee 2^64"],
  }),
  m("conservation-off", [[CONSERVE, ""]], {
    by: ["refused: change raised by 1", "refused: prover keeps the protocol fee"],
  }),
  m("conservation-no-owed", [["js.sumIns === owed + lane.fee", "js.sumIns === lane.fee"]]),
  m("conservation-no-fee", [[" === owed + lane.fee + cAmt", " === owed + cAmt"]], {
    by: ["refused: prover keeps the protocol fee"],
  }),
  m("conservation-no-change", [[" + cAmt + relayer_fee;\n", " + relayer_fee;\n"]]),
  m("conservation-no-relayer-fee", [[" + cAmt + relayer_fee;\n", " + cAmt;\n"]], {
    by: ["refused: prover keeps the relayer fee"],
  }),
];

const CONTEXT = [
  ...hashTerms("hctx", (k) => `hc.inputs[${k}]`, CTX),
  m("hctx-domain", wire("hc.inputs[0]", "DOM_A3()", "DOM_JS()")),
  m("hctx-ext-is-67", wire("hc.inputs[8]", "extHash", "67"), {
    by: ["accepted: other terms, keys, ephemerals, ext and relayer fee"],
  }),
  m("hctx-relayer-fee-is-7", wire("hc.inputs[9]", "relayer_fee", "7"), {
    by: ["fixture: repay_fee0"],
  }),
  m("hctx-is-terms", wire("hCtx", "hc.out", "terms.terms")),
];

const LIB = JS4_MUTANTS.filter((x) => x.file.startsWith("lib/")).map((x) => ({ ...x, by: LIB_BY[x.id] }));

export const LOAN_REPAY_MUTANTS = [
  ...JOIN_SPLIT,
  ...LENDER,
  ...FEE,
  ...CHANGE_AND_PAD,
  ...CONSERVATION,
  ...CONTEXT,
  ...LIB,
];

export const LOAN_REPAY = {
  main: LR,
  nPublic: 8,
  mutants: LOAN_REPAY_MUTANTS,
  checks: loanRepayChecks,
  scratch: "/srv/essey/wt/MUTA11-mut/loan_repay",
  sources: ["lib", "loan_repay"],
};
