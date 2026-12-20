// CollLock mutant list (MUT-COLL). Each entry is one edit of a scratch copy; nothing here touches
// the tree. `by` names the check in mutants.checks.mjs that must turn red; without it any check may.
// `equivalent: true` marks a mutant that cannot be killed; `reason` is the source line that makes it so.

import { JS4_MUTANTS } from "../joinsplit/mutants.mjs";
import { collLockChecks } from "./mutants.checks.mjs";

const CL = "coll_lock/coll_lock.circom";
const MAIN = "component main {public [root, n0, n1]}";
const PUBLICS = "probe: 6 public signals";
const OTHER = "accepted: other notes, lock, keys, loan, ext, ephemeral and config";
const FEE_ON = "accepted: fee config on, relayer fee 7";
const CONSERVE = "    js.sumIns === amt + cAmt + lane.fee + relayer_fee;\n";
const RELAYER_RANGE = "    component rf = U64();\n    rf.in <== relayer_fee;\n";
const NO_FEE = `base === 0 (${CL}:87) makes rateCap 0 (lib/fee_lane.circom:108), so feeCap.out === 1 (lib/fee_lane.circom:116) with fee ranged (lib/fee_lane.circom:105) forces lane.fee 0`;

const CTX = [
  ["domain", "DOM_CL()"],
  ["loan-key", "loanKey"],
  ["fee-commit", "fee_commit"],
  ["fee-eph-x", "lane.ephX"],
  ["fee-eph-y", "lane.ephY"],
  ["fee-ct", "lane.fee_ct"],
  ["ext", "extHash"],
  ["relayer-fee", "relayer_fee"],
];
const OUT = [
  ["domain", "DOM_CL()"],
  ["change", "change"],
  ["fee-note", "fee_note"],
  ["pad0", "pad0.out"],
  ["pad1", "pad1.out"],
];
const LIB_BY = {
  "nullifier-unchecked": ["refused: n0 + 1"],
  "dup-nullifier-allowed": ["refused: one note spent in both inputs"],
  "root-check-off": ["refused: path element changed", "refused: root + 1"],
  "root-check-against-itself": ["refused: path element changed"],
  "root-check-on-zero-notes": ["accepted: zero-amount input with a junk path"],
  "note-range-off": ["refused: change 2^64", "refused: lock 2^64", "refused: change wraps the field"],
  "u64-is-65-bits": ["refused: change 2^64", "refused: lock 2^64", "refused: relayer_fee 2^64"],
  "path-index-21-bits": ["refused: path index 2^20 (second nullifier for one note)"],
};

const m = (id, edits, more = {}) => ({ id, file: CL, edits, ...more });
const wire = (to, from, other) => [[`${to} <== ${from};\n`, `${to} <== ${other};\n`]];
const swap = (a, b, x, y) => [
  [`    ${a} <== ${x};\n    ${b} <== ${y};\n`, `    ${a} <== ${y};\n    ${b} <== ${x};\n`],
];
const twice = (name) => wire(`js.${name}[i]`, `${name}[i]`, `${name}[0]`);

function hashTerms(prefix, component, terms) {
  const slot = (k) => `${component}.inputs[${k}]`;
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

const LOCK_AND_CHANGE = [
  m("lock-amount-unbound", wire("lk.amount", "amt", "0")),
  m("lock-amount-is-change", wire("lk.amount", "amt", "cAmt")),
  m("lock-pk-unbound", wire("lk.pk", "lockPk", "0")),
  m("lock-pk-is-change-pk", wire("lk.pk", "lockPk", "cPk")),
  m("lock-blind-unbound", wire("lk.blinding", "b", "0")),
  m("lock-pk-blind-swapped", swap("lk.pk", "lk.blinding", "lockPk", "b")),
  m("lock-is-lock-pk", wire("lock", "lk.out", "lockPk")),
  m("change-amount-unbound", wire("ch.amount", "cAmt", "0")),
  m("change-amount-is-lock", wire("ch.amount", "cAmt", "amt")),
  m("change-pk-unbound", wire("ch.pk", "cPk", "0")),
  m("change-blind-unbound", wire("ch.blinding", "cBlind", "0")),
  m("change-pk-blind-swapped", swap("ch.pk", "ch.blinding", "cPk", "cBlind")),
  m("change-is-lock", wire("change", "ch.out", "lk.out")),
];

const FEE = [
  m("base-free", [["    base === 0;\n", ""]], {
    by: ["refused: fee base 100 at 10 percent", "refused: fee base 100 with the fee off"],
  }),
  m("lane-base-zero", wire("lane.base", "base", "0"), {
    equivalent: true,
    reason: `base === 0 (${CL}:87) stays, so every accepted input already wires 0 into lane.base (${CL}:89)`,
  }),
  m("lane-bps-zero", wire("lane.fee_bps", "fee_bps", "0"), { by: [FEE_ON] }),
  m("lane-min-zero", wire("lane.fee_min", "fee_min", "0"), { by: [FEE_ON] }),
  m("lane-max-zero", wire("lane.fee_max", "fee_max", "0"), { by: [FEE_ON] }),
  m("lane-min-max-swapped", swap("lane.fee_min", "lane.fee_max", "fee_min", "fee_max"), { by: [FEE_ON] }),
  m("lane-pk-zero", wire("lane.fee_pk", "fee_pk", "0")),
  m("lane-treasury-point-swapped", swap("lane.tX", "lane.tY", "tX", "tY")),
  m("lane-salt-zero", wire("lane.fee_salt", "fee_salt", "0")),
  m("lane-version-zero", wire("lane.cfg_version", "cfg_version", "0")),
  m("lane-eph-zero", wire("lane.eph", "eph", "0")),
  m("lane-eph-is-blind", wire("lane.eph", "eph", "b")),
  m("lane-q-zero", wire("lane.q", "q", "0"), { by: ["refused: fee q 1"] }),
  m("lane-r-zero", wire("lane.r", "r", "0"), { by: ["refused: fee r 1"] }),
  m("lane-commit-zero", wire("lane.fee_commit", "fee_commit", "0")),
  m("fee-note-is-change", wire("fee_note", "lane.fee_note", "ch.out")),
];

const CONSERVATION = [
  m("relayer-fee-range-off", [[RELAYER_RANGE, ""]], {
    by: ["refused: relayer_fee R - 1 funds extra change", "refused: relayer_fee 2^64"],
  }),
  m("relayer-fee-range-65", [["    component rf = U64();\n", "    component rf = Range(65);\n"]], {
    by: ["refused: relayer_fee 2^64"],
  }),
  m("conservation-off", [[CONSERVE, ""]], {
    by: ["refused: change raised by 1", "refused: lock raised by 1", "refused: prover keeps the relayer fee"],
  }),
  m("conservation-no-lock", [["js.sumIns === amt + cAmt", "js.sumIns === cAmt"]]),
  m("conservation-no-change", [[" === amt + cAmt + lane.fee", " === amt + lane.fee"]]),
  m("conservation-no-fee", [[" + lane.fee + relayer_fee;\n", " + relayer_fee;\n"]], {
    equivalent: true,
    reason: NO_FEE,
  }),
  m("conservation-no-relayer-fee", [[" + lane.fee + relayer_fee;\n", " + lane.fee;\n"]], {
    by: ["refused: prover keeps the relayer fee", FEE_ON],
  }),
];

const CONTEXT = [
  ...hashTerms("hctx", "hc", CTX),
  m("hctx-domain", wire("hc.inputs[0]", "DOM_CL()", "DOM_JS()")),
  m("hctx-loan-key-is-32", wire("hc.inputs[1]", "loanKey", "32"), { by: [OTHER] }),
  m("hctx-ext-is-35", wire("hc.inputs[6]", "extHash", "35"), { by: [OTHER] }),
  m("hctx-relayer-fee-is-7", wire("hc.inputs[7]", "relayer_fee", "7"), { by: ["fixture: default"] }),
  m("hctx-arity-7", [
    ["    component hc = Poseidon(8);\n", "    component hc = Poseidon(7);\n"],
    ["    hc.inputs[7] <== relayer_fee;\n", ""],
  ]),
  m("hctx-is-lock", wire("hCtx", "hc.out", "lk.out")),
];

const PADS = [
  m("pad0-pk-unbound", wire("pad0.pk", "padPk0", "0")),
  m("pad0-blind-unbound", wire("pad0.blinding", "padBlind0", "0")),
  m("pad1-pk-is-pad0-pk", wire("pad1.pk", "padPk1", "padPk0")),
  m("pad1-blind-is-pad0-blind", wire("pad1.blinding", "padBlind1", "padBlind0")),
  m("pad0-pk-blind-swapped", swap("pad0.pk", "pad0.blinding", "padPk0", "padBlind0")),
  ...hashTerms("hout", "ho", OUT),
  m("hout-arity-4", [
    ["    component ho = Poseidon(5);\n", "    component ho = Poseidon(4);\n"],
    ["    ho.inputs[4] <== pad1.out;\n", ""],
  ]),
  m("hout-is-lock", wire("hOut", "ho.out", "lk.out")),
];

const LIB = JS4_MUTANTS.filter((x) => x.file.startsWith("lib/")).map((x) => ({ ...x, by: LIB_BY[x.id] }));

export const COLL_LOCK_MUTANTS = [
  ...JOIN_SPLIT,
  ...LOCK_AND_CHANGE,
  ...FEE,
  ...CONSERVATION,
  ...CONTEXT,
  ...PADS,
  ...LIB,
];

export const COLL_LOCK = {
  main: CL,
  nPublic: 6,
  mutants: COLL_LOCK_MUTANTS,
  checks: collLockChecks,
  scratch: "/srv/essey/wt/MUTCOLL-mut/coll_lock",
  sources: ["lib", "coll_lock"],
};
