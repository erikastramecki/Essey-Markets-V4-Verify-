// FundsRead mutant list (Z1 lane C4). Each entry is one edit of a scratch copy; nothing here touches the tree.
// `by` names the check in mutants.checks.mjs that must turn red; without it any check may.
// `equivalent: true` marks a mutant no witness can tell apart; `reason` cites the file:line that forces it.

import { JS4_MUTANTS } from "../joinsplit/mutants.mjs";
import { fundsReadChecks } from "./mutants.checks.mjs";

const FR = "funds_read/funds_read.circom";
const PROBE = "probe: 4 public signals, each in a constraint";
const UNDER = "refused: one unit under the floor";
const NON_FLAT = "accepted: a non-flat opening floors at 10 * fee_min";
const ZERO = "refused: zero note under a rate-0 opening";

const m = (id, edits, more = {}) => ({ id, file: FR, edits, ...more });
const wire = (to, from, other) => [[`    ${to} <== ${from};\n`, `    ${to} <== ${other};\n`]];
const drop = (line) => [[line, ""]];
const swap = (a, b, x, y) => [
  [`    ${a} <== ${x};\n    ${b} <== ${y};\n`, `    ${a} <== ${y};\n    ${b} <== ${x};\n`],
];

const COMMIT = [
  "DOM_FEE()",
  "fee_bps",
  "fee_min",
  "fee_max",
  "fee_pk",
  "tX",
  "tY",
  "fee_salt",
  "cfg_version",
];
const commitTerms = [
  ...COMMIT.map((from, k) => m(`commit-${k}-unbound`, wire(`commit.inputs[${k}]`, from, "0"))),
  ...COMMIT.slice(1).map((from, k) =>
    m(
      `commit-${k}-${k + 1}-swapped`,
      swap(`commit.inputs[${k}]`, `commit.inputs[${k + 1}]`, COMMIT[k], from),
      k === 2 ? { by: [NON_FLAT] } : {},
    ),
  ),
];

const NOTE = [
  m("owner-key-unbound", wire("owner.sk", "sk", "0")),
  m("note-amount-unbound", wire("note.amount", "amount", "0")),
  m("note-pk-is-sk", wire("note.pk", "owner.pk", "sk")),
  m("note-blind-unbound", wire("note.blinding", "blinding", "0")),
];

const TREE = [
  m("leaf-is-pk", wire("tree.leaf", "note.out", "owner.pk")),
  m("path-index-zero", wire("tree.pathIndices", "pathIndices", "0")),
  m("path-first-element-everywhere", [
    ["tree.pathElements[i] <== pathElements[i];", "tree.pathElements[i] <== pathElements[0];"],
  ]),
  m("root-unchecked", drop("    tree.root === root;\n"), {
    by: ["refused: note not under the root", "refused: root + 1"],
  }),
  m(
    "zero-skip-restored",
    [
      [
        "    tree.root === root;\n",
        "    signal skip <== IsZero()(amount);\n    (1 - skip) * (tree.root - root) === 0;\n",
      ],
    ],
    {
      equivalent: true,
      reason: `zero.out === 0 (${FR}:51) refuses every zero amount, the only one the skip frees`,
    },
  ),
];

const FLOOR = [
  m("zero-check-off", drop("    zero.out === 0;\n"), { by: [ZERO] }),
  m("zero-reads-fee-min", wire("zero.in", "amount", "fee_min"), { by: ["fixture: funds_rate0_one"] }),
  m("fee-min-range-off", wire("minR.in", "fee_min", "0"), {
    by: ["refused: fee_min 10^-1 mod r (the floor wraps to 1)"],
  }),
  m("floor-off", drop("    atFloor.out === 1;\n"), { by: [UNDER] }),
  m("floor-strict", [["component atFloor = LessEqThan(68);", "component atFloor = LessThan(68);"]], {
    by: ["fixture: funds_exact_floor", NON_FLAT],
  }),
  m("floor-factor-1", wire("atFloor.in[0]", "10 * fee_min", "fee_min"), { by: [UNDER] }),
  m("floor-factor-9", wire("atFloor.in[0]", "10 * fee_min", "9 * fee_min"), { by: [UNDER] }),
  m("floor-reads-max", wire("atFloor.in[0]", "10 * fee_min", "10 * fee_max"), { by: [NON_FLAT] }),
  m("floor-sides-swapped", swap("atFloor.in[0]", "atFloor.in[1]", "10 * fee_min", "amount"), {
    by: ["fixture: funds_u64_max"],
  }),
];

const BIND = [
  m("commit-unchecked", drop("    commit.out === fee_commit;\n"), {
    by: ["refused: fee_min lowered under the same commit"],
  }),
  ...commitTerms,
  m("bind-lo-unconstrained", drop("    signal bindLoSq <== bindLo * bindLo;\n"), { by: [PROBE] }),
  m("bind-hi-unconstrained", drop("    signal bindHiSq <== bindHi * bindHi;\n"), { by: [PROBE] }),
  m(
    "bind-halves-declared-swapped",
    [
      [
        "    signal input bindLo;\n    signal input bindHi;\n",
        "    signal input bindHi;\n    signal input bindLo;\n",
      ],
    ],
    { by: ["accepted: other note, index, bind and config"] },
  ),
  m(
    "fee-commit-not-public",
    [["{public [root, fee_commit, bindLo, bindHi]}", "{public [root, bindLo, bindHi]}"]],
    {
      by: [PROBE],
    },
  ),
];

const LIB_BY = {
  "note-range-off": ["refused: amount 2^64 in the tree"],
  "u64-is-65-bits": ["refused: amount 2^64 in the tree"],
  "path-index-21-bits": ["refused: path index 2^20"],
};
const LIB_IDS = [
  ...Object.keys(LIB_BY),
  "note-pk-blind-swapped",
  "switch-ignores-index",
  "merkle-hash-order",
];
const LIB = JS4_MUTANTS.filter((x) => LIB_IDS.includes(x.id)).map(({ id, file, edits }) => ({
  id,
  file,
  edits,
  ...(LIB_BY[id] ? { by: LIB_BY[id] } : {}),
}));

export const FUNDS_READ_MUTANTS = [...NOTE, ...TREE, ...FLOOR, ...BIND, ...LIB];

export const FUNDS_READ = {
  main: FR,
  nPublic: 4,
  mutants: FUNDS_READ_MUTANTS,
  checks: fundsReadChecks,
  scratch: "/srv/essey/wt/MUTZ1-mut/funds_read",
  sources: ["lib", "funds_read"],
};
