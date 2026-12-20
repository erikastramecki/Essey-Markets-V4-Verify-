// DEP mutant list (A08). Same shape as joinsplit/mutants.mjs.

const DEP = "deposit/deposit.circom";

const swap = (a, b, x, y) => [[`${a}${x};\n${b}${y};\n`, `${a}${y};\n${b}${x};\n`]];
const hctx = (k, from, to = "0") => [
  [`    hc.inputs[${k}] <== ${from};\n`, `    hc.inputs[${k}] <== ${to};\n`],
];

export const DEP_MUTANTS = [
  {
    id: "value-range-off",
    file: DEP,
    edits: [["    component vR = Range(64);\n    vR.in <== value;\n", ""]],
    by: ["refused: value 2^64"],
  },
  {
    id: "value-range-65",
    file: DEP,
    edits: [["    component vR = Range(64);\n", "    component vR = Range(65);\n"]],
    by: ["refused: value 2^64"],
  },
  {
    id: "lane-base-is-value",
    file: DEP,
    edits: [["    lane.base <== base;\n", "    lane.base <== value;\n"]],
  },
  {
    id: "lane-bps-zero",
    file: DEP,
    edits: [["    lane.fee_bps <== fee_bps;\n", "    lane.fee_bps <== 0;\n"]],
  },
  {
    id: "net-adds-fee",
    file: DEP,
    edits: [["signal net <== value - lane.fee;", "signal net <== value + lane.fee;"]],
  },
  {
    id: "net-ignores-fee",
    file: DEP,
    edits: [["signal net <== value - lane.fee;", "signal net <== value;"]],
  },
  {
    id: "note-pk-blind-swapped",
    file: DEP,
    edits: swap("    n.pk <== ", "    n.blinding <== ", "pk", "blind"),
  },
  {
    id: "fee-note-is-note",
    file: DEP,
    edits: [["    fee_note <== lane.fee_note;\n", "    fee_note <== n.out;\n"]],
  },
  { id: "hctx-domain", file: DEP, edits: [["hc.inputs[0] <== DOM_DEP();", "hc.inputs[0] <== DOM_JS();"]] },
  { id: "hctx-value-is-net", file: DEP, edits: hctx(1, "value", "net") },
  { id: "hctx-value-unbound", file: DEP, edits: hctx(1, "value") },
  { id: "hctx-base-unbound", file: DEP, edits: hctx(2, "base") },
  { id: "hctx-base-is-value", file: DEP, edits: hctx(2, "base", "value") },
  { id: "hctx-fee-commit-unbound", file: DEP, edits: hctx(3, "fee_commit") },
  {
    id: "hctx-eph-swapped",
    file: DEP,
    edits: swap("    hc.inputs[4] <== ", "    hc.inputs[5] <== ", "lane.ephX", "lane.ephY"),
  },
  { id: "hctx-fee-ct-unbound", file: DEP, edits: hctx(6, "lane.fee_ct") },
  { id: "hctx-cfg-version-unbound", file: DEP, edits: hctx(7, "cfg_version") },
  {
    id: "note-range-off",
    file: "lib/note.circom",
    edits: [["    amt.in <== amount;\n", "    amt.in <== 0;\n"]],
    by: ["refused: fee above the value"],
  },
];
