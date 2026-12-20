// JS4 mutant list (A08). Each entry is one edit of a scratch copy; nothing here touches the tree.
// `by` names the check in mutants.checks.mjs that must turn red. Without `by` any fixture may.

const JS4 = "joinsplit/js4.circom";
const LIB = "lib/joinsplit.circom";
const NOTE = "lib/note.circom";
const MERKLE = "lib/merkle.circom";

const CONSERVE = "    js.sumIns + publicAmount === outAmount0 + outAmount1 + lane.fee + relayer_fee;\n";
const drop = (line) => [[line, ""]];
const swap = (a, b, x, y) => [[`${a}${x};\n${b}${y};\n`, `${a}${y};\n${b}${x};\n`]];
const hctx = (k, from) => [[`    hc.inputs[${k}] <== ${from};\n`, `    hc.inputs[${k}] <== 0;\n`]];

export const JS4_MUTANTS = [
  { id: "root-echo", file: JS4, edits: [["    rootOut <== root;\n", "    rootOut <== n0;\n"]] },
  { id: "n0-echo", file: JS4, edits: [["    n0Out <== n0;\n", "    n0Out <== n1;\n"]] },
  { id: "n1-echo", file: JS4, edits: [["    n1Out <== n1;\n", "    n1Out <== n0;\n"]] },
  {
    id: "nullifier-wires-swapped",
    file: JS4,
    edits: swap("    js.nullifier[0] <== ", "    js.nullifier[1] <== ", "n0", "n1"),
  },
  {
    id: "withdraw-bool-off",
    file: JS4,
    edits: [["    wB.in <== withdraw;\n", "    wB.in <== 0;\n"]],
    by: ["refused: withdraw flag 2"],
  },
  {
    id: "transfer-public-amount-free",
    file: JS4,
    edits: drop("    (1 - withdraw) * publicAmount === 0;\n"),
    by: ["refused: transfer with publicAmount 5"],
  },
  {
    id: "transfer-wd-free",
    file: JS4,
    edits: drop("    (1 - withdraw) * wd === 0;\n"),
    by: ["refused: transfer with wd 100"],
  },
  {
    id: "withdraw-public-amount-free",
    file: JS4,
    edits: drop("    withdraw * (publicAmount + wd) === 0;\n"),
    by: ["refused: withdraw fee base under the amount paid out"],
  },
  {
    id: "withdraw-public-amount-sign",
    file: JS4,
    edits: [["withdraw * (publicAmount + wd)", "withdraw * (publicAmount - wd)"]],
  },
  {
    id: "base-free",
    file: JS4,
    edits: drop("    base === wd;\n"),
    by: ["refused: withdraw with fee base 0"],
  },
  { id: "lane-base-zero", file: JS4, edits: [["    lane.base <== base;\n", "    lane.base <== 0;\n"]] },
  { id: "pad-amount-one", file: JS4, edits: [["    pad.amount <== 0;\n", "    pad.amount <== 1;\n"]] },
  {
    id: "relayer-fee-range-off",
    file: JS4,
    edits: drop("    component rf = Range(64);\n    rf.in <== relayer_fee;\n"),
    by: ["refused: relayer_fee R - 10", "refused: relayer_fee 2^64"],
  },
  {
    id: "relayer-fee-range-65",
    file: JS4,
    edits: [["    component rf = Range(64);\n", "    component rf = Range(65);\n"]],
    by: ["refused: relayer_fee 2^64"],
  },
  {
    id: "conservation-off",
    file: JS4,
    edits: drop(CONSERVE),
    by: ["refused: out0 raised by 1000", "refused: prover keeps the protocol fee"],
  },
  {
    id: "conservation-no-fee",
    file: JS4,
    edits: [[" + outAmount1 + lane.fee + relayer_fee;\n", " + outAmount1 + relayer_fee;\n"]],
    by: ["refused: prover keeps the protocol fee"],
  },
  {
    id: "conservation-no-relayer-fee",
    file: JS4,
    edits: [[" + lane.fee + relayer_fee;\n", " + lane.fee;\n"]],
    by: ["refused: prover keeps the relayer fee"],
  },
  {
    id: "conservation-no-public-amount",
    file: JS4,
    edits: [["    js.sumIns + publicAmount === ", "    js.sumIns === "]],
  },
  { id: "hout-domain", file: JS4, edits: [["ho.inputs[0] <== DOM_JSO();", "ho.inputs[0] <== DOM_JS();"]] },
  {
    id: "hout-o0-o1-swapped",
    file: JS4,
    edits: swap("    ho.inputs[1] <== ", "    ho.inputs[2] <== ", "o0.out", "o1.out"),
  },
  {
    id: "hout-fee-pad-swapped",
    file: JS4,
    edits: swap("    ho.inputs[3] <== ", "    ho.inputs[4] <== ", "lane.fee_note", "pad.out"),
  },
  { id: "hctx-domain", file: JS4, edits: [["hc.inputs[0] <== DOM_JS();", "hc.inputs[0] <== DOM_JSO();"]] },
  { id: "hctx-public-amount-unbound", file: JS4, edits: hctx(1, "publicAmount") },
  { id: "hctx-ext-unbound", file: JS4, edits: hctx(2, "extHash") },
  { id: "hctx-fee-commit-unbound", file: JS4, edits: hctx(3, "fee_commit") },
  {
    id: "hctx-eph-swapped",
    file: JS4,
    edits: swap("    hc.inputs[4] <== ", "    hc.inputs[5] <== ", "lane.ephX", "lane.ephY"),
  },
  { id: "hctx-fee-ct-unbound", file: JS4, edits: hctx(6, "lane.fee_ct") },
  { id: "hctx-cfg-version-unbound", file: JS4, edits: hctx(7, "cfg_version") },
  { id: "hctx-relayer-fee-unbound", file: JS4, edits: hctx(8, "relayer_fee") },
  {
    id: "out0-amount-miswired",
    file: JS4,
    edits: [["    o0.amount <== outAmount0;\n", "    o0.amount <== outAmount1;\n"]],
  },
  {
    id: "out1-pk-blind-swapped",
    file: JS4,
    edits: swap("    o1.pk <== ", "    o1.blinding <== ", "outPk1", "outBlind1"),
  },
  {
    id: "fee-min-max-swapped",
    file: JS4,
    edits: swap("    lane.fee_min <== ", "    lane.fee_max <== ", "fee_min", "fee_max"),
  },
  {
    id: "nullifier-unchecked",
    file: LIB,
    edits: drop("        nul[i].out === nullifier[i];\n"),
    by: ["refused: n0 + 1"],
  },
  {
    id: "dup-nullifier-allowed",
    file: LIB,
    edits: drop("    ne.out === 0;\n"),
    by: ["refused: one note spent in both inputs"],
  },
  {
    id: "root-check-off",
    file: LIB,
    edits: [["rootOk[i].enabled <== inAmount[i];", "rootOk[i].enabled <== 0;"]],
    by: ["refused: path element changed", "refused: root + 1"],
  },
  {
    id: "root-check-against-itself",
    file: LIB,
    edits: [["rootOk[i].in[1] <== tree[i].root;", "rootOk[i].in[1] <== root;"]],
    by: ["refused: path element changed"],
  },
  {
    id: "root-check-on-zero-notes",
    file: LIB,
    edits: [["rootOk[i].enabled <== inAmount[i];", "rootOk[i].enabled <== 1;"]],
    by: ["accepted: zero-amount input with a junk path"],
  },
  {
    id: "sum-ins-first-twice",
    file: LIB,
    edits: [["sumIns <== inAmount[0] + inAmount[1];", "sumIns <== inAmount[0] + inAmount[0];"]],
  },
  {
    id: "nullifier-ignores-index",
    file: LIB,
    edits: [["nul[i].inputs[1] <== inPathIndices[i];", "nul[i].inputs[1] <== 0;"]],
  },
  {
    id: "sig-ignores-index",
    file: LIB,
    edits: [["sig[i].inputs[2] <== inPathIndices[i];", "sig[i].inputs[2] <== 0;"]],
  },
  {
    id: "commit-pk-is-sk",
    file: LIB,
    edits: [["commit[i].pk <== pk[i].pk;", "commit[i].pk <== inPrivateKey[i];"]],
  },
  {
    id: "tree-index-zero",
    file: LIB,
    edits: [["tree[i].pathIndices <== inPathIndices[i];", "tree[i].pathIndices <== 0;"]],
  },
  {
    id: "note-range-off",
    file: NOTE,
    edits: [["    amt.in <== amount;\n", "    amt.in <== 0;\n"]],
    by: ["refused: out0 2^64", "refused: out amounts wrap the field"],
  },
  {
    id: "note-pk-blind-swapped",
    file: NOTE,
    edits: swap("    h.inputs[1] <== ", "    h.inputs[2] <== ", "pk", "blinding"),
  },
  {
    id: "u64-is-65-bits",
    file: "lib/range.circom",
    edits: [["    component r = Range(64);\n", "    component r = Range(65);\n"]],
    by: ["refused: out0 2^64"],
  },
  {
    id: "path-index-21-bits",
    file: MERKLE,
    edits: [["indexBits = Num2Bits(levels);", "indexBits = Num2Bits(levels + 1);"]],
    by: ["refused: path index 2^20 (second nullifier for one note)"],
  },
  {
    id: "switch-ignores-index",
    file: MERKLE,
    edits: [["switcher[i].sel <== indexBits.out[i];", "switcher[i].sel <== 0;"]],
  },
  {
    id: "merkle-hash-order",
    file: MERKLE,
    edits: swap(
      "        hasher[i].inputs[0] <== ",
      "        hasher[i].inputs[1] <== ",
      "switcher[i].outL",
      "switcher[i].outR",
    ),
  },
];
