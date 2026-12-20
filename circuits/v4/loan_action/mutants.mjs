// loan_action mutant list (WAVE-P2 §P2.1 E, §P2.2 D). Each entry is one edit of a scratch copy; nothing here touches
// the tree. `by` names the checks in checks.mjs that must turn red.

const L = "v4/loan_action/loan_action.circom";
const one = (id, find, replace, by) => ({ id, file: L, edits: [[find, replace]], by });
const FAULT_ON = "    faultRootOk.enabled <== sFAULT;\n";
const ROWS_A = "        rowsA[i] <== rowsC[i] + dir * (rowsL[i] - rowsC[i]);\n";

export const LOAN_ACTION_MUTANTS = [
  one("fault-root-off", FAULT_ON, "    faultRootOk.enabled <== 0;\n", ["F1", "F2"]),
  one("fault-root-always", FAULT_ON, "    faultRootOk.enabled <== 1;\n", ["F3", "F4"]),
  one("fault-shows-old", "    var showOld = sKREAD;\n", "    var showOld = sKREAD + sFAULT;\n", [
    "fault",
    "pair/fault",
  ]),
  one(
    "fault-leaf-not-pad",
    "    newLeaf.tag <== (noLoan + sFAULT) * (DOM_STPAD() - DOM_ST()) + DOM_ST();\n",
    "    newLeaf.tag <== noLoan * (DOM_STPAD() - DOM_ST()) + DOM_ST();\n",
    ["fault", "pair/fault"],
  ),
  one("hctx-no-fault-root", "    hc2.inputs[10] <== faultRoot;\n", "    hc2.inputs[10] <== 0;\n", [
    "fault",
    "settle",
  ]),
  one("rows-no-swap", ROWS_A, "        rowsA[i] <== rowsL[i];\n", [
    "pair/open",
    "pair/settle",
    "pair/repay",
    "pair/fault",
  ]),
  one("rows-swap-inverted", ROWS_A, "        rowsA[i] <== rowsL[i] + dir * (rowsC[i] - rowsL[i]);\n", [
    "settle",
    "pair/settle",
  ]),
  one(
    "dir-no-select",
    "    signal hDirAB <== hDir.out + dir * (hDirOther - hDir.out);\n",
    "    signal hDirAB <== hDir.out;\n",
    ["settle"],
  ),
  one("dir-not-bit", "    dir * (1 - dir) === 0;\n", "", ["D5"]),
  one("hdir-no-venue", "    hDir.inputs[1] <== venue;\n", "    hDir.inputs[1] <== 0;\n", [
    "settle",
    "pair/settle",
  ]),
];
