// JS4C mutant list. Each entry is one edit of a scratch copy; nothing here touches the tree. `by` names the checks
// in checks.mjs that must turn red; without `by` any check may. M- ids are the review's (internal caps review notes
// §5). The JS4 list is re-aimed at JS4C's plain mode: same edit unless REAIMED names another.

import { JS4_MUTANTS } from "../../v3/joinsplit/mutants.mjs";

const J = "v4/joinsplit/js4c.circom";
const JC = "v4/lib/joinsplit_c.circom";
const CAP = "v4/lib/cap.circom";
const V3_FILES = { "joinsplit/js4.circom": J, "lib/joinsplit.circom": JC };

const drop = (line) => [[line, ""]];
const to = (line, from, into) => [[line.replace("$", from), line.replace("$", into)]];
const ROOT_ON = "rootOk[i].enabled <== i == 0 ? inAmount[0] : inAmount[1] + stOn;";

const REAIMED = {
  "hctx-domain": [["hc.inputs[0] <== DOM_JS2();", "hc.inputs[0] <== DOM_JS();"]],
  "hout-fee-pad-swapped": [
    [
      "    ho.inputs[3] <== lane.fee_note;\n    ho.inputs[4] <== padLeaf;\n",
      "    ho.inputs[3] <== padLeaf;\n    ho.inputs[4] <== lane.fee_note;\n",
    ],
  ],
  "nullifier-unchecked": drop("    nul[0].out === nullifier[0];\n"),
  "root-check-off": [[ROOT_ON, "rootOk[i].enabled <== 0;"]],
  "root-check-on-zero-notes": [[ROOT_ON, "rootOk[i].enabled <== 1;"]],
  "commit-pk-is-sk": [["commit[i].pk <== key[i];", "commit[i].pk <== inPrivateKey[i];"]],
};

const PLAIN = JS4_MUTANTS.map((m) => ({
  id: `js4-${m.id}`,
  file: V3_FILES[m.file] ?? `v3/${m.file}`,
  edits: REAIMED[m.id] ?? m.edits,
  ...(m.by ? { by: m.by.map((name) => `plain ${name}`) } : {}),
}));

const SPEND = "    signal spend <== isAgent * ($);\n";
const NOT_IN_TREE = [
  "T-ROOT refused: owner state not in the tree, zero-amount notes",
  "T-ROOT refused: agent state not in the tree, a real capped note",
];
const B3_ZERO = [
  "B3 refused: agent zero spend",
  "B3 refused: agent zero spend on a zero capped note",
  "B3 refused: paused agent (capWin 0) zero spend",
  "B3 refused: zero-cap agent (capAct 0) zero spend",
];
const OTHER_OWNER = [
  "refused: owner sweep with another key",
  "refused: owner sweep with the agent's key",
  "refused: owner set with another key",
];
const CT0_OFF = ["refused: agent cap_ct0 off by one", "refused: owner cap_ct0 off by one"];
const CT1_OFF = ["refused: agent cap_ct1 off by one", "refused: owner cap_ct1 off by one"];
const RETRY_A = "R2 agent: a spend proved on eph 1234567";
const RETRY_B = "R2 agent: the same spend on the same state proved again on eph 7654321";
const SAME_SEQ = [
  "R2 agent: consumes the seq-0 state written on eph 4",
  "R2 agent: consumes the seq-0 state written on eph 9",
];
const hctx = (k, from) => [[`    hc.inputs[${k}] <== ${from};\n`, `    hc.inputs[${k}] <== 0;\n`]];

const CAPS = [
  {
    id: "M-ROOT",
    file: JC,
    edits: [[ROOT_ON, "rootOk[i].enabled <== i == 0 ? inAmount[0] : inAmount[1];"]],
    by: NOT_IN_TREE,
  },
  {
    id: "M-NOWGE",
    file: CAP,
    edits: to("    signal timeOk <== $;\n", "started.out * live.out", "live.out"),
    by: ["T-ROLL refused: now_s before winStart"],
  },
  {
    id: "M-FEE",
    file: J,
    edits: to(SPEND, "inAmount[0] - outAmount1", "outAmount0 + wd"),
    by: ["T-FEE refused: over capAct with the fees left out of the count"],
  },
  {
    id: "M-FEE-lane",
    file: J,
    edits: to(SPEND, "inAmount[0] - outAmount1", "outAmount0 + wd + relayer_fee"),
  },
  {
    id: "M-FEE-relayer",
    file: J,
    edits: to(SPEND, "inAmount[0] - outAmount1", "outAmount0 + wd + lane.fee"),
    by: ["B3 agent: spend 1 made only of the relayer fee"],
  },
  {
    id: "M-FEE-all",
    file: J,
    edits: to(SPEND, "inAmount[0] - outAmount1", "outAmount0"),
    by: ["T-FEE refused: out0 under capAct, the amount paid out and the fees over it, a total of out0 alone"],
  },
  {
    id: "M-FEE-wd",
    file: J,
    edits: to(SPEND, "inAmount[0] - outAmount1", "outAmount0 + lane.fee + relayer_fee"),
    by: ["T-FEE refused: the amount paid out puts the spend over capAct, a total without it"],
  },
  {
    id: "M-ACT",
    file: CAP,
    edits: [
      ["    actOk.in[1] <== capAct;\n", "    actOk.in[1] <== capWin;\n"],
      ["    winOk.in[1] <== capWin;\n", "    winOk.in[1] <== capAct;\n"],
    ],
    by: ["T-EQ agent: spend exactly capAct, total exactly capWin"],
  },
  { id: "M-OWN", file: J, edits: drop("    isOwner * (holder.pk - ownerPk) === 0;\n"), by: OTHER_OWNER },
  {
    id: "M-CHG",
    file: J,
    edits: to("    chg.inputs[2] <== $;\n", "newSeq", "stSeq"),
    by: ["refused: agent change blinding from seq, not seq + 1"],
  },

  {
    id: "agent-key-off",
    file: J,
    edits: drop("    isAgent * (holder.pk - agentPk) === 0;\n"),
    by: ["refused: agent with another key", "refused: agent mode holding the owner's key"],
  },
  {
    id: "plain-opens-capped-0",
    file: J,
    edits: drop("    plain * inCapped[0] === 0;\n"),
    by: ["refused: plain mode opens a capped note"],
  },
  {
    id: "plain-opens-capped-1",
    file: J,
    edits: drop("    plain * inCapped[1] === 0;\n"),
    by: ["refused: plain mode opens a capped note in slot 1"],
  },
  {
    id: "plain-consumes-state",
    file: J,
    edits: drop("    plain * stIn === 0;\n"),
    by: ["refused: plain mode consumes a state"],
  },
  {
    id: "plain-writes-state",
    file: J,
    edits: drop("    plain * stOut === 0;\n"),
    by: ["refused: plain mode writes a state"],
  },
  {
    id: "agent-plain-input",
    file: J,
    edits: drop("    isAgent * (1 - inCapped[0]) === 0;\n"),
    by: ["refused: agent input 0 is a plain note"],
  },
  {
    id: "agent-no-state-in",
    file: J,
    edits: drop("    isAgent * (1 - stIn) === 0;\n"),
    by: ["refused: agent names a state without consuming one"],
  },
  {
    id: "agent-no-state-out",
    file: J,
    edits: drop("    isAgent * (1 - stOut) === 0;\n"),
    by: ["refused: agent writes a plain pad"],
  },
  {
    id: "st-out-bool-off",
    file: J,
    edits: to("    stOutB.in <== $;\n", "stOut", "0"),
    by: ["refused: stOut flag 2"],
  },
  {
    id: "spend-ungated",
    file: J,
    edits: [
      [SPEND.replace("$", "inAmount[0] - outAmount1"), "    signal spend <== inAmount[0] - outAmount1;\n"],
    ],
  },
  {
    id: "step-ok-off",
    file: J,
    edits: drop("    isAgent * (1 - step.ok) === 0;\n"),
    by: [
      "T-WIN refused: total one over capWin",
      "T-ACT refused: spend one over capAct",
      "T-EXPIRY refused: now_s + 120 one past expiry",
      "T-ROLL refused: now_s before winStart",
      "T-ROLL refused: one second before the roll a full window",
      "T-FEE refused: the fees put the spend one over capAct",
      "T-FEE refused: the fees put the total one over capWin",
      ...B3_ZERO,
    ],
  },
  {
    id: "B3-idle-off",
    file: CAP,
    edits: to("    signal moved <== $;\n", "(1 - idle.out) * actOk.out", "actOk.out"),
    by: B3_ZERO,
  },
  {
    id: "B3-idle-on-total",
    file: CAP,
    edits: to("    idle.in <== $;\n", "spend", "totalNext"),
    by: ["B3 refused: agent zero spend", "B3 refused: agent zero spend on a zero capped note"],
  },
  {
    id: "B3-idle-zero",
    file: CAP,
    edits: to("    idle.in <== $;\n", "spend", "0"),
    by: ["B3 agent: spend 1"],
  },
  {
    id: "B3-idle-inverted",
    file: CAP,
    edits: to("    signal moved <== $;\n", "(1 - idle.out) * actOk.out", "idle.out * actOk.out"),
    by: ["B3 agent: spend 1"],
  },
  {
    id: "B3-capsok-drops-moved",
    file: CAP,
    edits: to("    signal capsOk <== $;\n", "moved * winOk.out", "actOk.out * winOk.out"),
    by: B3_ZERO,
  },
  {
    id: "params-free",
    file: J,
    edits: drop("    isAgent * (lim.params - stParams) === 0;\n"),
    by: ["refused: agent raises capWin"],
  },
  {
    id: "new-winstart-free",
    file: J,
    edits: drop("    isAgent * (newWinStart_s - step.winStartNext) === 0;\n"),
    by: ["refused: agent restarts the window early", "refused: agent keeps a rolled window's start"],
  },
  {
    id: "new-total-free",
    file: J,
    edits: drop("    isAgent * (newTotal - step.totalNext) === 0;\n"),
    by: ["refused: agent drops the carried total", "refused: agent keeps a rolled window's total"],
  },
  {
    id: "chg-key-free",
    file: J,
    edits: drop("    isAgent * (outPk1 - cap.cpk) === 0;\n"),
    by: ["refused: agent change to its own plain key"],
  },
  {
    id: "chg-blind-free",
    file: J,
    edits: drop("    isAgent * (outBlind1 - chg.out) === 0;\n"),
    by: ["refused: agent change blinding free", "refused: agent change blinding from seq, not seq + 1"],
  },
  {
    id: "seq-not-bumped",
    file: J,
    edits: to("    signal newSeq <== $;\n", "stIn * (stSeq + 1)", "stIn * stSeq"),
  },
  {
    id: "seq-bumped-without-state",
    file: J,
    edits: to("    signal newSeq <== $;\n", "stIn * (stSeq + 1)", "stSeq + 1"),
  },
  {
    id: "new-winstart-range-off",
    file: J,
    edits: to("    newStartR.in <== $;\n", "newWinStart_s", "0"),
    by: ["refused: owner sets winStart 2^64"],
  },
  {
    id: "new-total-range-off",
    file: J,
    edits: to("    newTotalR.in <== $;\n", "newTotal", "0"),
    by: ["refused: owner sets total 2^64"],
  },
  { id: "next-params-old", file: J, edits: to("    next.params <== $;\n", "lim.params", "stParams") },
  {
    id: "next-winstart-old",
    file: J,
    edits: to("    next.winStart_s <== $;\n", "newWinStart_s", "stWinStart_s"),
  },
  { id: "next-total-old", file: J, edits: to("    next.total <== $;\n", "newTotal", "stTotal") },
  { id: "next-seq-old", file: J, edits: to("    next.seq <== $;\n", "newSeq", "stSeq") },
  {
    id: "pad-ignores-state",
    file: J,
    edits: to("    signal padLeaf <== $;\n", "stOut * (next.leaf - pad.out) + pad.out", "pad.out"),
  },
  { id: "ct0-free", file: J, edits: drop("    stOut * (cap_ct0 - ct.ct0) === 0;\n"), by: CT0_OFF },
  { id: "ct1-free", file: J, edits: drop("    stOut * (cap_ct1 - ct.ct1) === 0;\n"), by: CT1_OFF },
  { id: "ct-seq-old", file: J, edits: to("    ct.seq <== $;\n", "newSeq", "stSeq") },
  { id: "ct-total-old", file: J, edits: to("    ct.total <== $;\n", "newTotal", "stTotal") },
  { id: "ct-change-is-out0", file: J, edits: to("    ct.change <== $;\n", "outAmount1", "outAmount0") },
  {
    id: "ct-winstart-old",
    file: J,
    edits: to("    ct.winStart_s <== $;\n", "newWinStart_s", "stWinStart_s"),
  },
  { id: "ct-params-old", file: J, edits: to("    ct.params <== $;\n", "lim.params", "stParams") },
  { id: "hctx-now-unbound", file: J, edits: hctx(9, "now_s") },
  { id: "hctx-ct0-unbound", file: J, edits: hctx(10, "cap_ct0") },
  { id: "hctx-ct1-unbound", file: J, edits: hctx(11, "cap_ct1") },
  { id: "step-on-new-total", file: J, edits: to("    step.total <== $;\n", "stTotal", "0") },
  { id: "step-on-new-winstart", file: J, edits: to("    step.winStart_s <== $;\n", "stWinStart_s", "now_s") },
  { id: "old-state-any-cap", file: J, edits: to("    old.capId <== $;\n", "cap.capId", "0") },

  {
    id: "nullifier1-unchecked",
    file: JC,
    edits: drop("    nul1 === nullifier[1];\n"),
    by: ["T-REPLAY refused: n1 is not the state's nullifier"],
  },
  {
    id: "state-nullifier-is-note-style",
    file: JC,
    edits: to("    signal nul1 <== $;\n", "stOn * (stNul - nul[1].out) + nul[1].out", "nul[1].out"),
    by: ["T-REPLAY refused: n1 is the slot's note nullifier, not the state's"],
  },
  {
    id: "state-amount-free",
    file: JC,
    edits: drop("    stOn * inAmount[1] === 0;\n"),
    by: ["refused: state input with an amount"],
  },
  {
    id: "capped-bool-off",
    file: JC,
    edits: to("        cappedB[i].in <== $;\n", "capped[i]", "0"),
    by: ["refused: capped flag 2 on input 0", "refused: capped flag 2 on input 1"],
  },
  {
    id: "st-in-bool-off",
    file: JC,
    edits: to("    stB.in <== $;\n", "stOn", "0"),
    by: ["refused: stIn flag 2"],
  },
  {
    id: "capped-nullifier-key-is-sk",
    file: JC,
    edits: to(
      "        nkey[i] <== $;\n",
      "capped[i] * (nk - inPrivateKey[i]) + inPrivateKey[i]",
      "inPrivateKey[i]",
    ),
    by: ["agent: a capped note's nullifier ignores the sk input"],
  },
  {
    id: "capped-key-is-plain",
    file: JC,
    edits: to("        key[i] <== $;\n", "capped[i] * (cpk - pk[i].pk) + pk[i].pk", "pk[i].pk"),
  },
  {
    id: "state-leaf-ignored",
    file: JC,
    edits: to(
      "        tree[i].leaf <== i == 0 ? commit[0].out : $;\n",
      "stOn * (stLeaf - commit[1].out) + commit[1].out",
      "commit[1].out",
    ),
  },

  { id: "cap-id-ignores-owner", file: CAP, edits: to("    id.inputs[1] <== $;\n", "ownerPk", "0") },
  { id: "cap-id-ignores-agent", file: CAP, edits: to("    id.inputs[2] <== $;\n", "agentPk", "0") },
  { id: "cap-id-ignores-cap-key", file: CAP, edits: to("    id.inputs[3] <== $;\n", "capKey", "0") },
  { id: "cpk-ignores-cap-id", file: CAP, edits: to("    pk.inputs[1] <== $;\n", "id.out", "0") },
  { id: "state-leaf-ignores-params", file: CAP, edits: to("    st.inputs[2] <== $;\n", "params", "0") },
  { id: "state-leaf-ignores-winstart", file: CAP, edits: to("    st.inputs[3] <== $;\n", "winStart_s", "0") },
  { id: "state-leaf-ignores-total", file: CAP, edits: to("    st.inputs[4] <== $;\n", "total", "0") },
  { id: "state-leaf-ignores-seq", file: CAP, edits: to("    st.inputs[5] <== $;\n", "seq", "0") },
  { id: "state-leaf-unblinded", file: CAP, edits: to("    st.inputs[6] <== $;\n", "blind.out", "0") },
  { id: "state-leaf-ignores-cap-id", file: CAP, edits: to("    st.inputs[1] <== $;\n", "capId", "0") },
  { id: "state-nullifier-ignores-seq", file: CAP, edits: to("    h.inputs[3] <== $;\n", "seq", "0") },
  { id: "state-nullifier-ignores-cap-key", file: CAP, edits: to("    h.inputs[2] <== $;\n", "capKey", "0") },
  {
    id: "R1-state-nullifier-ignores-cap-id",
    file: CAP,
    edits: to("    h.inputs[1] <== $;\n", "capId", "0"),
    by: ["LOW-1 owner: a second cap on the same capKey revokes its own seq-0 state"],
  },
  {
    id: "state-nullifier-of-another-cap-id",
    file: J,
    edits: to("    oldNul.capId <== $;\n", "cap.capId", "cap.cpk"),
  },
  { id: "nk-ignores-cap-id", file: CAP, edits: to("    n.inputs[1] <== $;\n", "id.out", "0") },
  { id: "nk-ignores-cap-key", file: CAP, edits: to("    n.inputs[2] <== $;\n", "capKey", "0") },
  { id: "state-blind-ignores-cap-id", file: CAP, edits: to("    blind.inputs[1] <== $;\n", "capId", "0") },
  { id: "state-blind-ignores-cap-key", file: CAP, edits: to("    blind.inputs[2] <== $;\n", "capKey", "0") },
  { id: "state-blind-ignores-seq", file: CAP, edits: to("    blind.inputs[3] <== $;\n", "seq", "0") },
  {
    id: "R2-state-blind-ignores-eph",
    file: CAP,
    edits: to("    blind.inputs[4] <== $;\n", "ephX", "0"),
    by: [RETRY_A, RETRY_B, "R2 owner: the cap set again on eph 9, a second seq-0 state"],
  },
  {
    id: "R2-state-blind-is-round-1",
    file: CAP,
    edits: [
      ["    component blind = Poseidon(5);\n", "    component blind = Poseidon(4);\n"],
      ...drop("    blind.inputs[4] <== ephX;\n"),
    ],
    by: [RETRY_A, RETRY_B],
  },
  {
    id: "R2-next-state-eph-is-the-writer",
    file: J,
    edits: to("    next.ephX <== $;\n", "lane.ephX", "stInEphX"),
    by: [RETRY_A, RETRY_B],
  },
  { id: "R2-next-state-eph-is-y", file: J, edits: to("    next.ephX <== $;\n", "lane.ephX", "lane.ephY") },
  {
    id: "R2-old-state-eph-is-own",
    file: J,
    edits: [
      ...drop("    old.ephX <== stInEphX;\n"),
      ...drop("    js.stLeaf <== old.leaf;\n"),
      [
        "    lane.fee_commit <== fee_commit;\n",
        "    lane.fee_commit <== fee_commit;\n    old.ephX <== lane.ephX;\n    js.stLeaf <== old.leaf;\n",
      ],
    ],
    by: ["refused: R2 agent names another writer for a state written on the ephX it proves on"],
  },
  { id: "R2-old-state-eph-is-0", file: J, edits: to("    old.ephX <== $;\n", "stInEphX", "0") },
  {
    id: "R2-chg-blind-ignores-eph",
    file: J,
    edits: to("    chg.inputs[3] <== $;\n", "lane.ephX", "0"),
    by: ["refused: R2 agent change blinding on ephX 0"],
  },
  {
    id: "R2-chg-blind-is-round-1",
    file: J,
    edits: [
      ["    component chg = Poseidon(4);\n", "    component chg = Poseidon(3);\n"],
      ...drop("    chg.inputs[3] <== lane.ephX;\n"),
    ],
    by: ["refused: R2 agent change blinding without the proof's ephX"],
  },
  {
    id: "R2-chg-blind-eph-is-the-writer",
    file: J,
    edits: to("    chg.inputs[3] <== $;\n", "lane.ephX", "stInEphX"),
    by: ["refused: R2 agent change blinding on the state writer's ephX"],
  },
  {
    id: "R2-state-nullifier-holds-eph",
    file: J,
    edits: [
      [
        "    component oldNul = CapNul();\n    oldNul.capId <== cap.capId;\n    oldNul.capKey <== capKey;\n    oldNul.seq <== stSeq;\n",
        "    component oldNul = Poseidon(5);\n    oldNul.inputs[0] <== DOM_CAPNUL();\n    oldNul.inputs[1] <== cap.capId;\n    oldNul.inputs[2] <== capKey;\n    oldNul.inputs[3] <== stSeq;\n    oldNul.inputs[4] <== stInEphX;\n",
      ],
      ["    js.stNul <== oldNul.nul;\n", "    js.stNul <== oldNul.out;\n"],
    ],
    by: SAME_SEQ,
  },
  { id: "state-nullifier-of-new-seq", file: J, edits: to("    oldNul.seq <== $;\n", "stSeq", "stSeq + 1") },
  {
    id: "cap-act-range-off",
    file: CAP,
    edits: to("    actR.in <== $;\n", "capAct", "0"),
    by: ["refused: agent re-splits params: capAct + 2^64, capWin - 1"],
  },
  {
    id: "cap-win-range-off",
    file: CAP,
    edits: to("    winR.in <== $;\n", "capWin", "0"),
    by: ["refused: agent re-splits params: capWin + 2^64, winLen - 1"],
  },
  {
    id: "win-len-range-off",
    file: CAP,
    edits: to("    lenR.in <== $;\n", "winLen_s", "0"),
    by: ["refused: agent re-splits params: winLen + 2^32, expiry - 1", "refused: owner sets winLen 2^32"],
  },
  {
    id: "win-len-33-bits",
    file: CAP,
    edits: to("    component lenR = Range($);\n", "32", "33"),
    by: ["refused: agent re-splits params: winLen + 2^32, expiry - 1", "refused: owner sets winLen 2^32"],
  },
  {
    id: "expiry-range-off",
    file: CAP,
    edits: to("    expR.in <== $;\n", "expiry_s", "0"),
    by: ["refused: owner sets expiry 2^64"],
  },
  {
    id: "params-limbs-overlap",
    file: CAP,
    edits: to(
      "    params <== capAct + $ * capWin + (1 << 128) * winLen_s + (1 << 160) * expiry_s;\n",
      "(1 << 64)",
      "(1 << 63)",
    ),
  },
  {
    id: "win-start-range-off",
    file: CAP,
    edits: to("    startR.in <== $;\n", "winStart_s", "0"),
    by: ["refused: plain stWinStart_s 2^64"],
  },
  {
    id: "total-range-off",
    file: CAP,
    edits: to("    totalR.in <== $;\n", "total", "0"),
    by: ["refused: plain stTotal 2^64"],
  },
  {
    id: "now-range-off",
    file: CAP,
    edits: to("    nowR.in <== $;\n", "now_s", "0"),
    by: ["refused: plain now_s 2^64"],
  },
  {
    id: "spend-range-off",
    file: CAP,
    edits: to("    spendR.in <== $;\n", "spend", "0"),
    equivalent: true,
    reason:
      "spend is isAgent * (inAmount[0] - outAmount1). Both are Note amounts under 2^64, and the conservation line " +
      "makes the difference outAmount0 + lane.fee + relayer_fee + wd with slot 1's amount 0 in agent mode, so it " +
      "is never negative and never reaches 2^64. The range states LessEqThan(64)'s precondition inside CapStep.",
  },
  {
    id: "act-cap-off",
    file: CAP,
    edits: to("    signal moved <== $;\n", "(1 - idle.out) * actOk.out", "1 - idle.out"),
    by: ["T-ACT refused: spend one over capAct"],
  },
  {
    id: "win-cap-off",
    file: CAP,
    edits: to("    signal capsOk <== $;\n", "moved * winOk.out", "moved"),
    by: ["T-WIN refused: total one over capWin"],
  },
  {
    id: "expiry-off",
    file: CAP,
    edits: to("    signal timeOk <== $;\n", "started.out * live.out", "started.out"),
    by: ["T-EXPIRY refused: now_s + 120 one past expiry"],
  },
  {
    id: "expiry-lag-off",
    file: CAP,
    edits: to("    live.in[0] <== $;\n", "now_s + 120", "now_s"),
    by: ["T-EXPIRY refused: now_s + 120 one past expiry"],
  },
  { id: "caps-and-time-not-joined", file: CAP, edits: to("    ok <== $;\n", "capsOk * timeOk", "capsOk") },
  {
    id: "act-strict",
    file: CAP,
    edits: to("    component actOk = $(64);\n", "LessEqThan", "LessThan"),
    by: ["T-EQ agent: spend exactly capAct, total exactly capWin"],
  },
  {
    id: "win-strict",
    file: CAP,
    edits: to("    component winOk = $(65);\n", "LessEqThan", "LessThan"),
    by: ["T-EQ agent: spend exactly capAct, total exactly capWin"],
  },
  {
    id: "roll-strict",
    file: CAP,
    edits: to("    component roll = $(65);\n", "LessEqThan", "LessThan"),
    by: ["T-ROLL agent: the window rolls at exactly winStart + winLen"],
  },
  {
    id: "started-strict",
    file: CAP,
    edits: to("    component started = $(64);\n", "LessEqThan", "LessThan"),
    by: ["agent: now_s exactly winStart"],
  },
  {
    id: "live-strict",
    file: CAP,
    edits: to("    component live = $(65);\n", "LessEqThan", "LessThan"),
    by: ["T-EXPIRY agent: now_s + 120 exactly expiry"],
  },
  {
    id: "total-never-resets",
    file: CAP,
    edits: to("    signal carried <== $;\n", "(1 - roll.out) * total", "total"),
    by: ["T-ROLL agent: the window rolls at exactly winStart + winLen"],
  },
  {
    id: "total-always-resets",
    file: CAP,
    edits: to("    signal carried <== $;\n", "(1 - roll.out) * total", "0"),
    by: ["refused: agent drops the carried total"],
  },
  {
    id: "winstart-never-rolls",
    file: CAP,
    edits: to("    winStartNext <== $;\n", "roll.out * (now_s - winStart_s) + winStart_s", "winStart_s"),
    by: ["refused: agent keeps a rolled window's start"],
  },
  {
    id: "roll-ignores-win-len",
    file: CAP,
    edits: to("    roll.in[0] <== $;\n", "winStart_s + winLen_s", "winStart_s"),
  },
  { id: "ct-rows-swapped", file: CAP, edits: to("        pad[i].inputs[5] <== $;\n", "i", "1 - i") },
  { id: "ct-pad-ignores-seq", file: CAP, edits: to("        pad[i].inputs[3] <== $;\n", "seq", "0") },
  { id: "ct-pad-ignores-cap-key", file: CAP, edits: to("        pad[i].inputs[2] <== $;\n", "capKey", "0") },
  {
    id: "R1-ct-pad-ignores-eph",
    file: CAP,
    edits: to("        pad[i].inputs[4] <== $;\n", "ephX", "0"),
    by: ["agent: spend under the cap", "MEDIUM-1 agent: the same state, another spend, another eph"],
  },
  { id: "ct-pad-eph-is-y", file: J, edits: to("    ct.ephX <== $;\n", "lane.ephX", "lane.ephY") },
  { id: "ct-pad-ignores-cap-id", file: CAP, edits: to("        pad[i].inputs[1] <== $;\n", "capId", "0") },
  {
    id: "ct0-drops-change",
    file: CAP,
    edits: to("    ct0 <== total + $ + (1 << 128) * winStart_s + pad[0].out;\n", "(1 << 64) * change", "0"),
  },
  { id: "ct1-unpadded", file: CAP, edits: to("    ct1 <== $;\n", "params + pad[1].out", "params") },
];

export const JS4C_MUTANTS = [...CAPS, ...PLAIN];
