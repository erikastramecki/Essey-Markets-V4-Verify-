pragma circom 2.1.6;

include "../../v3/lib/divrem.circom";
include "../../v3/lib/domains.circom";
include "../../v3/lib/fee_lane.circom";
include "../../v3/lib/note.circom";
include "../lib/cap.circom";
include "../lib/domains_v4.circom";
include "../lib/joinsplit_c.circom";
include "circomlib/circuits/comparators.circom";
include "circomlib/circuits/poseidon.circom";

// JS4C: JS4 (../../v3/joinsplit/js4.circom:20-138) with a private `mode`. Public (5), all outputs, JS4's order:
// rootOut, n0Out, n1Out, hOut, hCtx.
// hOut = Poseidon5(DOM_JSO, out0, out1, fee_note, pad slot)
// hCtx = Poseidon12(DOM_JS2, publicAmount, extHash, fee_commit, ephX, ephY, fee_ct, cfg_version, relayer_fee,
//                   now_s, cap_ct0, cap_ct1)
//
// mode 1, agent: holds the key behind agentPk. Input 0 is a capped note of capId, input 1 is the cap state leaf
//   (in the tree, always), out1 is the change back to cpk under the blinding
//   Poseidon4(DOM_CAPCB, capKey, seq + 1, ephX), and the pad slot is the next state: same params, seq + 1, window
//   and total from CapStep.
//   spend = in0 - out1 is everything that leaves the capped balance: out0, the amount paid out, the lane fee and
//   the relayer fee (the conservation line below).
// mode 2, owner: holds the key behind ownerPk. Each input may be a capped note, input 1 may be the state leaf, and
//   the pad slot is a plain pad or a state of capId with any params, at seq + 1 after a consumed state, else 0.
// any other mode, plain: JS4's statement. No cap signal is constrained beyond its range.
//
// cap_ct0 and cap_ct1 are the owner's read (CapCt) whenever the pad slot is a state. Otherwise they are free: the
// SDK sends Poseidon3(DOM_CAPCT, r, i) on a fresh r (R2), which this circuit cannot tell from any other field
// element and does not try to.
// Every value a cap proof publishes holds this proof's own lane.ephX: cap_ct, the change note and the next state
// (review round 2). The state nullifier does not. stInEphX is the ephX of the proof that wrote the consumed state.
// A state leaf is a Poseidon7 and only the pad slot here makes one. Agent mode derives it from a state in the tree,
// owner mode needs the owner key, so the first state of a cap is the owner's.
template JS4C(levels) {
    signal input root;
    signal input n0;
    signal input n1;
    signal input inAmount[2];
    signal input inPrivateKey[2];
    signal input inBlinding[2];
    signal input inPathIndices[2];
    signal input inPathElements[2][levels];
    signal input publicAmount;
    signal input extHash;
    signal input withdraw;
    signal input wd;
    signal input outAmount0;
    signal input outPk0;
    signal input outBlind0;
    signal input outAmount1;
    signal input outPk1;
    signal input outBlind1;
    signal input padPk;
    signal input padBlind;
    signal input relayer_fee;

    signal input base;
    signal input fee_bps;
    signal input fee_min;
    signal input fee_max;
    signal input fee_pk;
    signal input tX;
    signal input tY;
    signal input fee_salt;
    signal input cfg_version;
    signal input eph;
    signal input q;
    signal input r;
    signal input fee_commit;

    signal input now_s;
    signal input cap_ct0;
    signal input cap_ct1;
    signal input mode;
    signal input capSk;
    signal input ownerPk;
    signal input agentPk;
    signal input capKey;
    signal input inCapped[2];
    signal input stIn;
    signal input stOut;
    signal input stParams;
    signal input stWinStart_s;
    signal input stTotal;
    signal input stSeq;
    signal input stInEphX;
    signal input capAct;
    signal input capWin;
    signal input winLen_s;
    signal input expiry_s;
    signal input newWinStart_s;
    signal input newTotal;

    signal output rootOut;
    signal output n0Out;
    signal output n1Out;
    signal output hOut;
    signal output hCtx;

    rootOut <== root;
    n0Out <== n0;
    n1Out <== n1;

    component agentM = IsEqual();
    agentM.in[0] <== mode;
    agentM.in[1] <== 1;
    component ownerM = IsEqual();
    ownerM.in[0] <== mode;
    ownerM.in[1] <== 2;
    signal isAgent <== agentM.out;
    signal isOwner <== ownerM.out;
    signal plain <== 1 - isAgent - isOwner;

    component stOutB = Bool();
    stOutB.in <== stOut;
    plain * inCapped[0] === 0;
    plain * inCapped[1] === 0;
    plain * stIn === 0;
    plain * stOut === 0;
    isAgent * (1 - inCapped[0]) === 0;
    isAgent * (1 - stIn) === 0;
    isAgent * (1 - stOut) === 0;

    component holder = NotePk();
    holder.sk <== capSk;
    isOwner * (holder.pk - ownerPk) === 0;
    isAgent * (holder.pk - agentPk) === 0;

    component cap = CapId();
    cap.ownerPk <== ownerPk;
    cap.agentPk <== agentPk;
    cap.capKey <== capKey;

    component old = CapState();
    old.capId <== cap.capId;
    old.params <== stParams;
    old.winStart_s <== stWinStart_s;
    old.total <== stTotal;
    old.seq <== stSeq;
    old.capKey <== capKey;
    old.ephX <== stInEphX;
    component oldNul = CapNul();
    oldNul.capId <== cap.capId;
    oldNul.capKey <== capKey;
    oldNul.seq <== stSeq;

    component js = JoinSplitC(levels);
    js.root <== root;
    js.nullifier[0] <== n0;
    js.nullifier[1] <== n1;
    js.cpk <== cap.cpk;
    js.nk <== cap.nk;
    js.stOn <== stIn;
    js.stLeaf <== old.leaf;
    js.stNul <== oldNul.nul;
    for (var i = 0; i < 2; i++) {
        js.inAmount[i] <== inAmount[i];
        js.inPrivateKey[i] <== inPrivateKey[i];
        js.inBlinding[i] <== inBlinding[i];
        js.inPathIndices[i] <== inPathIndices[i];
        js.capped[i] <== inCapped[i];
        for (var j = 0; j < levels; j++) js.inPathElements[i][j] <== inPathElements[i][j];
    }

    component wB = Bool();
    wB.in <== withdraw;
    (1 - withdraw) * publicAmount === 0;
    (1 - withdraw) * wd === 0;
    withdraw * (publicAmount + wd) === 0;
    base === wd;

    component lane = FeeLane();
    lane.base <== base;
    lane.fee_bps <== fee_bps;
    lane.fee_min <== fee_min;
    lane.fee_max <== fee_max;
    lane.fee_pk <== fee_pk;
    lane.tX <== tX;
    lane.tY <== tY;
    lane.fee_salt <== fee_salt;
    lane.cfg_version <== cfg_version;
    lane.eph <== eph;
    lane.q <== q;
    lane.r <== r;
    lane.fee_commit <== fee_commit;

    component o0 = Note();
    o0.amount <== outAmount0;
    o0.pk <== outPk0;
    o0.blinding <== outBlind0;
    component o1 = Note();
    o1.amount <== outAmount1;
    o1.pk <== outPk1;
    o1.blinding <== outBlind1;
    component pad = Note();
    pad.amount <== 0;
    pad.pk <== padPk;
    pad.blinding <== padBlind;

    component rf = Range(64);
    rf.in <== relayer_fee;

    js.sumIns + publicAmount === outAmount0 + outAmount1 + lane.fee + relayer_fee;

    // Outside agent mode the difference may be negative, so the step sees 0 there and its result is unused.
    signal spend <== isAgent * (inAmount[0] - outAmount1);

    component lim = CapParams();
    lim.capAct <== capAct;
    lim.capWin <== capWin;
    lim.winLen_s <== winLen_s;
    lim.expiry_s <== expiry_s;

    component step = CapStep();
    step.capAct <== capAct;
    step.capWin <== capWin;
    step.winLen_s <== winLen_s;
    step.expiry_s <== expiry_s;
    step.winStart_s <== stWinStart_s;
    step.total <== stTotal;
    step.now_s <== now_s;
    step.spend <== spend;

    component newStartR = Range(64);
    newStartR.in <== newWinStart_s;
    component newTotalR = Range(64);
    newTotalR.in <== newTotal;
    signal newSeq <== stIn * (stSeq + 1);

    isAgent * (1 - step.ok) === 0;
    isAgent * (lim.params - stParams) === 0;
    isAgent * (newWinStart_s - step.winStartNext) === 0;
    isAgent * (newTotal - step.totalNext) === 0;

    component chg = Poseidon(4);
    chg.inputs[0] <== DOM_CAPCB();
    chg.inputs[1] <== capKey;
    chg.inputs[2] <== newSeq;
    chg.inputs[3] <== lane.ephX;
    isAgent * (outPk1 - cap.cpk) === 0;
    isAgent * (outBlind1 - chg.out) === 0;

    component next = CapState();
    next.capId <== cap.capId;
    next.params <== lim.params;
    next.winStart_s <== newWinStart_s;
    next.total <== newTotal;
    next.seq <== newSeq;
    next.capKey <== capKey;
    next.ephX <== lane.ephX;
    signal padLeaf <== stOut * (next.leaf - pad.out) + pad.out;

    component ct = CapCt();
    ct.capId <== cap.capId;
    ct.capKey <== capKey;
    ct.seq <== newSeq;
    ct.ephX <== lane.ephX;
    ct.total <== newTotal;
    ct.change <== outAmount1;
    ct.winStart_s <== newWinStart_s;
    ct.params <== lim.params;
    stOut * (cap_ct0 - ct.ct0) === 0;
    stOut * (cap_ct1 - ct.ct1) === 0;

    component ho = Poseidon(5);
    ho.inputs[0] <== DOM_JSO();
    ho.inputs[1] <== o0.out;
    ho.inputs[2] <== o1.out;
    ho.inputs[3] <== lane.fee_note;
    ho.inputs[4] <== padLeaf;
    hOut <== ho.out;

    component hc = Poseidon(12);
    hc.inputs[0] <== DOM_JS2();
    hc.inputs[1] <== publicAmount;
    hc.inputs[2] <== extHash;
    hc.inputs[3] <== fee_commit;
    hc.inputs[4] <== lane.ephX;
    hc.inputs[5] <== lane.ephY;
    hc.inputs[6] <== lane.fee_ct;
    hc.inputs[7] <== cfg_version;
    hc.inputs[8] <== relayer_fee;
    hc.inputs[9] <== now_s;
    hc.inputs[10] <== cap_ct0;
    hc.inputs[11] <== cap_ct1;
    hCtx <== hc.out;
}

component main = JS4C(20);
