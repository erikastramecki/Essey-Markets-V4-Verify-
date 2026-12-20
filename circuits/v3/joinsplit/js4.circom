pragma circom 2.1.6;

include "../lib/joinsplit.circom";
include "../lib/note.circom";
include "../lib/fee_lane.circom";
include "../lib/divrem.circom";
include "circomlib/circuits/poseidon.circom";

// JS4: Transaction(20, 2, 4) + fee_lane (A §6.1). Fee base = withdraw amount, 0 on a transfer (E-21).
// hOut = Poseidon5(DOM_JSO, out0, out1, fee_note, pad)
// hCtx = Poseidon9(DOM_JS, publicAmount, extHash, fee_commit, ephX, ephY, fee_ct, cfg_version, relayer_fee)
//   (A §6.1, plus fee_ct immediately after ephY per E-22).
// extHash is keccak and cannot be opened here, so it does not tie the conservation's relayer_fee
// to the fee pool.move pays. The ninth term does: pool.move h_ctx_js folds the fee it pays out.
// Public (5), all outputs: rootOut, n0Out, n1Out, hOut, hCtx. circom orders outputs before
// public inputs, so a public-input root would land after hCtx and pool.move joinsplit packs
// (root, n0, n1, h_out, h_ctx). The three echoes keep that order.
// Amount ranges live in the gadgets: Note() ranges each note amount to 64 bits and
// FeeLane ranges base (= wd) and fee.
template JS4(levels) {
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

    signal output rootOut;
    signal output n0Out;
    signal output n1Out;
    signal output hOut;
    signal output hCtx;

    rootOut <== root;
    n0Out <== n0;
    n1Out <== n1;

    component js = JoinSplit2(levels);
    js.root <== root;
    js.nullifier[0] <== n0;
    js.nullifier[1] <== n1;
    for (var i = 0; i < 2; i++) {
        js.inAmount[i] <== inAmount[i];
        js.inPrivateKey[i] <== inPrivateKey[i];
        js.inBlinding[i] <== inBlinding[i];
        js.inPathIndices[i] <== inPathIndices[i];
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

    component ho = Poseidon(5);
    ho.inputs[0] <== DOM_JSO();
    ho.inputs[1] <== o0.out;
    ho.inputs[2] <== o1.out;
    ho.inputs[3] <== lane.fee_note;
    ho.inputs[4] <== pad.out;
    hOut <== ho.out;

    component hc = Poseidon(9);
    hc.inputs[0] <== DOM_JS();
    hc.inputs[1] <== publicAmount;
    hc.inputs[2] <== extHash;
    hc.inputs[3] <== fee_commit;
    hc.inputs[4] <== lane.ephX;
    hc.inputs[5] <== lane.ephY;
    hc.inputs[6] <== lane.fee_ct;
    hc.inputs[7] <== cfg_version;
    hc.inputs[8] <== relayer_fee;
    hCtx <== hc.out;
}

component main = JS4(20);
