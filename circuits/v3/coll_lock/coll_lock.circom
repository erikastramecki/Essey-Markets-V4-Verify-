pragma circom 2.1.6;

include "../lib/joinsplit.circom";
include "../lib/note.circom";
include "../lib/range.circom";
include "../lib/fee_lane.circom";
include "../lib/domains.circom";
include "../lib/pad.circom";
include "circomlib/circuits/poseidon.circom";

// CollLock kind 16 (E-28). Spends 2 tree notes into a room-local lock, change, and a fee note (base 0, E-21).
// lock = Poseidon3(amt, lockPk, b). lockPk is a free private input: this circuit does not open it.
// Health OPEN and TOPUP prove lockPk = Poseidon4(DOM_LOCK_COLL, loan_key, borrowerPk, 0) (E-1).
// Public (6): lock, hOut, hCtx, root, n0, n1. Z1 PRV-29 (d), coordinator ruling Q1: the pool inserts
// [change, fee_note, pad0, pad1] under [n0, n1], hOut = Poseidon5(DOM_CL, change, fee_note, pad0, pad1).
// hCtx = Poseidon8(DOM_CL, loanKey, fee_commit, ephX, ephY, fee_ct, extHash, relayer_fee), fee_ct after ephY per E-22.
// relayer_fee is the last hCtx term (burst-night ruling 2): Move rebuilds hCtx from the fee it pays out.
template CollLock(levels) {
    signal input root;
    signal input n0;
    signal input n1;
    signal input inAmount[2];
    signal input inPrivateKey[2];
    signal input inBlinding[2];
    signal input inPathIndices[2];
    signal input inPathElements[2][levels];

    signal input amt;
    signal input lockPk;
    signal input b;
    signal input cAmt;
    signal input cPk;
    signal input cBlind;
    signal input relayer_fee;
    signal input loanKey;
    signal input extHash;
    signal input padPk0;
    signal input padBlind0;
    signal input padPk1;
    signal input padBlind1;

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

    signal output lock;
    signal output hOut;
    signal output hCtx;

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

    component lk = Note();
    lk.amount <== amt;
    lk.pk <== lockPk;
    lk.blinding <== b;
    lock <== lk.out;

    component ch = Note();
    ch.amount <== cAmt;
    ch.pk <== cPk;
    ch.blinding <== cBlind;
    signal change <== ch.out;

    component rf = U64();
    rf.in <== relayer_fee;

    base === 0;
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
    signal fee_note <== lane.fee_note;

    js.sumIns === amt + cAmt + lane.fee + relayer_fee;

    component pad0 = PadLeaf();
    pad0.pk <== padPk0;
    pad0.blinding <== padBlind0;
    component pad1 = PadLeaf();
    pad1.pk <== padPk1;
    pad1.blinding <== padBlind1;

    component ho = Poseidon(5);
    ho.inputs[0] <== DOM_CL();
    ho.inputs[1] <== change;
    ho.inputs[2] <== fee_note;
    ho.inputs[3] <== pad0.out;
    ho.inputs[4] <== pad1.out;
    hOut <== ho.out;

    component hc = Poseidon(8);
    hc.inputs[0] <== DOM_CL();
    hc.inputs[1] <== loanKey;
    hc.inputs[2] <== fee_commit;
    hc.inputs[3] <== lane.ephX;
    hc.inputs[4] <== lane.ephY;
    hc.inputs[5] <== lane.fee_ct;
    hc.inputs[6] <== extHash;
    hc.inputs[7] <== relayer_fee;
    hCtx <== hc.out;
}

component main {public [root, n0, n1]} = CollLock(20);
