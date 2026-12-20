pragma circom 2.1.6;

include "../lib/joinsplit.circom";
include "../lib/note.circom";
include "../lib/lock.circom";
include "../lib/fee_lane.circom";
include "../lib/range.circom";
include "circomlib/circuits/poseidon.circom";

// LockBid, kind 1 (C §8.3). Public (7), circom order: hOuts, hCtx, root, publicAmount, extHash, n0, n1.
// hOuts = Poseidon7(lock, change, fee_note, commit, ephX, ephY, fee_ct), fee_ct after ephY per E-22.
// hCtx = Poseidon3(roomField, fee_commit, relayer_fee): Move rebuilds it from the fee it pays (burst-night ruling 2).
// Fee base 0 (E-21). publicAmount = -relayer_fee (E-25, no insert fee).
// amount and chg get their 64-bit range inside Lock4 and Note. Lock4's N is not exposed: a bid spends no lock.
template LockBid(levels) {
    signal input root;
    signal input publicAmount;
    signal input extHash;
    signal input n0;
    signal input n1;
    signal input inAmount[2];
    signal input inPrivateKey[2];
    signal input inBlinding[2];
    signal input inPathIndices[2];
    signal input inPathElements[2][levels];

    signal input amount;
    signal input ownerPk;
    signal input ns;
    signal input b;
    signal input roomField;
    signal input v;
    signal input s;
    signal input chg;
    signal input pkC;
    signal input bC;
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

    signal output hOuts;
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

    component L = Lock4();
    L.field <== roomField;
    L.ownerPk <== ownerPk;
    L.ns <== ns;
    L.amount <== amount;
    L.b <== b;

    component commit = Poseidon(3);
    commit.inputs[0] <== DOM_BID();
    commit.inputs[1] <== v;
    commit.inputs[2] <== s;

    component vR = U64();
    vR.in <== v;
    component cover = NonNegDiff(64);
    cover.lo <== v;
    cover.hi <== amount;

    component ch = Note();
    ch.amount <== chg;
    ch.pk <== pkC;
    ch.blinding <== bC;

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

    component rf = U64();
    rf.in <== relayer_fee;
    publicAmount + relayer_fee === 0;
    js.sumIns + publicAmount === amount + chg + lane.fee;

    component ho = Poseidon(7);
    ho.inputs[0] <== L.lock;
    ho.inputs[1] <== ch.out;
    ho.inputs[2] <== lane.fee_note;
    ho.inputs[3] <== commit.out;
    ho.inputs[4] <== lane.ephX;
    ho.inputs[5] <== lane.ephY;
    ho.inputs[6] <== lane.fee_ct;
    hOuts <== ho.out;

    component hc = Poseidon(3);
    hc.inputs[0] <== roomField;
    hc.inputs[1] <== fee_commit;
    hc.inputs[2] <== relayer_fee;
    hCtx <== hc.out;

    signal extSq <== extHash * extHash;
}

component main {public [root, publicAmount, extHash, n0, n1]} = LockBid(20);
