pragma circom 2.1.6;

include "../lib/lock.circom";
include "../lib/note.circom";
include "../lib/merkle.circom";
include "../lib/fee_flat.circom";
include "../lib/pad.circom";
include "../lib/range.circom";
include "circomlib/circuits/comparators.circom";
include "circomlib/circuits/poseidon.circom";

// Reclaim, kind 3 (Z1 freeze §3.6): one key and one entry for offer and bid locks.
// Public outputs, in Move's order: rootOut, N, nDummy, hCtx, hOut. root is echoed as rootOut because
// circom lists outputs before public inputs (js4.circom:15-17).
// The lock is a pool leaf opened under a private field, so the proof names no loan and no room.
// The bond (DOS-02): FeeFlat with on = (now_s < unlock_s) and base = amount, so an early reclaim pays F,
// an on-time one pays 0, and an early reclaim of a lock under 10 F has no witness.
// Move checks now_s against the clock; hCtx binds it.
// encHash is keccak256(bcs(encs)) mod r of the four ciphertexts the entry inserts; Move rebuilds it.
// amount and unlock_s get their 64-bit range inside Lock5, outAmt inside Note.
function VERSION() {
    return 4;
}

template Reclaim(levels) {
    signal input field;
    signal input amount;
    signal input ownerSk;
    signal input ns;
    signal input b;
    signal input unlock_s;
    signal input lockIndex;
    signal input lockPath[levels];
    signal input root;
    signal input now_s;
    signal input outAmt;
    signal input outPk;
    signal input outB;
    signal input padPk0;
    signal input padBlind0;
    signal input padPk1;
    signal input padBlind1;
    signal input dummySeed;
    signal input relayerField;
    signal input relayer_fee;
    signal input encHash;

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
    signal output N;
    signal output nDummy;
    signal output hCtx;
    signal output hOut;

    component owner = NotePk();
    owner.sk <== ownerSk;

    component L = Lock5();
    L.field <== field;
    L.ownerPk <== owner.pk;
    L.ns <== ns;
    L.amount <== amount;
    L.b <== b;
    L.unlock_s <== unlock_s;
    N <== L.N;

    component path = MerkleProof(levels);
    path.leaf <== L.lock;
    path.pathIndices <== lockIndex;
    for (var i = 0; i < levels; i++) path.pathElements[i] <== lockPath[i];
    path.root === root;
    rootOut <== root;

    component nowR = U64();
    nowR.in <== now_s;
    component early = LessThan(64);
    early.in[0] <== now_s;
    early.in[1] <== unlock_s;

    component relayerFeeR = U64();
    relayerFeeR.in <== relayer_fee;

    base === amount;
    component lane = FeeFlat();
    lane.on <== early.out;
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

    amount === outAmt + lane.fee + relayer_fee;

    component outN = Note();
    outN.amount <== outAmt;
    outN.pk <== outPk;
    outN.blinding <== outB;

    component pad0 = PadLeaf();
    pad0.pk <== padPk0;
    pad0.blinding <== padBlind0;
    component pad1 = PadLeaf();
    pad1.pk <== padPk1;
    pad1.blinding <== padBlind1;
    component dummy = DummyNull();
    dummy.seed <== dummySeed;
    nDummy <== dummy.out;

    component hc = Poseidon(6);
    hc.inputs[0] <== VERSION();
    hc.inputs[1] <== fee_commit;
    hc.inputs[2] <== relayerField;
    hc.inputs[3] <== relayer_fee;
    hc.inputs[4] <== now_s;
    hc.inputs[5] <== encHash;
    hCtx <== hc.out;

    component ho = Poseidon(7);
    ho.inputs[0] <== outN.out;
    ho.inputs[1] <== lane.fee_note;
    ho.inputs[2] <== pad0.out;
    ho.inputs[3] <== pad1.out;
    ho.inputs[4] <== lane.ephX;
    ho.inputs[5] <== lane.ephY;
    ho.inputs[6] <== lane.fee_ct;
    hOut <== ho.out;
}

component main = Reclaim(20);
