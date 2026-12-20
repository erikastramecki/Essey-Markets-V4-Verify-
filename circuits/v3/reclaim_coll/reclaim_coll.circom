pragma circom 2.1.6;

include "../lib/lock.circom";
include "../lib/note.circom";
include "../lib/fee_lane.circom";
include "../lib/domains.circom";
include "../lib/pad.circom";
include "circomlib/circuits/poseidon.circom";

// ReclaimColl, kind 17 (A3 reply and reply 2; Z1 freeze §3.7). Opens the E-1 collateral leaf; no root, no path.
// Six public outputs in order: lock, N, nDummy, loanKeyPub, hOut, hCtx. Move sets lock from Collateral.coll_note.
// loan_key is echoed as an output because circom lists outputs before public inputs.
// N = Poseidon3(DOM_CNULL, loan_key, lock). The pool inserts [outNote, fee_note, pad0, pad1] under [N, nDummy].
// encHash is keccak256(bcs(encs)) mod r of the ciphertexts the entry inserts (1408Z 1d).
// collAmt and outAmt get their 64-bit range inside CollLockNote and Note; fee is ranged in FeeLane.
function KIND() {
    return 17;
}

template ReclaimColl() {
    signal input loan_key;
    signal input collAmt;
    signal input borrowerSk;
    signal input collBlind;
    signal input outAmt;
    signal input outPk;
    signal input outB;
    signal input relayerField;
    signal input relayer_fee;
    signal input cfg_version;
    signal input encHash;
    signal input padPk0;
    signal input padBlind0;
    signal input padPk1;
    signal input padBlind1;
    signal input dummySeed;

    signal input base;
    signal input fee_bps;
    signal input fee_min;
    signal input fee_max;
    signal input fee_pk;
    signal input tX;
    signal input tY;
    signal input fee_salt;
    signal input eph;
    signal input q;
    signal input r;
    signal input fee_commit;

    signal output lock;
    signal output N;
    signal output nDummy;
    signal output loanKeyPub;
    signal output hOut;
    signal output hCtx;

    loanKeyPub <== loan_key;

    component owner = NotePk();
    owner.sk <== borrowerSk;

    component L = CollLockNote();
    L.collAmt <== collAmt;
    L.loanKey <== loan_key;
    L.borrowerPk <== owner.pk;
    L.collBlind <== collBlind;
    lock <== L.note;

    component n = Poseidon(3);
    n.inputs[0] <== DOM_CNULL();
    n.inputs[1] <== loan_key;
    n.inputs[2] <== L.note;
    N <== n.out;

    component dn = DummyNull();
    dn.seed <== dummySeed;
    nDummy <== dn.out;

    relayer_fee === 0;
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

    collAmt === outAmt + lane.fee + relayer_fee;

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

    component ho = Poseidon(5);
    ho.inputs[0] <== KIND();
    ho.inputs[1] <== outN.out;
    ho.inputs[2] <== lane.fee_note;
    ho.inputs[3] <== pad0.out;
    ho.inputs[4] <== pad1.out;
    hOut <== ho.out;

    component hc = Poseidon(9);
    hc.inputs[0] <== KIND();
    hc.inputs[1] <== loan_key;
    hc.inputs[2] <== fee_commit;
    hc.inputs[3] <== lane.ephX;
    hc.inputs[4] <== lane.ephY;
    hc.inputs[5] <== lane.fee_ct;
    hc.inputs[6] <== relayerField;
    hc.inputs[7] <== relayer_fee;
    hc.inputs[8] <== encHash;
    hCtx <== hc.out;
}

component main = ReclaimColl();
