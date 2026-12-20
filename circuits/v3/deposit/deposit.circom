pragma circom 2.1.6;

include "../lib/note.circom";
include "../lib/fee_lane.circom";
include "../lib/divrem.circom";
include "circomlib/circuits/poseidon.circom";

// DEP (A §6.2). Public (3), all outputs: note, fee_note, hCtx.
// hCtx = Poseidon8(DOM_DEP, value, base, fee_commit, ephX, ephY, fee_ct, cfg_version)
//   (A §6.2 Poseidon6, plus fee_ct after ephY per E-22, plus base for the faucet).
// Deposit passes base = value. Faucet passes base = 0 (E-21). The circuit does not
// force those; pool.move dep_fee_base does, and both still hash the same eight inputs.
// Note() ranges value - fee to 64 bits, so a fee above the value is rejected there.
template Deposit() {
    signal input value;
    signal input pk;
    signal input blind;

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

    signal output note;
    signal output fee_note;
    signal output hCtx;

    component vR = Range(64);
    vR.in <== value;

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

    signal net <== value - lane.fee;

    component n = Note();
    n.amount <== net;
    n.pk <== pk;
    n.blinding <== blind;
    note <== n.out;
    fee_note <== lane.fee_note;

    component hc = Poseidon(8);
    hc.inputs[0] <== DOM_DEP();
    hc.inputs[1] <== value;
    hc.inputs[2] <== base;
    hc.inputs[3] <== fee_commit;
    hc.inputs[4] <== lane.ephX;
    hc.inputs[5] <== lane.ephY;
    hc.inputs[6] <== lane.fee_ct;
    hc.inputs[7] <== cfg_version;
    hCtx <== hc.out;
}

component main = Deposit();
