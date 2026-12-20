pragma circom 2.1.6;

include "../lib/fee_lane.circom";

// Standalone fee_lane so SP-03 can size the gadget on its own.
// Public: fee_commit, fee_note, ephX, ephY, fee_ct (5).
template FeeLaneMain() {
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
    signal output fee_note;
    signal output ephX;
    signal output ephY;
    signal output fee_ct;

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
    signal fee <== lane.fee;
    fee === lane.fee;
    fee_note <== lane.fee_note;
    ephX <== lane.ephX;
    ephY <== lane.ephY;
    fee_ct <== lane.fee_ct;
}

component main {public [fee_commit]} = FeeLaneMain();
