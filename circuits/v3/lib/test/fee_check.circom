pragma circom 2.1.6;
include "../fee_lane.circom";

// Pins every fee_lane output, including the internal fee, so a bad commit,
// a bad blind, or a bad range fails witness generation.
template FeeCheck() {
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
    signal input expectedFee;
    signal input expectedNote;
    signal input expectedEx;
    signal input expectedEy;
    signal input expectedCt;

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
    lane.fee === expectedFee;
    lane.fee_note === expectedNote;
    lane.ephX === expectedEx;
    lane.ephY === expectedEy;
    lane.fee_ct === expectedCt;
}

component main = FeeCheck();
