pragma circom 2.1.6;

include "circomlib/circuits/bitify.circom";
include "circomlib/circuits/comparators.circom";
include "circomlib/circuits/poseidon.circom";
include "ecdh_blind.circom";
include "domains.circom";

// PRV-02 O1, Z1 D5. FeeLane's signals plus `on`; a new file because fee_lane.circom is pinned by 12 manifest rows.
// fee = on * (fee_bps == 0 ? 0 : fee_min). F is fee_min of the config opening that fee_commit binds.
// A live fee needs fee_min == fee_max, so a rate config (bps, 0, max) has no witness here rather than charging 0.
// q and r stay as inputs fixed to 0 so the witness builders keep FeeLane's field list.
// The rate cap stays (fee_lane.circom:107-116): fee * 10000 <= base * MAX_FEE_BPS, so base >= 10 * F when live.
// fee_note, fee_ct and fee_commit are FeeLane's (fee_lane.circom:118-151), term for term.
template FeeFlat() {
    signal input on;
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

    signal output fee;
    signal output fee_note;
    signal output ephX;
    signal output ephY;
    signal output fee_ct;

    on * (1 - on) === 0;
    q === 0;
    r === 0;

    component baseR = Num2Bits(64);
    baseR.in <== base;
    component minR = Num2Bits(64);
    minR.in <== fee_min;
    component maxR = Num2Bits(64);
    maxR.in <== fee_max;
    component bpsR = Num2Bits(14);
    bpsR.in <== fee_bps;
    signal bpsMax <== MAX_FEE_BPS();
    component bpsMaxB = Num2Bits(14);
    bpsMaxB.in <== bpsMax;
    component bpsLe = LessEqThan(14);
    bpsLe.in[0] <== fee_bps;
    bpsLe.in[1] <== bpsMax;
    bpsLe.out === 1;

    component z = IsZero();
    z.in <== fee_bps;
    signal live <== on * (1 - z.out);
    live * (fee_max - fee_min) === 0;
    fee <== live * fee_min;

    signal feeScaled <== fee * 10000;
    signal rateCap <== base * bpsMax;
    component feeScaledR = Num2Bits(78);
    feeScaledR.in <== feeScaled;
    component rateCapR = Num2Bits(78);
    rateCapR.in <== rateCap;
    component feeCap = LessEqThan(78);
    feeCap.in[0] <== feeScaled;
    feeCap.in[1] <== rateCap;
    feeCap.out === 1;

    component ecdh = EcdhBlind();
    ecdh.e <== eph;
    ecdh.pubX <== tX;
    ecdh.pubY <== tY;
    ephX <== ecdh.Ex;
    ephY <== ecdh.Ey;

    component rFee = Poseidon(2);
    rFee.inputs[0] <== DOM_FBLIND();
    rFee.inputs[1] <== ecdh.Sx;

    component note = Poseidon(3);
    note.inputs[0] <== fee;
    note.inputs[1] <== fee_pk;
    note.inputs[2] <== rFee.out;
    fee_note <== note.out;

    component ctBlind = Poseidon(3);
    ctBlind.inputs[0] <== DOM_FBLIND();
    ctBlind.inputs[1] <== ecdh.Sx;
    ctBlind.inputs[2] <== 1;
    fee_ct <== fee + ctBlind.out;

    component commit = Poseidon(9);
    commit.inputs[0] <== DOM_FEE();
    commit.inputs[1] <== fee_bps;
    commit.inputs[2] <== fee_min;
    commit.inputs[3] <== fee_max;
    commit.inputs[4] <== fee_pk;
    commit.inputs[5] <== tX;
    commit.inputs[6] <== tY;
    commit.inputs[7] <== fee_salt;
    commit.inputs[8] <== cfg_version;
    commit.out === fee_commit;
}
