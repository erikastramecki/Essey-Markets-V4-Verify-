pragma circom 2.1.6;
include "circomlib/circuits/bitify.circom";
include "circomlib/circuits/comparators.circom";
include "circomlib/circuits/poseidon.circom";
include "../../v3/lib/divrem.circom";
include "../../v3/lib/domains.circom";

template FeeLaneCut() {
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

    // base < 2^64 and fee_bps <= 1000, so base*bps < 2^74.
    // DivRem(64) then has bits(q)+bits(den) = 64+14 <= 252 (den is 10000).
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

    signal prod <== base * fee_bps;
    component div = DivRem(64);
    div.num <== prod;
    div.den <== 10000;
    div.q <== q;
    div.r <== r;

    component qR = Num2Bits(64);
    qR.in <== q;
    component maxLtBase = LessThan(64);
    maxLtBase.in[0] <== fee_max;
    maxLtBase.in[1] <== base;
    signal cap <== maxLtBase.out * (fee_max - base) + base;
    component capR = Num2Bits(64);
    capR.in <== cap;

    component minLtCap = LessThan(64);
    minLtCap.in[0] <== fee_min;
    minLtCap.in[1] <== cap;
    signal lo <== minLtCap.out * (fee_min - cap) + cap;
    component loR = Num2Bits(64);
    loR.in <== lo;

    component qLtLo = LessThan(64);
    qLtLo.in[0] <== q;
    qLtLo.in[1] <== lo;
    component capLtQ = LessThan(64);
    capLtQ.in[0] <== cap;
    capLtQ.in[1] <== q;
    signal useLo <== qLtLo.out;
    signal useHi <== (1 - qLtLo.out) * capLtQ.out;
    signal useQ <== (1 - qLtLo.out) * (1 - capLtQ.out);
    signal useLoTimes <== useLo * lo;
    signal useHiTimes <== useHi * cap;
    signal useQTimes <== useQ * q;
    signal clamped <== useLoTimes + useHiTimes + useQTimes;

    component z = IsZero();
    z.in <== fee_bps;
    fee <== (1 - z.out) * clamped;

    component feeR = Num2Bits(64);
    feeR.in <== fee;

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

    signal input cutEx;
    signal input cutEy;
    signal input cutSx;
    ephX <== cutEx;
    ephY <== cutEy;

    component rFee = Poseidon(2);
    rFee.inputs[0] <== DOM_FBLIND();
    rFee.inputs[1] <== cutSx;

    component note = Poseidon(3);
    note.inputs[0] <== fee;
    note.inputs[1] <== fee_pk;
    note.inputs[2] <== rFee.out;
    fee_note <== note.out;

    component ctBlind = Poseidon(3);
    ctBlind.inputs[0] <== DOM_FBLIND();
    ctBlind.inputs[1] <== cutSx;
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

component main = FeeLaneCut();
