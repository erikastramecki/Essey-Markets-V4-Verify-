pragma circom 2.1.6;

include "circomlib/circuits/bitify.circom";
include "circomlib/circuits/comparators.circom";
include "circomlib/circuits/poseidon.circom";
include "divrem.circom";
include "ecdh_blind.circom";
include "domains.circom";

// Production fee_lane. Binding text is master §2.5 (E-7, E-21, E-22), which overrides
// D §3.2 (Poseidon6, no treasury point, deterministic blind) and C §6.2 FeeOut (flat fee).
// fee = bps==0 ? 0 : clamp(q, min(fee_min, cap), cap), cap = min(fee_max, base), q = floor(base*bps/10^4)
// When fee_min > cap the lower clamp is cap, so the fee never exceeds the base (§2.5, A §5.1).
// Hard rate cap, no flat-fee exception: fee * 10000 <= base * MAX_FEE_BPS.
// fee < 2^64 and 10000 < 2^14, so the left side is < 2^78 (64+14 = 78 <= 252).
// base < 2^64 and MAX_FEE_BPS = 1000 < 2^10, so the right side is < 2^74 (64+10 = 74 <= 252).
// Both products are Num2Bits(78). LessEqThan(78) adds 1 to the right side, and 2^74 + 1 < 2^78.
// fee_note = Poseidon3(fee, fee_pk, Poseidon2(DOM_FBLIND, S.x))
// fee_ct = fee + Poseidon3(DOM_FBLIND, S.x, 1)   // field addition
// fee_commit = Poseidon9(DOM_FEE, fee_bps, fee_min, fee_max, fee_pk, tX, tY, fee_salt, cfg_version)
// design decision Nov 10: fee_bps <= MAX_FEE_BPS (1000), not 10000.
// The divisor below stays 10000, the basis-point scale.
// base*bps fits in the field: base < 2^64 and bps <= 1000, so the product is < 2^74.
template FeeLane() {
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
