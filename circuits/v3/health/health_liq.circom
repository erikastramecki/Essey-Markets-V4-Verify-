pragma circom 2.1.6;

include "../lib/ecdh_blind.circom";
include "../lib/fee_lane.circom";
include "../lib/lock.circom";
include "../lib/note.circom";
include "../lib/value.circom";
include "circomlib/circuits/comparators.circom";
include "circomlib/circuits/poseidon.circom";

// Health LIQ skeleton (mode 4). Public (3): hS, hA, hD per E-24.
// One fee_lane (base = seize) and one lender EcdhBlind. The lender point is folded
// into hD on this skeleton so the scalar multiplication cannot be optimized out:
// a 7-mode circuit pays for that multiplication on every mode. LIQ's published
// identity-mux (lEx = 0, lEy = 1, lCt = 0) is not constant-folded here.
// Insert fee is 0 (E-25). Output blinds use DOM_BLIND (E-1 / master §2.1).
template HealthLiq() {
    signal input mode;
    signal input loanKey;
    signal input collAmt;
    signal input collBlind;
    signal input borrowerPk;
    signal input principal;
    signal input rate_bps;
    signal input owed;
    signal input maturity_s;
    signal input lenderPk;
    signal input lenderEncX;
    signal input lenderEncY;
    signal input salt_t;
    signal input c_dec;
    signal input l_dec;
    signal input expo;
    signal input ltv_bps;
    signal input liq_bps;
    signal input bonus_bps;
    signal input keeper_bps;
    signal input p_spot;
    signal input p_ema;
    signal input time_s;
    signal input nonce;
    signal input keeperPk;
    signal input keeperBlind;
    signal input extHash;
    signal input eL;
    signal input q_spot;
    signal input r_spot;
    signal input q_ema;
    signal input r_ema;
    signal input q_target;
    signal input r_target;
    signal input q_seize;
    signal input r_seize;
    signal input q_kf;
    signal input r_kf;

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

    signal output hS;
    signal output hA;
    signal output hD;

    mode === 4;

    component coll = CollLockNote();
    coll.collAmt <== collAmt;
    coll.loanKey <== loanKey;
    coll.borrowerPk <== borrowerPk;
    coll.collBlind <== collBlind;

    component encH = Poseidon(2);
    encH.inputs[0] <== lenderEncX;
    encH.inputs[1] <== lenderEncY;
    component terms = Poseidon(8);
    terms.inputs[0] <== principal;
    terms.inputs[1] <== rate_bps;
    terms.inputs[2] <== owed;
    terms.inputs[3] <== maturity_s;
    terms.inputs[4] <== borrowerPk;
    terms.inputs[5] <== lenderPk;
    terms.inputs[6] <== encH.out;
    terms.inputs[7] <== salt_t;

    component bpsL = Num2Bits(14);
    bpsL.in <== liq_bps;
    component bpsB = Num2Bits(14);
    bpsB.in <== bonus_bps;
    component bpsK = Num2Bits(14);
    bpsK.in <== keeper_bps;
    component bpsT = Num2Bits(14);
    bpsT.in <== ltv_bps;
    component feeB = Num2Bits(14);
    feeB.in <== fee_bps;
    signal bpsCap <== 10000;
    component bpsCapB = Num2Bits(14);
    bpsCapB.in <== bpsCap;
    component leL = LessEqThan(14);
    leL.in[0] <== liq_bps;
    leL.in[1] <== bpsCap;
    leL.out === 1;
    component leB = LessEqThan(14);
    leB.in[0] <== bonus_bps;
    leB.in[1] <== bpsCap;
    leB.out === 1;
    component leK = LessEqThan(14);
    leK.in[0] <== keeper_bps;
    leK.in[1] <== bpsCap;
    leK.out === 1;
    signal sumB <== fee_bps + keeper_bps;
    component sumBbits = Num2Bits(15);
    sumBbits.in <== sumB;
    component bonus15 = Num2Bits(15);
    bonus15.in <== bonus_bps;
    component leSum = LessEqThan(15);
    leSum.in[0] <== sumB;
    leSum.in[1] <== bonus_bps;
    leSum.out === 1;

    component spot = ValueAt();
    spot.amount <== collAmt;
    spot.price <== p_spot;
    spot.c_dec <== c_dec;
    spot.l_dec <== l_dec;
    spot.expo <== expo;
    spot.q <== q_spot;
    spot.r <== r_spot;
    component ema = ValueAt();
    ema.amount <== collAmt;
    ema.price <== p_ema;
    ema.c_dec <== c_dec;
    ema.l_dec <== l_dec;
    ema.expo <== expo;
    ema.q <== q_ema;
    ema.r <== r_ema;
    component overS = OverLine();
    overS.v <== spot.v;
    overS.owed <== owed;
    overS.liq_bps <== liq_bps;
    overS.over === 1;
    component overE = OverLine();
    overE.v <== ema.v;
    overE.owed <== owed;
    overE.liq_bps <== liq_bps;
    overE.over === 1;

    component owedR = Range(64);
    owedR.in <== owed;
    signal bonusPlus <== 10000 + bonus_bps;
    signal prodT <== owed * bonusPlus;
    component divT = DivRem(80);
    divT.num <== prodT;
    divT.den <== 10000;
    divT.q <== q_target;
    divT.r <== r_target;
    component targetR = Range(64);
    targetR.in <== q_target;

    component collFor = CollFor();
    collFor.value <== q_target;
    collFor.price <== p_spot;
    collFor.c_dec <== c_dec;
    collFor.l_dec <== l_dec;
    collFor.expo <== expo;
    collFor.q <== q_seize;
    collFor.r <== r_seize;

    // 184-bit minimum. collFor.out is not forced under 2^64: a crash quotient
    // is wider than 64 bits, and 18-decimal collateral can reach about 2^184.
    component seized = Min184();
    seized.a <== collFor.out;
    seized.b <== collAmt;

    base === seized.out;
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

    signal prodK <== seized.out * keeper_bps;
    component divK = DivRem(64);
    divK.num <== prodK;
    divK.den <== 10000;
    divK.q <== q_kf;
    divK.r <== r_kf;

    signal lenderAmt <== seized.out - lane.fee - q_kf;
    component lR = Range(64);
    lR.in <== lenderAmt;
    signal surplus <== collAmt - seized.out;
    component sR = Range(64);
    sR.in <== surplus;
    lenderAmt + surplus + q_kf + lane.fee === collAmt;

    component b0 = Poseidon(4);
    b0.inputs[0] <== DOM_BLIND();
    b0.inputs[1] <== collBlind;
    b0.inputs[2] <== 0;
    b0.inputs[3] <== nonce;
    component b1 = Poseidon(4);
    b1.inputs[0] <== DOM_BLIND();
    b1.inputs[1] <== collBlind;
    b1.inputs[2] <== 1;
    b1.inputs[3] <== nonce;
    component n0 = Note();
    n0.amount <== lenderAmt;
    n0.pk <== lenderPk;
    n0.blinding <== b0.out;
    component n1 = Note();
    n1.amount <== surplus;
    n1.pk <== borrowerPk;
    n1.blinding <== b1.out;
    component n2 = Note();
    n2.amount <== q_kf;
    n2.pk <== keeperPk;
    n2.blinding <== keeperBlind;

    component lnd = EcdhBlind();
    lnd.e <== eL;
    lnd.pubX <== lenderEncX;
    lnd.pubY <== lenderEncY;
    component lB = Poseidon(2);
    lB.inputs[0] <== lnd.Sx;
    lB.inputs[1] <== 2;
    signal lCt <== collAmt + lB.out;

    component timeR = Range(64);
    timeR.in <== time_s;
    component nonceR = Range(64);
    nonceR.in <== nonce;

    component hs = Poseidon(16);
    hs.inputs[0] <== mode;
    hs.inputs[1] <== loanKey;
    hs.inputs[2] <== coll.note;
    hs.inputs[3] <== terms.out;
    hs.inputs[4] <== 0;
    hs.inputs[5] <== c_dec;
    hs.inputs[6] <== l_dec;
    hs.inputs[7] <== ltv_bps;
    hs.inputs[8] <== liq_bps;
    hs.inputs[9] <== bonus_bps;
    hs.inputs[10] <== fee_commit;
    hs.inputs[11] <== keeper_bps;
    hs.inputs[12] <== cfg_version;
    hs.inputs[13] <== extHash;
    hs.inputs[14] <== time_s;
    hs.inputs[15] <== nonce;
    hS <== hs.out;

    component ha = Poseidon(8);
    ha.inputs[0] <== p_spot;
    ha.inputs[1] <== p_ema;
    ha.inputs[2] <== expo;
    ha.inputs[3] <== n0.out;
    ha.inputs[4] <== n1.out;
    ha.inputs[5] <== n2.out;
    ha.inputs[6] <== lane.fee_note;
    ha.inputs[7] <== 1;
    hA <== ha.out;

    component hd = Poseidon(8);
    hd.inputs[0] <== lane.ephX;
    hd.inputs[1] <== lane.ephY;
    hd.inputs[2] <== lane.fee_ct;
    hd.inputs[3] <== lnd.Ex;
    hd.inputs[4] <== lnd.Ey;
    hd.inputs[5] <== lCt;
    hd.inputs[6] <== 0;
    hd.inputs[7] <== 0;
    hD <== hd.out;
}

component main = HealthLiq();
