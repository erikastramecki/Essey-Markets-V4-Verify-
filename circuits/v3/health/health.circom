pragma circom 2.1.6;

include "../lib/domains.circom";
include "../lib/ecdh_blind.circom";
include "../lib/fee_lane.circom";
include "../lib/lock.circom";
include "../lib/note.circom";
include "../lib/pad.circom";
include "../lib/terms2.circom";
include "../lib/value.circom";
include "circomlib/circuits/bitify.circom";
include "circomlib/circuits/comparators.circom";
include "circomlib/circuits/poseidon.circom";

function GRACE_S() {
    return 300;
}

function HEALTH_VERSION() {
    return 2;
}

function BASE8_X() {
    return 5299619240641551281634865583518297030282874472190772894086521144482721001553;
}

function BASE8_Y() {
    return 16950150798460657717958625567821834550301663161624707787222815936182638968203;
}

// in <= 10000. The lib Bps caps at MAX_FEE_BPS (1000), which is the fee rate only.
template Bps10k() {
    signal input in;

    component b = Num2Bits(14);
    b.in <== in;
    signal cap <== 10000;
    component capB = Num2Bits(14);
    capB.in <== cap;
    component le = LessEqThan(14);
    le.in[0] <== in;
    le.in[1] <== cap;
    le.out === 1;
}

// bD(i) = Poseidon4(DOM_BLIND, collBlind, i, nonce), master §2.1.
template OutBlind(i) {
    signal input collBlind;
    signal input nonce;
    signal output out;

    component h = Poseidon(4);
    h.inputs[0] <== DOM_BLIND();
    h.inputs[1] <== collBlind;
    h.inputs[2] <== i;
    h.inputs[3] <== nonce;
    out <== h.out;
}

// early = time_s < maturity_s + GRACE_S, past = time_s > maturity_s + GRACE_S.
// time_s and maturity_s are u64, so the deadline is < 2^65.
template Deadline() {
    signal input time_s;
    signal input maturity_s;
    signal output early;
    signal output past;

    component tB = Num2Bits(64);
    tB.in <== time_s;
    component mB = Num2Bits(64);
    mB.in <== maturity_s;
    signal deadline <== maturity_s + GRACE_S();
    component dB = Num2Bits(65);
    dB.in <== deadline;
    component t65 = Num2Bits(65);
    t65.in <== time_s;

    component lt = LessThan(65);
    lt.in[0] <== time_s;
    lt.in[1] <== deadline;
    early <== lt.out;
    component gt = LessThan(65);
    gt.in[0] <== deadline;
    gt.in[1] <== time_s;
    past <== gt.out;
}

// ok = (a + b <= cap) for three 14-bit rates. E-23.
template RateSumLe() {
    signal input a;
    signal input b;
    signal input cap;
    signal output ok;

    component aB = Num2Bits(14);
    aB.in <== a;
    component bB = Num2Bits(14);
    bB.in <== b;
    signal sum <== a + b;
    component sumB = Num2Bits(15);
    sumB.in <== sum;
    component capB = Num2Bits(15);
    capB.in <== cap;
    component le = LessEqThan(15);
    le.in[0] <== sum;
    le.in[1] <== cap;
    ok <== le.out;
}

// Health, kind 20. Modes: OPEN 1, HEARTBEAT 2, TOPUP 3, LIQUIDATE 4, DEFAULT 5, RELEASE 6, FAULT 7.
// Public (3), Z1 freeze §3.4:
//   hS = Poseidon9(mode, loan_key, collIn, commitIn, addCommit, fee_commit, cfg_version, extHash, hP)
//   hP = Poseidon8(c_dec, l_dec, ltv_bps, liq_bps, bonus_bps, keeper_bps, time_s, nonce)
//   hA = Poseidon8(p_spot, p_ema, expo, out0, out1, out2, fee_note, HEALTH_VERSION)
//   hD = Poseidon8(ephX, ephY, fee_ct, lEx, lEy, lCt, nDummy0, nDummy1)
// Z1 scope D7: the fee base is 0 in every mode, so seizures pay no protocol fee; the keeper share is unchanged.
// Outputs sum to collAmt + s3*addAmt in modes 2..7 by construction: out0 + out1 + out2 + fee
// is that sum identically, and each term is a u64, so no term is negative.
// Outside a seizure out1 and out2 are zero notes under prover-drawn pad keys (padPk1, keeperPk): no constant leaf.
// OPEN's out0 is Poseidon3(0, 0, 0) and is never inserted.
template Health() {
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
    signal input hRest;

    signal input max_rate_bps;
    signal input term_ms;
    signal input salt_req;

    signal input addAmt;
    signal input addBlind;
    signal input addCommit;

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
    signal input padPk1;
    signal input padBlind1;
    signal input dummySeed0;
    signal input dummySeed1;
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

    component is[7];
    for (var i = 0; i < 7; i++) {
        is[i] = IsEqual();
        is[i].in[0] <== mode;
        is[i].in[1] <== i + 1;
    }
    signal s1 <== is[0].out;
    signal s2 <== is[1].out;
    signal s3 <== is[2].out;
    signal s4 <== is[3].out;
    signal s5 <== is[4].out;
    signal s6 <== is[5].out;
    signal s7 <== is[6].out;
    s1 + s2 + s3 + s4 + s5 + s6 + s7 === 1;
    signal priced <== s4 + s5;
    signal seizing <== s4 + s5 + s7;
    signal keeping <== s2 + s3 + s6;

    component ltvR = Bps10k();
    ltvR.in <== ltv_bps;
    component liqR = Bps10k();
    liqR.in <== liq_bps;
    component bonusR = Bps10k();
    bonusR.in <== bonus_bps;
    component keeperR = Bps10k();
    keeperR.in <== keeper_bps;
    component principalR = Range(64);
    principalR.in <== principal;
    component owedR = Range(64);
    owedR.in <== owed;
    component nonceR = Range(64);
    nonceR.in <== nonce;

    component coll = CollLockNote();
    coll.collAmt <== collAmt;
    coll.loanKey <== loanKey;
    coll.borrowerPk <== borrowerPk;
    coll.collBlind <== collBlind;

    // Z1 D18: seizures read only the outer fields; TOPUP, the one mode that uses the lender point, opens hRest.
    component terms = TermsOuter();
    terms.owed <== owed;
    terms.maturity_s <== maturity_s;
    terms.borrowerPk <== borrowerPk;
    terms.lenderPk <== lenderPk;
    terms.hRest <== hRest;
    component rest = TermsRest();
    rest.principal <== principal;
    rest.rate_bps <== rate_bps;
    rest.encX <== lenderEncX;
    rest.encY <== lenderEncY;
    rest.salt_t <== salt_t;
    s3 * (hRest - rest.out) === 0;
    component req = Poseidon(6);
    req.inputs[0] <== principal;
    req.inputs[1] <== max_rate_bps;
    req.inputs[2] <== term_ms;
    req.inputs[3] <== borrowerPk;
    req.inputs[4] <== coll.note;
    req.inputs[5] <== salt_req;
    signal commitIn <== s1 * (req.out - terms.out) + terms.out;

    // Baby Jubjub: 168700 x^2 + y^2 = 1 + 168696 x^2 y^2. Only TOPUP delivers to the point.
    signal encX2 <== lenderEncX * lenderEncX;
    signal encY2 <== lenderEncY * lenderEncY;
    signal encXY <== encX2 * encY2;
    s3 * (168700 * encX2 + encY2 - 1 - 168696 * encXY) === 0;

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

    // OPEN compares principal against the LTV line, every other mode owed against the liquidation line.
    signal lineDebt <== s1 * (principal - owed) + owed;
    signal lineBps <== s1 * (ltv_bps - liq_bps) + liq_bps;
    component overS = OverLine();
    overS.v <== spot.v;
    overS.owed <== lineDebt;
    overS.liq_bps <== lineBps;
    component overE = OverLine();
    overE.v <== ema.v;
    overE.owed <== owed;
    overE.liq_bps <== liq_bps;
    (s1 + s2) * overS.over === 0;
    s4 * (1 - overS.over) === 0;
    s4 * (1 - overE.over) === 0;

    component noPrincipal = IsZero();
    noPrincipal.in <== principal;
    s1 * noPrincipal.out === 0;

    component due = Deadline();
    due.time_s <== time_s;
    due.maturity_s <== maturity_s;
    s2 * due.past === 0;
    s5 * due.early === 0;

    component rates = RateSumLe();
    rates.a <== fee_bps;
    rates.b <== keeper_bps;
    rates.cap <== bonus_bps;
    seizing * (1 - rates.ok) === 0;

    // The seize chain runs on (0, price 1) outside LIQUIDATE and DEFAULT. CollFor has no
    // witness at price 0, and RELEASE and FAULT do not bind a live price.
    signal debt <== priced * owed;
    signal prodT <== debt * (10000 + bonus_bps);
    component divT = DivRem(80);
    divT.num <== prodT;
    divT.den <== 10000;
    divT.q <== q_target;
    divT.r <== r_target;
    signal seizePrice <== priced * (p_spot - 1) + 1;
    component collFor = CollFor();
    collFor.value <== q_target;
    collFor.price <== seizePrice;
    collFor.c_dec <== c_dec;
    collFor.l_dec <== l_dec;
    collFor.expo <== expo;
    collFor.q <== q_seize;
    collFor.r <== r_seize;
    component capped = Min184();
    capped.a <== collFor.out;
    capped.b <== collAmt;
    signal seizePriced <== priced * capped.out;
    signal seizeFault <== s7 * collAmt;
    signal seize <== seizePriced + seizeFault;

    component lane = FeeLane();
    lane.base <== 0;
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

    signal prodK <== seize * keeper_bps;
    component divK = DivRem(64);
    divK.num <== prodK;
    divK.den <== 10000;
    divK.q <== q_kf;
    divK.r <== r_kf;

    component add = Note();
    add.amount <== addAmt;
    add.pk <== coll.lockPk;
    add.blinding <== addBlind;
    s3 * (addCommit - add.out) === 0;

    signal added <== s3 * addAmt;
    signal avail <== collAmt + added;
    signal kept <== keeping * avail;
    signal seizable <== seizing * avail;

    component blind0 = OutBlind(0);
    blind0.collBlind <== collBlind;
    blind0.nonce <== nonce;
    component blind1 = OutBlind(1);
    blind1.collBlind <== collBlind;
    blind1.nonce <== nonce;

    signal relockPk <== (s2 + s3) * coll.lockPk;
    signal releasePk <== s6 * borrowerPk;
    signal seizePk <== seizing * lenderPk;
    signal out0Amt <== kept + seize - lane.fee - q_kf;
    component out0 = Note();
    out0.amount <== out0Amt;
    out0.pk <== relockPk + releasePk + seizePk;
    out0.blinding <== (1 - s1) * blind0.out;
    component out1 = Note();
    out1.amount <== seizable - seize;
    out1.pk <== seizing * (borrowerPk - padPk1) + padPk1;
    out1.blinding <== seizing * (blind1.out - padBlind1) + padBlind1;
    component out2 = Note();
    out2.amount <== q_kf;
    out2.pk <== keeperPk;
    out2.blinding <== keeperBlind;

    // Only TOPUP delivers to the lender. Elsewhere the scalar multiplication runs on
    // Base8 so it always has a witness, and the rows are the identity (0, 1) and 0.
    component lnd = EcdhBlind();
    lnd.e <== eL;
    lnd.pubX <== s3 * (lenderEncX - BASE8_X()) + BASE8_X();
    lnd.pubY <== s3 * (lenderEncY - BASE8_Y()) + BASE8_Y();
    component lMask = Poseidon(2);
    lMask.inputs[0] <== lnd.Sx;
    lMask.inputs[1] <== 2;
    signal lEx <== s3 * lnd.Ex;
    signal lEy <== s3 * (lnd.Ey - 1) + 1;
    signal lCt <== s3 * (out0Amt + lMask.out);

    component hp = Poseidon(8);
    hp.inputs[0] <== c_dec;
    hp.inputs[1] <== l_dec;
    hp.inputs[2] <== ltv_bps;
    hp.inputs[3] <== liq_bps;
    hp.inputs[4] <== bonus_bps;
    hp.inputs[5] <== keeper_bps;
    hp.inputs[6] <== time_s;
    hp.inputs[7] <== nonce;
    component hs = Poseidon(9);
    hs.inputs[0] <== mode;
    hs.inputs[1] <== loanKey;
    hs.inputs[2] <== coll.note;
    hs.inputs[3] <== commitIn;
    hs.inputs[4] <== addCommit;
    hs.inputs[5] <== fee_commit;
    hs.inputs[6] <== cfg_version;
    hs.inputs[7] <== extHash;
    hs.inputs[8] <== hp.out;
    hS <== hs.out;

    component ha = Poseidon(8);
    ha.inputs[0] <== p_spot;
    ha.inputs[1] <== p_ema;
    ha.inputs[2] <== expo;
    ha.inputs[3] <== out0.out;
    ha.inputs[4] <== out1.out;
    ha.inputs[5] <== out2.out;
    ha.inputs[6] <== lane.fee_note;
    ha.inputs[7] <== HEALTH_VERSION();
    hA <== ha.out;

    component dummy0 = DummyNull();
    dummy0.seed <== dummySeed0;
    component dummy1 = DummyNull();
    dummy1.seed <== dummySeed1;
    component hd = Poseidon(8);
    hd.inputs[0] <== lane.ephX;
    hd.inputs[1] <== lane.ephY;
    hd.inputs[2] <== lane.fee_ct;
    hd.inputs[3] <== lEx;
    hd.inputs[4] <== lEy;
    hd.inputs[5] <== lCt;
    hd.inputs[6] <== dummy0.out;
    hd.inputs[7] <== dummy1.out;
    hD <== hd.out;
}

component main = Health();
