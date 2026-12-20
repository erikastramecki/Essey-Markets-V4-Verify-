pragma circom 2.1.6;

include "../lib/joinsplit.circom";
include "../lib/note.circom";
include "../lib/lock.circom";
include "../lib/range.circom";
include "../lib/fee_lane.circom";
include "../lib/subgroup.circom";
include "../lib/domains.circom";
include "circomlib/circuits/babyjub.circom";
include "circomlib/circuits/comparators.circom";
include "circomlib/circuits/poseidon.circom";

// A1 LoanOffer, kind 12 (A §6.3). Public (7): lock, change, fee_note, hCtx, root, n0, n1.
// hCtx = Poseidon10(DOM_A1, reqCommit, lockField, offerCommit, fee_commit, ephX, ephY, fee_ct, extHash, relayer_fee)
// A §6.3 Poseidon8, plus fee_ct after ephY (E-22), plus relayer_fee last (burst-night ruling 2):
// Move rebuilds hCtx from the relayer fee it pays out. lockField = Poseidon3(DOM_ROUND, loanKey, round) (E-2).
// Lock4 ranges principal and Note ranges cAmt to u64. The lock nullifier N stays private until settle or reclaim.
template LoanOffer(levels) {
    signal input root;
    signal input n0;
    signal input n1;
    signal input inAmount[2];
    signal input inPrivateKey[2];
    signal input inBlinding[2];
    signal input inPathIndices[2];
    signal input inPathElements[2][levels];

    signal input principal;
    signal input max_rate_bps;
    signal input term_ms;
    signal input borrowerPk;
    signal input collNote0;
    signal input salt_req;
    signal input loanKey;
    signal input round;

    signal input rate_bps;
    signal input salt;
    signal input lenderPk;
    signal input encX;
    signal input encY;
    signal input ns;
    signal input b;

    signal input cAmt;
    signal input cPk;
    signal input cBlind;
    signal input relayer_fee;
    signal input extHash;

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

    signal output lock;
    signal output change;
    signal output fee_note;
    signal output hCtx;

    component js = JoinSplit2(levels);
    js.root <== root;
    js.nullifier[0] <== n0;
    js.nullifier[1] <== n1;
    for (var i = 0; i < 2; i++) {
        js.inAmount[i] <== inAmount[i];
        js.inPrivateKey[i] <== inPrivateKey[i];
        js.inBlinding[i] <== inBlinding[i];
        js.inPathIndices[i] <== inPathIndices[i];
        for (var j = 0; j < levels; j++) js.inPathElements[i][j] <== inPathElements[i][j];
    }

    component req = Poseidon(6);
    req.inputs[0] <== principal;
    req.inputs[1] <== max_rate_bps;
    req.inputs[2] <== term_ms;
    req.inputs[3] <== borrowerPk;
    req.inputs[4] <== collNote0;
    req.inputs[5] <== salt_req;

    component rateR = Num2Bits(14);
    rateR.in <== rate_bps;
    component maxR = Num2Bits(14);
    maxR.in <== max_rate_bps;
    component le = LessEqThan(14);
    le.in[0] <== rate_bps;
    le.in[1] <== max_rate_bps;
    le.out === 1;

    component nz = IsZero();
    nz.in <== principal;
    nz.out === 0;

    component on = BabyCheck();
    on.x <== encX;
    on.y <== encY;
    component id = NotIdentity();
    id.x <== encX;
    id.y <== encY;

    // Same gate as lib/ecdh_blind.circom:52-67, which settle, repay and refi run on this key:
    // a low-order or mixed-order enc key accepted here would leave the round unsettleable.
    signal encPrimeX <-- mulByInv8Coord(encX, encY, 0);
    signal encPrimeY <-- mulByInv8Coord(encX, encY, 1);
    component onPrime = BabyCheck();
    onPrime.x <== encPrimeX;
    onPrime.y <== encPrimeY;
    component d1 = BabyDbl();
    d1.x <== encPrimeX;
    d1.y <== encPrimeY;
    component d2 = BabyDbl();
    d2.x <== d1.xout;
    d2.y <== d1.yout;
    component d3 = BabyDbl();
    d3.x <== d2.xout;
    d3.y <== d2.yout;
    d3.xout === encX;
    d3.yout === encY;

    component encH = Poseidon(2);
    encH.inputs[0] <== encX;
    encH.inputs[1] <== encY;

    component offer = Poseidon(5);
    offer.inputs[0] <== DOM_OFFER();
    offer.inputs[1] <== rate_bps;
    offer.inputs[2] <== salt;
    offer.inputs[3] <== lenderPk;
    offer.inputs[4] <== encH.out;

    component lf = Poseidon(3);
    lf.inputs[0] <== DOM_ROUND();
    lf.inputs[1] <== loanKey;
    lf.inputs[2] <== round;

    component L = Lock4();
    L.field <== lf.out;
    L.ownerPk <== lenderPk;
    L.ns <== ns;
    L.amount <== principal;
    L.b <== b;
    lock <== L.lock;

    component ch = Note();
    ch.amount <== cAmt;
    ch.pk <== cPk;
    ch.blinding <== cBlind;
    change <== ch.out;

    component rf = U64();
    rf.in <== relayer_fee;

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
    fee_note <== lane.fee_note;

    js.sumIns === principal + cAmt + lane.fee + relayer_fee;

    component hc = Poseidon(10);
    hc.inputs[0] <== DOM_A1();
    hc.inputs[1] <== req.out;
    hc.inputs[2] <== lf.out;
    hc.inputs[3] <== offer.out;
    hc.inputs[4] <== fee_commit;
    hc.inputs[5] <== lane.ephX;
    hc.inputs[6] <== lane.ephY;
    hc.inputs[7] <== lane.fee_ct;
    hc.inputs[8] <== extHash;
    hc.inputs[9] <== relayer_fee;
    hCtx <== hc.out;
}

component main {public [root, n0, n1]} = LoanOffer(20);
