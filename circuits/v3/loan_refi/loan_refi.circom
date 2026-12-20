pragma circom 2.1.6;

include "../lib/ecdh_blind.circom";
include "../lib/fee_flat.circom";
include "../lib/interest.circom";
include "../lib/lock.circom";
include "../lib/merkle.circom";
include "../lib/note.circom";
include "../lib/pad.circom";
include "../lib/terms2.circom";
include "../lib/value.circom";
include "circomlib/circuits/comparators.circom";
include "circomlib/circuits/poseidon.circom";

// Z1 LoanRefiSettle, kind 15 (Z1-INTERFACE-FREEZE.md §3.2). Public (7): rootOut, nLock, nDummy, hCtx, hOut,
// hDel, hOld. The round-r offer is a Lock5 leaf of the pool tree, opened at the posted rate max_rate_bps.
// It pays owedOld to the old lender, the fee, and the rest to the borrower; that funds no relayer fee,
// so relayer_fee is forced to 0. Move checks pClaim against the reading and folds priceDigest into hOld.
template LoanRefi() {
    signal input round;
    signal input principal;
    signal input max_rate_bps;
    signal input term_ms;
    signal input borrowerPk;
    signal input collAmt;
    signal input collBlind;
    signal input salt_req;
    signal input loanKey;

    signal input lenderPk;
    signal input ns;
    signal input b;
    signal input unlock_s;
    signal input encX;
    signal input encY;
    signal input lockIndex;
    signal input lockPath[20];
    signal input root;

    signal input pkB;
    signal input blindB;
    signal input e;
    signal input now_s;
    signal input q_term;
    signal input r_term;
    signal input q_intr;
    signal input r_intr;
    signal input extHash;
    signal input relayer_fee;

    signal input principalOld;
    signal input rateOld;
    signal input owedOld;
    signal input maturityOld;
    signal input lenderPkOld;
    signal input encXOld;
    signal input encYOld;
    signal input saltOld;
    signal input eP;
    signal input pClaim;
    signal input expo;
    signal input c_dec;
    signal input l_dec;
    signal input ltv_bps;
    signal input q_v;
    signal input r_v;
    signal input padPk;
    signal input padBlind;
    signal input dummySeed;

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

    signal output rootOut;
    signal output nLock;
    signal output nDummy;
    signal output hCtx;
    signal output hOut;
    signal output hDel;
    signal output hOld;

    rootOut <== root;

    component roundZ = IsZero();
    roundZ.in <== round;
    roundZ.out === 0;

    component lf = Poseidon(3);
    lf.inputs[0] <== DOM_ROUND();
    lf.inputs[1] <== loanKey;
    lf.inputs[2] <== round;

    component lock = Lock5();
    lock.field <== lf.out;
    lock.ownerPk <== lenderPk;
    lock.ns <== ns;
    lock.amount <== principal;
    lock.b <== b;
    lock.unlock_s <== unlock_s;

    // Ruling R5: the lender's enc point is inside the lock leaf, so a settle cannot deliver to another point.
    component encH = Poseidon(2);
    encH.inputs[0] <== encX;
    encH.inputs[1] <== encY;
    component blindH = Poseidon(3);
    blindH.inputs[0] <== DOM_LOCKB();
    blindH.inputs[1] <== ns;
    blindH.inputs[2] <== encH.out;
    b === blindH.out;

    component tree = MerkleProof(20);
    tree.leaf <== lock.lock;
    for (var i = 0; i < 20; i++) {
        tree.pathElements[i] <== lockPath[i];
    }
    tree.pathIndices <== lockIndex;
    tree.root === root;
    nLock <== lock.N;

    component coll = CollLockNote();
    coll.collAmt <== collAmt;
    coll.loanKey <== loanKey;
    coll.borrowerPk <== borrowerPk;
    coll.collBlind <== collBlind;

    component req = Poseidon(6);
    req.inputs[0] <== principal;
    req.inputs[1] <== max_rate_bps;
    req.inputs[2] <== term_ms;
    req.inputs[3] <== borrowerPk;
    req.inputs[4] <== coll.note;
    req.inputs[5] <== salt_req;

    component intr = Interest();
    intr.principal <== principal;
    intr.rate_bps <== max_rate_bps;
    intr.term_ms <== term_ms;
    intr.q_term <== q_term;
    intr.r_term <== r_term;
    intr.q_intr <== q_intr;
    intr.r_intr <== r_intr;

    component nowR = Range(64);
    nowR.in <== now_s;
    signal maturity <== now_s + intr.term_s;
    component matR = Range(64);
    matR.in <== maturity;

    component saltT = Poseidon(3);
    saltT.inputs[0] <== DOM_TSALT();
    saltT.inputs[1] <== lf.out;
    saltT.inputs[2] <== ns;
    component terms = Terms2();
    terms.owed <== intr.owed;
    terms.maturity_s <== maturity;
    terms.borrowerPk <== borrowerPk;
    terms.lenderPk <== lenderPk;
    terms.principal <== principal;
    terms.rate_bps <== max_rate_bps;
    terms.encX <== encX;
    terms.encY <== encY;
    terms.salt_t <== saltT.out;

    component termsOld = Terms2();
    termsOld.owed <== owedOld;
    termsOld.maturity_s <== maturityOld;
    termsOld.borrowerPk <== borrowerPk;
    termsOld.lenderPk <== lenderPkOld;
    termsOld.principal <== principalOld;
    termsOld.rate_bps <== rateOld;
    termsOld.encX <== encXOld;
    termsOld.encY <== encYOld;
    termsOld.salt_t <== saltOld;

    base === principal;
    component lane = FeeFlat();
    lane.on <== 1;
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

    // owedOld and the fee are u64 (Note, FeeFlat), so the sum needs 65 bits.
    signal paySum <== owedOld + lane.fee;
    component payB = Num2Bits(65);
    payB.in <== paySum;
    component prinB = Num2Bits(65);
    prinB.in <== principal;
    component payLe = LessEqThan(65);
    payLe.in[0] <== paySum;
    payLe.in[1] <== principal;
    payLe.out === 1;
    signal rest <== principal - paySum;
    component bNote = Note();
    bNote.amount <== rest;
    bNote.pk <== pkB;
    bNote.blinding <== blindB;

    component payoff = EcdhBlind();
    payoff.e <== eP;
    payoff.pubX <== encXOld;
    payoff.pubY <== encYOld;
    component rL = Poseidon(2);
    rL.inputs[0] <== DOM_LBLIND();
    rL.inputs[1] <== payoff.Sx;
    component payNote = Note();
    payNote.amount <== owedOld;
    payNote.pk <== lenderPkOld;
    payNote.blinding <== rL.out;

    component pad = PadLeaf();
    pad.pk <== padPk;
    pad.blinding <== padBlind;
    component dummy = DummyNull();
    dummy.seed <== dummySeed;
    nDummy <== dummy.out;

    component vat = ValueAt();
    vat.amount <== collAmt;
    vat.price <== pClaim;
    vat.c_dec <== c_dec;
    vat.l_dec <== l_dec;
    vat.expo <== expo;
    vat.q <== q_v;
    vat.r <== r_v;
    component ltv = OverLine();
    ltv.v <== vat.v;
    ltv.owed <== intr.owed;
    ltv.liq_bps <== ltv_bps;
    ltv.over === 0;

    component priceH = Poseidon(6);
    priceH.inputs[0] <== DOM_PRICE();
    priceH.inputs[1] <== pClaim;
    priceH.inputs[2] <== expo;
    priceH.inputs[3] <== c_dec;
    priceH.inputs[4] <== l_dec;
    priceH.inputs[5] <== ltv_bps;

    component blind = EcdhBlind();
    blind.e <== e;
    blind.pubX <== encX;
    blind.pubY <== encY;
    component c1b = Poseidon(2);
    c1b.inputs[0] <== blind.Sx;
    c1b.inputs[1] <== 1;
    component c2b = Poseidon(2);
    c2b.inputs[0] <== blind.Sx;
    c2b.inputs[1] <== 2;
    signal ct1 <== collAmt + c1b.out;
    signal ct2 <== collBlind + c2b.out;

    relayer_fee === 0;
    component hc = Poseidon(8);
    hc.inputs[0] <== DOM_A6();
    hc.inputs[1] <== req.out;
    hc.inputs[2] <== lf.out;
    hc.inputs[3] <== now_s;
    hc.inputs[4] <== fee_commit;
    hc.inputs[5] <== cfg_version;
    hc.inputs[6] <== extHash;
    hc.inputs[7] <== relayer_fee;
    hCtx <== hc.out;

    component ho = Poseidon(6);
    ho.inputs[0] <== DOM_A6O();
    ho.inputs[1] <== terms.terms;
    ho.inputs[2] <== bNote.out;
    ho.inputs[3] <== lane.fee_note;
    ho.inputs[4] <== payNote.out;
    ho.inputs[5] <== pad.out;
    hOut <== ho.out;

    component hd = Poseidon(10);
    hd.inputs[0] <== DOM_A6D();
    hd.inputs[1] <== blind.Ex;
    hd.inputs[2] <== blind.Ey;
    hd.inputs[3] <== ct1;
    hd.inputs[4] <== ct2;
    hd.inputs[5] <== lane.ephX;
    hd.inputs[6] <== lane.ephY;
    hd.inputs[7] <== lane.fee_ct;
    hd.inputs[8] <== payoff.Ex;
    hd.inputs[9] <== payoff.Ey;
    hDel <== hd.out;

    component hold = Poseidon(4);
    hold.inputs[0] <== DOM_A6P();
    hold.inputs[1] <== termsOld.terms;
    hold.inputs[2] <== coll.note;
    hold.inputs[3] <== priceH.out;
    hOld <== hold.out;
}

component main = LoanRefi();
