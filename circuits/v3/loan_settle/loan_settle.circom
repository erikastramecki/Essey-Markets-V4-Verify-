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
include "circomlib/circuits/poseidon.circom";

// Z1 LoanSettle, kind 13 (Z1-INTERFACE-FREEZE.md §3.1). Public (6): rootOut, nLock, nDummy, hCtx, hOut, hDel.
// The offer is a Lock5 leaf of the pool tree (PRV-28 B+C), opened at the posted rate max_rate_bps.
// Conservation funds no relayer fee (principal note = principal - fee), so relayer_fee is forced to 0.
template LoanSettle() {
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
    signal input q_term;
    signal input r_term;
    signal input q_intr;
    signal input r_intr;
    signal input now_s;

    signal input pClaim;
    signal input expo;
    signal input c_dec;
    signal input l_dec;
    signal input ltv_bps;
    signal input q_v;
    signal input r_v;

    signal input padPk0;
    signal input padBlind0;
    signal input padPk1;
    signal input padBlind1;
    signal input dummySeed;

    signal input extHash;
    signal input relayer_fee;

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

    rootOut <== root;

    component lf = Poseidon(3);
    lf.inputs[0] <== DOM_ROUND();
    lf.inputs[1] <== loanKey;
    lf.inputs[2] <== 0;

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

    signal net <== principal - lane.fee;
    component pNote = Note();
    pNote.amount <== net;
    pNote.pk <== pkB;
    pNote.blinding <== blindB;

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

    component pad0 = PadLeaf();
    pad0.pk <== padPk0;
    pad0.blinding <== padBlind0;
    component pad1 = PadLeaf();
    pad1.pk <== padPk1;
    pad1.blinding <== padBlind1;
    component dummy = DummyNull();
    dummy.seed <== dummySeed;
    nDummy <== dummy.out;

    relayer_fee === 0;
    component hc = Poseidon(9);
    hc.inputs[0] <== DOM_A2();
    hc.inputs[1] <== req.out;
    hc.inputs[2] <== lf.out;
    hc.inputs[3] <== now_s;
    hc.inputs[4] <== fee_commit;
    hc.inputs[5] <== cfg_version;
    hc.inputs[6] <== extHash;
    hc.inputs[7] <== relayer_fee;
    hc.inputs[8] <== priceH.out;
    hCtx <== hc.out;

    component ho = Poseidon(6);
    ho.inputs[0] <== DOM_A2O();
    ho.inputs[1] <== terms.terms;
    ho.inputs[2] <== pNote.out;
    ho.inputs[3] <== lane.fee_note;
    ho.inputs[4] <== pad0.out;
    ho.inputs[5] <== pad1.out;
    hOut <== ho.out;

    component hd = Poseidon(8);
    hd.inputs[0] <== DOM_A2D();
    hd.inputs[1] <== blind.Ex;
    hd.inputs[2] <== blind.Ey;
    hd.inputs[3] <== ct1;
    hd.inputs[4] <== ct2;
    hd.inputs[5] <== lane.ephX;
    hd.inputs[6] <== lane.ephY;
    hd.inputs[7] <== lane.fee_ct;
    hDel <== hd.out;
}

component main = LoanSettle();
