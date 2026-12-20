pragma circom 2.1.6;

include "../lib/joinsplit.circom";
include "../lib/note.circom";
include "../lib/range.circom";
include "../lib/ecdh_blind.circom";
include "../lib/fee_flat.circom";
include "../lib/terms2.circom";
include "../lib/domains.circom";
include "circomlib/circuits/poseidon.circom";

// A3 LoanRepay, kind 14 (A §6.6). The payer spends 2 tree notes into the lender note (exactly owed,
// blind from ECDH to the lender's enc key), change, the flat fee note (base = owed, paid on top, Z1 D5) and a zero pad.
// Public (8): lender_note, change, fee_note, pad, hCtx, root, n0, n1.
// hCtx = Poseidon10(DOM_A3, termsCommit, fee_commit, eLx, eLy, ephX, ephY, fee_ct, extHash, relayer_fee):
// fee_ct after ephY per E-22; relayer_fee last (burst-night ruling 2), Move rebuilds hCtx from the fee it pays out.
// The terms opening is bound only through termsCommit inside hCtx; Move folds the loan's stored terms_commit.
// Note() ranges owed and cAmt to 64 bits, and FeeFlat ranges base and fee.
template LoanRepay(levels) {
    signal input root;
    signal input n0;
    signal input n1;
    signal input inAmount[2];
    signal input inPrivateKey[2];
    signal input inBlinding[2];
    signal input inPathIndices[2];
    signal input inPathElements[2][levels];

    signal input principal;
    signal input rate;
    signal input owed;
    signal input maturity_s;
    signal input borrowerPk;
    signal input lenderPk;
    signal input encX;
    signal input encY;
    signal input salt_t;
    signal input eL;

    signal input cAmt;
    signal input cPk;
    signal input cBlind;
    signal input padPk;
    signal input padBlind;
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

    signal output lender_note;
    signal output change;
    signal output fee_note;
    signal output pad;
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

    component terms = Terms2();
    terms.owed <== owed;
    terms.maturity_s <== maturity_s;
    terms.borrowerPk <== borrowerPk;
    terms.lenderPk <== lenderPk;
    terms.principal <== principal;
    terms.rate_bps <== rate;
    terms.encX <== encX;
    terms.encY <== encY;
    terms.salt_t <== salt_t;

    component blind = EcdhBlind();
    blind.e <== eL;
    blind.pubX <== encX;
    blind.pubY <== encY;

    component rL = Poseidon(2);
    rL.inputs[0] <== DOM_LBLIND();
    rL.inputs[1] <== blind.Sx;
    component ln = Note();
    ln.amount <== owed;
    ln.pk <== lenderPk;
    ln.blinding <== rL.out;
    lender_note <== ln.out;

    base === owed;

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
    fee_note <== lane.fee_note;

    component ch = Note();
    ch.amount <== cAmt;
    ch.pk <== cPk;
    ch.blinding <== cBlind;
    change <== ch.out;

    component pd = Note();
    pd.amount <== 0;
    pd.pk <== padPk;
    pd.blinding <== padBlind;
    pad <== pd.out;

    component rf = U64();
    rf.in <== relayer_fee;
    js.sumIns === owed + lane.fee + cAmt + relayer_fee;

    component hc = Poseidon(10);
    hc.inputs[0] <== DOM_A3();
    hc.inputs[1] <== terms.terms;
    hc.inputs[2] <== fee_commit;
    hc.inputs[3] <== blind.Ex;
    hc.inputs[4] <== blind.Ey;
    hc.inputs[5] <== lane.ephX;
    hc.inputs[6] <== lane.ephY;
    hc.inputs[7] <== lane.fee_ct;
    hc.inputs[8] <== extHash;
    hc.inputs[9] <== relayer_fee;
    hCtx <== hc.out;
}

component main {public [root, n0, n1]} = LoanRepay(20);
