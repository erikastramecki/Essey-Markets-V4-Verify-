pragma circom 2.1.6;

include "circomlib/circuits/poseidon.circom";
include "domains_z1.circom";

// PRV-25 (c), Z1 D18: a two-level terms commit, so a keeper holds hRest in place of principal, rate,
// the lender's enc point and salt_t. Seizure reads only the outer fields (health.circom:303-324).
// hRest = Poseidon5(DOM_TREST, principal, rate_bps, Poseidon2(encX, encY), salt_t)
// terms = Poseidon6(DOM_TERMS, owed, maturity_s, borrowerPk, lenderPk, hRest)
template TermsRest() {
    signal input principal;
    signal input rate_bps;
    signal input encX;
    signal input encY;
    signal input salt_t;
    signal output out;

    component encH = Poseidon(2);
    encH.inputs[0] <== encX;
    encH.inputs[1] <== encY;

    component h = Poseidon(5);
    h.inputs[0] <== DOM_TREST();
    h.inputs[1] <== principal;
    h.inputs[2] <== rate_bps;
    h.inputs[3] <== encH.out;
    h.inputs[4] <== salt_t;
    out <== h.out;
}

template TermsOuter() {
    signal input owed;
    signal input maturity_s;
    signal input borrowerPk;
    signal input lenderPk;
    signal input hRest;
    signal output out;

    component h = Poseidon(6);
    h.inputs[0] <== DOM_TERMS();
    h.inputs[1] <== owed;
    h.inputs[2] <== maturity_s;
    h.inputs[3] <== borrowerPk;
    h.inputs[4] <== lenderPk;
    h.inputs[5] <== hRest;
    out <== h.out;
}

template Terms2() {
    signal input owed;
    signal input maturity_s;
    signal input borrowerPk;
    signal input lenderPk;
    signal input principal;
    signal input rate_bps;
    signal input encX;
    signal input encY;
    signal input salt_t;
    signal output hRest;
    signal output terms;

    component rest = TermsRest();
    rest.principal <== principal;
    rest.rate_bps <== rate_bps;
    rest.encX <== encX;
    rest.encY <== encY;
    rest.salt_t <== salt_t;
    hRest <== rest.out;

    component outer = TermsOuter();
    outer.owed <== owed;
    outer.maturity_s <== maturity_s;
    outer.borrowerPk <== borrowerPk;
    outer.lenderPk <== lenderPk;
    outer.hRest <== rest.out;
    terms <== outer.out;
}
