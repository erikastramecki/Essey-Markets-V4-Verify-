pragma circom 2.1.6;

include "circomlib/circuits/poseidon.circom";
include "range.circom";

// note = Poseidon3(amount, pk, blinding), pk = Poseidon1(sk).
// A §4 / C MM-1. amount is a u64 (MM-13). pk and blinding are field elements.
template Note() {
    signal input amount;
    signal input pk;
    signal input blinding;
    signal output out;

    component amt = U64();
    amt.in <== amount;

    component h = Poseidon(3);
    h.inputs[0] <== amount;
    h.inputs[1] <== pk;
    h.inputs[2] <== blinding;
    out <== h.out;
}

template NotePk() {
    signal input sk;
    signal output pk;

    component h = Poseidon(1);
    h.inputs[0] <== sk;
    pk <== h.out;
}
