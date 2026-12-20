pragma circom 2.1.6;
include "../note.circom";

template NoteCheck() {
    signal input amount;
    signal input sk;
    signal input blinding;
    signal input expected;
    signal output out;

    component pk = NotePk();
    pk.sk <== sk;
    component n = Note();
    n.amount <== amount;
    n.pk <== pk.pk;
    n.blinding <== blinding;
    out <== n.out;
    out === expected;
}

component main = NoteCheck();
