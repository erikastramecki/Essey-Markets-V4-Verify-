pragma circom 2.1.6;
include "../select.circom";

template SelectCheck(N) {
    signal input sel[N];
    signal input v[N];
    signal input expected;
    signal output out;

    component s = Select(N);
    for (var i = 0; i < N; i++) {
        s.sel[i] <== sel[i];
        s.v[i] <== v[i];
    }
    out <== s.out;
    out === expected;
}

component main = SelectCheck(4);
