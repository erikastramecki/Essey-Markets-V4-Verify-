pragma circom 2.1.6;

include "divrem.circom";

// Linear mux. `sel[i]` must already be boolean. The sum is not checked here so a
// caller that has already proved one-hot (AuctionCore's isW) does not pay it twice.
template Mux(N) {
    signal input sel[N];
    signal input v[N];
    signal output out;

    signal acc[N];
    acc[0] <== sel[0] * v[0];
    for (var i = 1; i < N; i++) {
        acc[i] <== acc[i - 1] + sel[i] * v[i];
    }
    out <== acc[N - 1];
}

// One-hot select. Each sel[i] is boolean and the selectors sum to 1.
// N is a compile-time constant and must be at least 1 and far below the field order.
template Select(N) {
    signal input sel[N];
    signal input v[N];
    signal output out;

    component bit[N];
    var sum = 0;
    for (var i = 0; i < N; i++) {
        bit[i] = Bool();
        bit[i].in <== sel[i];
        sum += sel[i];
    }
    sum === 1;

    component mux = Mux(N);
    for (var i = 0; i < N; i++) {
        mux.sel[i] <== sel[i];
        mux.v[i] <== v[i];
    }
    out <== mux.out;
}
