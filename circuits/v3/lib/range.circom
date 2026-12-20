pragma circom 2.1.6;

include "divrem.circom";
include "domains.circom";
include "circomlib/circuits/comparators.circom";

// Amount and rate checks for the C2 lib (C §8.1, MM-13).
// `Range(nb)` itself stays in divrem.circom. A05 owns that file, so this
// wrapper is the production range entry point and does not redefine it.

// in < 2^64
template U64() {
    signal input in;
    component r = Range(64);
    r.in <== in;
}

// in < 2^14 and in <= MAX_FEE_BPS (1000). Design decision Nov 10.
// The fee formula still divides by 10000.
template Bps() {
    signal input in;
    component r = Num2Bits(14);
    r.in <== in;
    signal cap <== MAX_FEE_BPS();
    component capB = Num2Bits(14);
    capB.in <== cap;
    component le = LessEqThan(14);
    le.in[0] <== in;
    le.in[1] <== cap;
    le.out === 1;
}

// diff = hi - lo fits in nb bits, so lo <= hi and the subtraction did not wrap mod R.
template NonNegDiff(nb) {
    signal input lo;
    signal input hi;
    signal output diff;

    diff <== hi - lo;
    component r = Range(nb);
    r.in <== diff;
}
