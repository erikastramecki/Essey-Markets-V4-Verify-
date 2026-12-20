pragma circom 2.1.6;

include "circomlib/circuits/comparators.circom";
include "circomlib/circuits/bitify.circom";

// num = q*den + r, den != 0, 0 <= r < den.
// Width budget: q, r and den are each < 2^nb. The only instantiations are
// nb = 64, 80 and 96, so bits(q)+bits(den) = 2*nb <= 192 <= 252 and
// q*den + r < 2^(2*nb) < p. Each branch uses a literal Num2Bits so LessThan
// sees both inputs ranged in this template. Callers pass a constant den that
// fits in nb (10000, 1000, or 315360000000).
template DivRem(nb) {
    assert(nb == 64 || nb == 80 || nb == 96);

    signal input num;
    signal input den;
    signal input q;
    signal input r;

    component nz = IsZero();
    nz.in <== den;
    nz.out === 0;
    num === q * den + r;

    if (nb == 64) {
        component q64 = Num2Bits(64);
        q64.in <== q;
        component r64 = Num2Bits(64);
        r64.in <== r;
        component d64 = Num2Bits(64);
        d64.in <== den;
        component lt64 = LessThan(64);
        lt64.in[0] <== r;
        lt64.in[1] <== den;
        lt64.out === 1;
    } else if (nb == 80) {
        component q80 = Num2Bits(80);
        q80.in <== q;
        component r80 = Num2Bits(80);
        r80.in <== r;
        component d80 = Num2Bits(80);
        d80.in <== den;
        component lt80 = LessThan(80);
        lt80.in[0] <== r;
        lt80.in[1] <== den;
        lt80.out === 1;
    } else {
        component q96 = Num2Bits(96);
        q96.in <== q;
        component r96 = Num2Bits(96);
        r96.in <== r;
        component d96 = Num2Bits(96);
        d96.in <== den;
        component lt96 = LessThan(96);
        lt96.in[0] <== r;
        lt96.in[1] <== den;
        lt96.out === 1;
    }
}

template Range(nb) {
    signal input in;
    component b = Num2Bits(nb);
    b.in <== in;
}

template Bool() {
    signal input in;
    in * (in - 1) === 0;
}
