pragma circom 2.1.6;

include "circomlib/circuits/babyjub.circom";
include "circomlib/circuits/bitify.circom";
include "circomlib/circuits/comparators.circom";
include "escalarmul_safe.circom";
include "subgroup.circom";

// (x, y) != (0, 1), the Baby Jubjub identity.
template NotIdentity() {
    signal input x;
    signal input y;

    component zx = IsZero();
    zx.in <== x;
    component zy = IsZero();
    zy.in <== y - 1;
    zx.out * zy.out === 0;
}

// A §5.2 and master §2.5. E = BabyPbk(e), S = e·Pub.
// Pub is on the curve, not the identity, and in the prime-order subgroup.
// P' = [8^(-1) mod l] Pub is a <-- hint from mulByInv8Coord. BabyCheck(P') is
// mandatory, and three Edwards doubles constrain 8·P' === Pub. That excludes
// (0, ±1) and every low-order or mixed-order point. NotIdentity(Pub) stays.
// The ephemeral point is not the identity either, so e = 0 and e = l both fail.
// The shared secret uses EscalarMulSafe, whose addition rejects x1 = x2.
// Outputs (E.x, E.y, S.x). S.y is not a public output; the blind uses S.x only.
template EcdhBlind() {
    signal input e;
    signal input pubX;
    signal input pubY;
    signal output Ex;
    signal output Ey;
    signal output Sx;

    // design decision Nov 10: zero ephemeral rejected.
    component nonzero = IsZero();
    nonzero.in <== e;
    nonzero.out === 0;

    component on = BabyCheck();
    on.x <== pubX;
    on.y <== pubY;

    component id = NotIdentity();
    id.x <== pubX;
    id.y <== pubY;

    // Pub = 8·P'. P' is a hint. BabyCheck(P') is mandatory: without it an
    // off-curve P' makes the three doubles say nothing about the subgroup.
    signal pPrimeX <-- mulByInv8Coord(pubX, pubY, 0);
    signal pPrimeY <-- mulByInv8Coord(pubX, pubY, 1);
    component onPrime = BabyCheck();
    onPrime.x <== pPrimeX;
    onPrime.y <== pPrimeY;
    component d1 = BabyDbl();
    d1.x <== pPrimeX;
    d1.y <== pPrimeY;
    component d2 = BabyDbl();
    d2.x <== d1.xout;
    d2.y <== d1.yout;
    component d3 = BabyDbl();
    d3.x <== d2.xout;
    d3.y <== d2.yout;
    d3.xout === pubX;
    d3.yout === pubY;

    component pbk = BabyPbk();
    pbk.in <== e;
    Ex <== pbk.Ax;
    Ey <== pbk.Ay;
    component eId = NotIdentity();
    eId.x <== Ex;
    eId.y <== Ey;

    component bits = Num2Bits(253);
    bits.in <== e;

    component mul = EscalarMulSafe(253);
    for (var i = 0; i < 253; i++) {
        mul.e[i] <== bits.out[i];
    }
    mul.p[0] <== pubX;
    mul.p[1] <== pubY;
    Sx <== mul.out[0];
}
