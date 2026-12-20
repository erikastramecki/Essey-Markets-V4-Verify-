pragma circom 2.1.6;
include "../../v3/lib/ecdh_blind.circom";

template EcdhBlindCut() {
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

    signal input cutAx;
    signal input cutAy;
    Ex <== cutAx;
    Ey <== cutAy;
    component eId = NotIdentity();
    eId.x <== Ex;
    eId.y <== Ey;

    component bits = Num2Bits(253);
    bits.in <== e;

    signal input cutSx;
    Sx <== cutSx;
}

component main = EcdhBlindCut();
