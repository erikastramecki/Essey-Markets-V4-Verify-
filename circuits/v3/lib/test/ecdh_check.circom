pragma circom 2.1.6;
include "../ecdh_blind.circom";

template EcdhMain() {
    signal input e;
    signal input pubX;
    signal input pubY;
    signal output Ex;
    signal output Ey;
    signal output Sx;

    component c = EcdhBlind();
    c.e <== e;
    c.pubX <== pubX;
    c.pubY <== pubY;
    Ex <== c.Ex;
    Ey <== c.Ey;
    Sx <== c.Sx;
}

component main = EcdhMain();
