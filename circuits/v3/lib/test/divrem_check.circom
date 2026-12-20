pragma circom 2.1.6;
include "../divrem.circom";

template DivRemCheck() {
    signal input num;
    signal input q;
    signal input r;
    component d = DivRem(64);
    d.num <== num;
    d.den <== 10000;
    d.q <== q;
    d.r <== r;
}

component main = DivRemCheck();
