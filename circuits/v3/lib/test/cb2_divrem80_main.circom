pragma circom 2.1.6;

include "../divrem.circom";

template Cb2DivRem80Main() {
    signal input num;
    signal input den;
    signal input q;
    signal input r;
    signal output ok;

    component d = DivRem(80);
    d.num <== num;
    d.den <== den;
    d.q <== q;
    d.r <== r;
    ok <== 1;
}

component main = Cb2DivRem80Main();
