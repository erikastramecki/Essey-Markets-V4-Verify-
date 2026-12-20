pragma circom 2.1.6;
include "../value.circom";

template Min184Main() {
    signal input a;
    signal input b;
    signal output out;

    component x = Min184();
    x.a <== a;
    x.b <== b;
    out <== x.out;
}

component main = Min184Main();
