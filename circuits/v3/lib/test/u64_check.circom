pragma circom 2.1.6;
include "../range.circom";

template U64Check() {
    signal input in;
    component r = U64();
    r.in <== in;
}

component main = U64Check();
