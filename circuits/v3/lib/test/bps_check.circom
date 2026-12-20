pragma circom 2.1.6;
include "../range.circom";

template BpsCheck() {
    signal input in;
    component r = Bps();
    r.in <== in;
}

component main = BpsCheck();
