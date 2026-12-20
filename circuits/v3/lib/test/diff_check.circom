pragma circom 2.1.6;
include "../range.circom";

template DiffCheck() {
    signal input lo;
    signal input hi;
    signal output diff;
    component d = NonNegDiff(64);
    d.lo <== lo;
    d.hi <== hi;
    diff <== d.diff;
}

component main = DiffCheck();
