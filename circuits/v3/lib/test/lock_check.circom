pragma circom 2.1.6;
include "../lock.circom";

template LockCheck() {
    signal input field;
    signal input ownerPk;
    signal input ns;
    signal input amount;
    signal input b;
    signal input expectedLock;
    signal input expectedN;

    component L = Lock4();
    L.field <== field;
    L.ownerPk <== ownerPk;
    L.ns <== ns;
    L.amount <== amount;
    L.b <== b;
    L.lock === expectedLock;
    L.N === expectedN;
}

component main = LockCheck();
