pragma circom 2.1.6;

include "circomlib/circuits/poseidon.circom";
include "../../v3/lib/domains.circom";
include "../../v3/lib/range.circom";
include "domains_v4.circom";

// Lock5's shape (../../v3/lib/lock.circom:48-84) under V4 tags, so no V3 opener finds a V4 leaf and no V4 opener finds
// a V3 one: lock = Poseidon3(amount, Poseidon5(DOM_V4LOCK, field, ownerPk, Poseidon1(ns), unlock_s), b),
// N = Poseidon3(DOM_V4LNULL, ns, lock). The outer Poseidon3 is js4's Note, so a V3 transfer still creates the leaf.
template LockV4() {
    signal input field;
    signal input ownerPk;
    signal input ns;
    signal input amount;
    signal input b;
    signal input unlock_s;
    signal output lock;
    signal output N;

    component amt = U64();
    amt.in <== amount;
    component unlockR = U64();
    unlockR.in <== unlock_s;

    component nsH = Poseidon(1);
    nsH.inputs[0] <== ns;

    component pk = Poseidon(5);
    pk.inputs[0] <== DOM_V4LOCK();
    pk.inputs[1] <== field;
    pk.inputs[2] <== ownerPk;
    pk.inputs[3] <== nsH.out;
    pk.inputs[4] <== unlock_s;

    component L = Poseidon(3);
    L.inputs[0] <== amount;
    L.inputs[1] <== pk.out;
    L.inputs[2] <== b;
    lock <== L.out;

    component n = Poseidon(3);
    n.inputs[0] <== DOM_V4LNULL();
    n.inputs[1] <== ns;
    n.inputs[2] <== L.out;
    N <== n.out;
}

// A copy of ../../v3/lib/lock.circom's CollLockNote, so loan_action includes no V3 lock template;
// circuits/v4/test/loan-action-ref.test.mjs holds the two bodies equal.
template CollLockNote() {
    signal input collAmt;
    signal input loanKey;
    signal input borrowerPk;
    signal input collBlind;
    signal output lockPk;
    signal output note;

    component amt = U64();
    amt.in <== collAmt;

    component pk = Poseidon(4);
    pk.inputs[0] <== DOM_LOCK_COLL();
    pk.inputs[1] <== loanKey;
    pk.inputs[2] <== borrowerPk;
    pk.inputs[3] <== 0;
    lockPk <== pk.out;

    component n = Poseidon(3);
    n.inputs[0] <== collAmt;
    n.inputs[1] <== pk.out;
    n.inputs[2] <== collBlind;
    note <== n.out;
}
