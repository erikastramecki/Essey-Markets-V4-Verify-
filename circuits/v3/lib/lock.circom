pragma circom 2.1.6;

include "circomlib/circuits/poseidon.circom";
include "domains.circom";
include "range.circom";

// E-2. lock = Poseidon3(amount, Poseidon4(DOM_LOCK, field, ownerPk, Poseidon1(ns)), b)
// N = Poseidon3(DOM_LNULL, ns, lock)
// The domain tags are the constants in domains.circom. A witness that opens under any
// other tag will not match `lock` or `N`. amount is a u64 (MM-13).
template Lock4() {
    signal input field;
    signal input ownerPk;
    signal input ns;
    signal input amount;
    signal input b;
    signal output lock;
    signal output N;

    component amt = U64();
    amt.in <== amount;

    component nsH = Poseidon(1);
    nsH.inputs[0] <== ns;

    component pk = Poseidon(4);
    pk.inputs[0] <== DOM_LOCK();
    pk.inputs[1] <== field;
    pk.inputs[2] <== ownerPk;
    pk.inputs[3] <== nsH.out;

    component L = Poseidon(3);
    L.inputs[0] <== amount;
    L.inputs[1] <== pk.out;
    L.inputs[2] <== b;
    lock <== L.out;

    component n = Poseidon(3);
    n.inputs[0] <== DOM_LNULL();
    n.inputs[1] <== ns;
    n.inputs[2] <== L.out;
    N <== n.out;
}

// Z1 (PRV-28 B+C): a lock is a pool leaf, so the time it may leave without the bond sits in its key.
// lock = Poseidon3(amount, Poseidon5(DOM_LOCK, field, ownerPk, Poseidon1(ns), unlock_s), b)
// N = Poseidon3(DOM_LNULL, ns, lock). Poseidon5 is not Poseidon4, so a Lock4 key never opens as a Lock5 key.
template Lock5() {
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
    pk.inputs[0] <== DOM_LOCK();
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
    n.inputs[0] <== DOM_LNULL();
    n.inputs[1] <== ns;
    n.inputs[2] <== L.out;
    N <== n.out;
}

// E-1. collLockPk = Poseidon4(DOM_LOCK_COLL, loan_key, borrowerPk, 0)
// collNote = Poseidon3(collAmt, collLockPk, collBlind)
// DOM_LOCK_COLL is not DOM_LOCK. A collateral note does not open as an offer lock.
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
