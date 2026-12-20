pragma circom 2.1.6;
include "../lock.circom";

template CollCheck() {
    signal input collAmt;
    signal input loanKey;
    signal input borrowerPk;
    signal input collBlind;
    signal input expectedNote;

    component n = CollLockNote();
    n.collAmt <== collAmt;
    n.loanKey <== loanKey;
    n.borrowerPk <== borrowerPk;
    n.collBlind <== collBlind;
    n.note === expectedNote;
}

component main = CollCheck();
