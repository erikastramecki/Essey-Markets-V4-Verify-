pragma circom 2.1.6;
include "../value.circom";

template OverLineMain() {
    signal input v;
    signal input owed;
    signal input liq_bps;
    signal output over;

    component x = OverLine();
    x.v <== v;
    x.owed <== owed;
    x.liq_bps <== liq_bps;
    over <== x.over;
}

component main = OverLineMain();
