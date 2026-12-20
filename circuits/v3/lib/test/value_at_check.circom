pragma circom 2.1.6;
include "../value.circom";

template ValueMain() {
    signal input amount;
    signal input price;
    signal input c_dec;
    signal input l_dec;
    signal input expo;
    signal input q;
    signal input r;
    signal output v;

    component x = ValueAt();
    x.amount <== amount;
    x.price <== price;
    x.c_dec <== c_dec;
    x.l_dec <== l_dec;
    x.expo <== expo;
    x.q <== q;
    x.r <== r;
    v <== x.v;
}

component main = ValueMain();
