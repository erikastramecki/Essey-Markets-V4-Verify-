pragma circom 2.1.6;

include "../domains.circom";
include "circomlib/circuits/poseidon.circom";

// The pool's h_ctx_dep preimage, with no fee lane, so the Move test vector can be hashed as-is.
template DepCtx() {
    signal input value;
    signal input base;
    signal input fee_commit;
    signal input ephX;
    signal input ephY;
    signal input fee_ct;
    signal input cfg_version;
    signal output hCtx;

    component hc = Poseidon(8);
    hc.inputs[0] <== DOM_DEP();
    hc.inputs[1] <== value;
    hc.inputs[2] <== base;
    hc.inputs[3] <== fee_commit;
    hc.inputs[4] <== ephX;
    hc.inputs[5] <== ephY;
    hc.inputs[6] <== fee_ct;
    hc.inputs[7] <== cfg_version;
    hCtx <== hc.out;
}

component main = DepCtx();
