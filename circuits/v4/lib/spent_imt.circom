pragma circom 2.1.6;

include "../../v3/lib/merkle.circom";
include "domains_v4.circom";
include "circomlib/circuits/bitify.circom";
include "circomlib/circuits/comparators.circom";
include "circomlib/circuits/poseidon.circom";

function IMT_LEVELS() { return 32; }

// a < b over the whole field. Nullifiers are Poseidon outputs up to R - 1, past LessThan(252)'s range, so both sides
// are decomposed strictly and compared as two 127-bit limbs.
template FieldLessThan() {
    signal input in[2];
    signal output out;

    component bits[2];
    var hi[2];
    var lo[2];
    for (var j = 0; j < 2; j++) {
        bits[j] = Num2Bits_strict();
        bits[j].in <== in[j];
        hi[j] = 0;
        lo[j] = 0;
        for (var i = 0; i < 127; i++) {
            lo[j] += bits[j].out[i] * (1 << i);
            hi[j] += bits[j].out[127 + i] * (1 << i);
        }
    }
    component hiLt = LessThan(127);
    hiLt.in[0] <== hi[0];
    hiLt.in[1] <== hi[1];
    component hiEq = IsEqual();
    hiEq.in[0] <== hi[0];
    hiEq.in[1] <== hi[1];
    component loLt = LessThan(127);
    loLt.in[0] <== lo[0];
    loLt.in[1] <== lo[1];
    out <== hiLt.out + hiEq.out * loLt.out;
}

template ImtLeaf() {
    signal input value;
    signal input nextIndex;
    signal input nextValue;
    signal output out;

    component h = Poseidon(4);
    h.inputs[0] <== DOM_V4IMT();
    h.inputs[1] <== value;
    h.inputs[2] <== nextIndex;
    h.inputs[3] <== nextValue;
    out <== h.out;
}

// When enabled: x lies strictly inside the gap of a leaf (lowValue, lowNextIndex, lowNextValue) of the indexed
// Merkle tree under root, lowNextValue 0 meaning the gap is open above (move/v4/loan/sources/spent_imt.move).
template SpentGap(levels) {
    signal input enabled;
    signal input x;
    signal input root;
    signal input lowValue;
    signal input lowNextIndex;
    signal input lowNextValue;
    signal input lowIndex;
    signal input path[levels];

    component leaf = ImtLeaf();
    leaf.value <== lowValue;
    leaf.nextIndex <== lowNextIndex;
    leaf.nextValue <== lowNextValue;
    component tree = MerkleProof(levels);
    tree.leaf <== leaf.out;
    tree.pathIndices <== lowIndex;
    for (var i = 0; i < levels; i++) tree.pathElements[i] <== path[i];
    component rootOk = ForceEqualIfEnabled();
    rootOk.enabled <== enabled;
    rootOk.in[0] <== root;
    rootOk.in[1] <== tree.root;

    component above = FieldLessThan();
    above.in[0] <== lowValue;
    above.in[1] <== x;
    enabled * (1 - above.out) === 0;
    component open = IsZero();
    open.in <== lowNextValue;
    component below = FieldLessThan();
    below.in[0] <== x;
    below.in[1] <== lowNextValue;
    signal bounded <== enabled * (1 - open.out);
    bounded * (1 - below.out) === 0;
}
