pragma circom 2.1.6;

include "circomlib/circuits/poseidon.circom";
include "domains.circom";

// PRV-29 (d), Z1 D15: every hidden kind inserts 4 leaves and publishes 2 nullifiers.
// A pad leaf is Note(0, pk, blinding) (note.circom:8-31) with pk = Poseidon1(sk) and (sk, blinding) from the
// note-derivation path, so a recovered wallet finds it as its own zero note. The circuit cannot force the
// draw; the SDK test pins that no inserted leaf is Poseidon3(0, 0, 0). The constant amount needs no range.
template PadLeaf() {
    signal input pk;
    signal input blinding;
    signal output out;

    component h = Poseidon(3);
    h.inputs[0] <== 0;
    h.inputs[1] <== pk;
    h.inputs[2] <== blinding;
    out <== h.out;
}

// A dummy nullifier is a hash, not a free value: publishing someone's pending nullifier as a dummy
// would need a Poseidon2 preimage. Real nullifiers are Poseidon3 (joinsplit.circom, lock.circom).
template DummyNull() {
    signal input seed;
    signal output out;

    component h = Poseidon(2);
    h.inputs[0] <== DOM_DUMMY();
    h.inputs[1] <== seed;
    out <== h.out;
}
