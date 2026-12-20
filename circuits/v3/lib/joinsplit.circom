pragma circom 2.1.6;

include "circomlib/circuits/comparators.circom";
include "circomlib/circuits/poseidon.circom";
include "merkle.circom";
include "note.circom";

// Two-input join-split membership. V2 Transaction input logic (A §6.1):
// commitment = Poseidon3(amount, Poseidon1(sk), blinding)
// nullifier = Poseidon3(commitment, idx, Poseidon3(sk, commitment, idx))
// zero amount skips the root check. The two nullifiers differ.
template JoinSplit2(levels) {
    signal input root;
    signal input inAmount[2];
    signal input inPrivateKey[2];
    signal input inBlinding[2];
    signal input inPathIndices[2];
    signal input inPathElements[2][levels];
    signal input nullifier[2];
    signal output sumIns;

    component pk[2];
    component commit[2];
    component sig[2];
    component nul[2];
    component tree[2];
    component rootOk[2];

    for (var i = 0; i < 2; i++) {
        pk[i] = NotePk();
        pk[i].sk <== inPrivateKey[i];

        commit[i] = Note();
        commit[i].amount <== inAmount[i];
        commit[i].pk <== pk[i].pk;
        commit[i].blinding <== inBlinding[i];

        sig[i] = Poseidon(3);
        sig[i].inputs[0] <== inPrivateKey[i];
        sig[i].inputs[1] <== commit[i].out;
        sig[i].inputs[2] <== inPathIndices[i];

        nul[i] = Poseidon(3);
        nul[i].inputs[0] <== commit[i].out;
        nul[i].inputs[1] <== inPathIndices[i];
        nul[i].inputs[2] <== sig[i].out;
        nul[i].out === nullifier[i];

        tree[i] = MerkleProof(levels);
        tree[i].leaf <== commit[i].out;
        tree[i].pathIndices <== inPathIndices[i];
        for (var j = 0; j < levels; j++) {
            tree[i].pathElements[j] <== inPathElements[i][j];
        }

        rootOk[i] = ForceEqualIfEnabled();
        rootOk[i].enabled <== inAmount[i];
        rootOk[i].in[0] <== root;
        rootOk[i].in[1] <== tree[i].root;
    }

    component ne = IsEqual();
    ne.in[0] <== nullifier[0];
    ne.in[1] <== nullifier[1];
    ne.out === 0;

    sumIns <== inAmount[0] + inAmount[1];
}
