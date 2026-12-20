pragma circom 2.1.6;

include "circomlib/circuits/comparators.circom";
include "circomlib/circuits/poseidon.circom";
include "../../v3/lib/divrem.circom";
include "../../v3/lib/merkle.circom";
include "../../v3/lib/note.circom";

// JoinSplit2 (../../v3/lib/joinsplit.circom:12-68) with two additions, and JoinSplit2's statement when capped[0],
// capped[1] and stOn are all 0.
// capped[i] = 1: input i is a capped note. Its key is cpk, not Poseidon1(sk), and nk takes sk's place in the
//   nullifier, so the note has one nullifier whoever spends it.
// stOn = 1: slot 1 carries the cap state leaf through the same Merkle proof. Its nullifier is stNul, its amount is
//   0, and the root check is ON: JoinSplit2 skips the check on a zero amount (joinsplit.circom:56-59), and a state
//   leaf has no amount (R8).
template JoinSplitC(levels) {
    signal input root;
    signal input inAmount[2];
    signal input inPrivateKey[2];
    signal input inBlinding[2];
    signal input inPathIndices[2];
    signal input inPathElements[2][levels];
    signal input nullifier[2];
    signal input capped[2];
    signal input cpk;
    signal input nk;
    signal input stOn;
    signal input stLeaf;
    signal input stNul;
    signal output sumIns;

    component cappedB[2];
    component pk[2];
    signal key[2];
    signal nkey[2];
    component commit[2];
    component sig[2];
    component nul[2];
    component tree[2];
    component rootOk[2];

    component stB = Bool();
    stB.in <== stOn;
    stOn * inAmount[1] === 0;

    for (var i = 0; i < 2; i++) {
        cappedB[i] = Bool();
        cappedB[i].in <== capped[i];

        pk[i] = NotePk();
        pk[i].sk <== inPrivateKey[i];
        key[i] <== capped[i] * (cpk - pk[i].pk) + pk[i].pk;
        nkey[i] <== capped[i] * (nk - inPrivateKey[i]) + inPrivateKey[i];

        commit[i] = Note();
        commit[i].amount <== inAmount[i];
        commit[i].pk <== key[i];
        commit[i].blinding <== inBlinding[i];

        sig[i] = Poseidon(3);
        sig[i].inputs[0] <== nkey[i];
        sig[i].inputs[1] <== commit[i].out;
        sig[i].inputs[2] <== inPathIndices[i];

        nul[i] = Poseidon(3);
        nul[i].inputs[0] <== commit[i].out;
        nul[i].inputs[1] <== inPathIndices[i];
        nul[i].inputs[2] <== sig[i].out;

        tree[i] = MerkleProof(levels);
        tree[i].leaf <== i == 0 ? commit[0].out : stOn * (stLeaf - commit[1].out) + commit[1].out;
        tree[i].pathIndices <== inPathIndices[i];
        for (var j = 0; j < levels; j++) {
            tree[i].pathElements[j] <== inPathElements[i][j];
        }

        rootOk[i] = ForceEqualIfEnabled();
        rootOk[i].enabled <== i == 0 ? inAmount[0] : inAmount[1] + stOn;
        rootOk[i].in[0] <== root;
        rootOk[i].in[1] <== tree[i].root;
    }

    nul[0].out === nullifier[0];
    signal nul1 <== stOn * (stNul - nul[1].out) + nul[1].out;
    nul1 === nullifier[1];

    component ne = IsEqual();
    ne.in[0] <== nullifier[0];
    ne.in[1] <== nullifier[1];
    ne.out === 0;

    sumIns <== inAmount[0] + inAmount[1];
}
