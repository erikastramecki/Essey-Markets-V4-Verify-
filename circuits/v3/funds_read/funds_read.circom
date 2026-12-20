pragma circom 2.1.6;

include "../lib/merkle.circom";
include "../lib/note.circom";
include "../lib/domains.circom";
include "circomlib/circuits/bitify.circom";
include "circomlib/circuits/comparators.circom";
include "circomlib/circuits/poseidon.circom";

// FundsRead, kind 31 (PRV-22 a; Z1 freeze §3.9, coordinator ruling Q3). The prover held a note of at least
// 10 * fee_min under `root`, fee_min read from the opening of `fee_commit`. Held, not unspent (the owner's PRV22
// row): the tree is append-only and no nullifier is shown. Public inputs, no outputs, in Move's order:
// root, fee_commit, bindLo, bindHi (the halves of the funds bind, freeze §6.6).
// No zero-amount skip (joinsplit.circom:56-59): the path is checked for every note.
template FundsRead(levels) {
    signal input root;
    signal input fee_commit;
    signal input bindLo;
    signal input bindHi;

    signal input amount;
    signal input sk;
    signal input blinding;
    signal input pathIndices;
    signal input pathElements[levels];
    signal input fee_bps;
    signal input fee_min;
    signal input fee_max;
    signal input fee_pk;
    signal input tX;
    signal input tY;
    signal input fee_salt;
    signal input cfg_version;

    component owner = NotePk();
    owner.sk <== sk;

    component note = Note();
    note.amount <== amount;
    note.pk <== owner.pk;
    note.blinding <== blinding;

    component tree = MerkleProof(levels);
    tree.leaf <== note.out;
    tree.pathIndices <== pathIndices;
    for (var i = 0; i < levels; i++) tree.pathElements[i] <== pathElements[i];
    tree.root === root;

    component zero = IsZero();
    zero.in <== amount;
    zero.out === 0;

    // amount < 2^64 (Note's U64) and 10 * fee_min < 2^68, so LessEqThan(68) sees both unwrapped.
    component minR = Num2Bits(64);
    minR.in <== fee_min;
    component atFloor = LessEqThan(68);
    atFloor.in[0] <== 10 * fee_min;
    atFloor.in[1] <== amount;
    atFloor.out === 1;

    component commit = Poseidon(9);
    commit.inputs[0] <== DOM_FEE();
    commit.inputs[1] <== fee_bps;
    commit.inputs[2] <== fee_min;
    commit.inputs[3] <== fee_max;
    commit.inputs[4] <== fee_pk;
    commit.inputs[5] <== tX;
    commit.inputs[6] <== tY;
    commit.inputs[7] <== fee_salt;
    commit.inputs[8] <== cfg_version;
    commit.out === fee_commit;

    signal bindLoSq <== bindLo * bindLo;
    signal bindHiSq <== bindHi * bindHi;
}

component main {public [root, fee_commit, bindLo, bindHi]} = FundsRead(20);
