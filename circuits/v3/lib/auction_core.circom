pragma circom 2.1.6;

include "circomlib/circuits/bitify.circom";
include "circomlib/circuits/comparators.circom";
include "circomlib/circuits/poseidon.circom";

// C §8.2 AuctionCore, extracted from proto/settle_circuit/circuit/settle.circom (E-8).
// rule 1 = highest wins, rule 2 = lowest wins. isW is one-hot even when hasWinner = 0
// (the winner index is then forced to 0, matching V2).
// `active[i]` is a caller-supplied boolean. SaleSettle, LoanSettle and LoanRefi pass
// their own masks. SettleCompat below rebuilds V2's `i < n` mask for T-AC-COMPAT.
template AuctionCore(N) {
    signal input values[N];
    signal input active[N];
    signal input lo;
    signal input hi;
    signal input rule;
    signal input hasWinner;
    signal input winner;
    signal input winValue;
    signal output isW[N];
    signal output isWhas[N];

    component loBits = Num2Bits(64);
    loBits.in <== lo;
    component hiBits = Num2Bits(64);
    hiBits.in <== hi;
    component winBits = Num2Bits(64);
    winBits.in <== winValue;

    (rule - 1) * (rule - 2) === 0;
    signal isLowest <== rule - 1;
    hasWinner * (1 - hasWinner) === 0;
    (1 - hasWinner) * winner === 0;
    (1 - hasWinner) * winValue === 0;

    component eq[N];
    var sumW = 0;
    for (var i = 0; i < N; i++) {
        active[i] * (active[i] - 1) === 0;
        eq[i] = IsEqual();
        eq[i].in[0] <== i;
        eq[i].in[1] <== winner;
        isW[i] <== eq[i].out;
        sumW += eq[i].out;
    }
    sumW === 1;

    component bits[N];
    component geLo[N];
    component leHi[N];
    component lt[N];
    component gt[N];
    signal inRange[N];
    signal elig[N];
    signal beats[N];
    signal loser[N];
    signal earlierTie[N];

    for (var i = 0; i < N; i++) {
        bits[i] = Num2Bits(64);
        bits[i].in <== values[i];

        geLo[i] = LessEqThan(64);
        geLo[i].in[0] <== lo;
        geLo[i].in[1] <== values[i];
        leHi[i] = LessEqThan(64);
        leHi[i].in[0] <== values[i];
        leHi[i].in[1] <== hi;
        inRange[i] <== geLo[i].out * leHi[i].out;
        elig[i] <== active[i] * inRange[i];
        (1 - hasWinner) * elig[i] === 0;

        lt[i] = LessThan(64);
        lt[i].in[0] <== values[i];
        lt[i].in[1] <== winValue;
        gt[i] = LessThan(64);
        gt[i].in[0] <== winValue;
        gt[i].in[1] <== values[i];
        beats[i] <== gt[i].out + isLowest * (lt[i].out - gt[i].out);

        var later = 0;
        for (var j = i + 1; j < N; j++) later += isW[j];
        earlierTie[i] <== later * (1 - lt[i].out - gt[i].out);
        loser[i] <== elig[i] * (1 - isW[i]);
        loser[i] * (beats[i] + earlierTie[i]) === 0;

        isWhas[i] <== isW[i] * hasWinner;
        isWhas[i] * (values[i] - winValue) === 0;
        isWhas[i] * (1 - elig[i]) === 0;
    }
}

// V2 Settle(N) with the winner logic delegated to AuctionCore.
// Outputs are V2's (hSet, hClaim). Commitments stay Poseidon2(value, salt), the V2
// form, so the 29 V2 fixtures apply. V3 sale bids use Poseidon3(DOM_BID, ...) in
// SaleSettle; that statement is not this wrapper.
// n is 5 bits and n <= N. room is bound with the V2 squaring constraint.
template SettleCompat(N) {
    signal input commits[N];
    signal input n;
    signal input lo;
    signal input hi;
    signal input rule;
    signal input hasWinner;
    signal input winner;
    signal input winValue;
    signal input room;
    signal input values[N];
    signal input salts[N];
    signal output hSet;
    signal output hClaim;

    component setHash = Poseidon(N);
    for (var i = 0; i < N; i++) setHash.inputs[i] <== commits[i];
    hSet <== setHash.out;

    component claimHash = Poseidon(8);
    claimHash.inputs[0] <== n;
    claimHash.inputs[1] <== lo;
    claimHash.inputs[2] <== hi;
    claimHash.inputs[3] <== rule;
    claimHash.inputs[4] <== hasWinner;
    claimHash.inputs[5] <== winner;
    claimHash.inputs[6] <== winValue;
    claimHash.inputs[7] <== room;
    hClaim <== claimHash.out;

    component nBits = Num2Bits(5);
    nBits.in <== n;
    signal nCap <== N;
    component nCapB = Num2Bits(5);
    nCapB.in <== nCap;
    component nMax = LessEqThan(5);
    nMax.in[0] <== n;
    nMax.in[1] <== nCap;
    nMax.out === 1;

    component open[N];
    component activeLt[N];
    signal active[N];
    for (var i = 0; i < N; i++) {
        open[i] = Poseidon(2);
        open[i].inputs[0] <== values[i];
        open[i].inputs[1] <== salts[i];
        activeLt[i] = LessThan(5);
        activeLt[i].in[0] <== i;
        activeLt[i].in[1] <== n;
        active[i] <== activeLt[i].out;
        active[i] * (open[i].out - commits[i]) === 0;
    }

    component core = AuctionCore(N);
    for (var i = 0; i < N; i++) {
        core.values[i] <== values[i];
        core.active[i] <== active[i];
    }
    core.lo <== lo;
    core.hi <== hi;
    core.rule <== rule;
    core.hasWinner <== hasWinner;
    core.winner <== winner;
    core.winValue <== winValue;

    // Keep the one-hot output in the constraint system of this wrapper.
    signal oneHot[N];
    var sumW = 0;
    for (var i = 0; i < N; i++) {
        oneHot[i] <== core.isW[i];
        sumW += oneHot[i];
    }
    sumW === 1;

    signal roomSq <== room * room;
}
