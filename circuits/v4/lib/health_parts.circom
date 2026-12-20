pragma circom 2.1.6;

include "circomlib/circuits/bitify.circom";
include "circomlib/circuits/comparators.circom";
include "circomlib/circuits/poseidon.circom";
include "../../v3/lib/domains.circom";

// The helper templates of ../../v3/health/health.circom:15-108. That file ends in `component main`, so it cannot be
// included; do not include both in one compile.

function GRACE_S() {
    return 300;
}

function BASE8_X() {
    return 5299619240641551281634865583518297030282874472190772894086521144482721001553;
}

function BASE8_Y() {
    return 16950150798460657717958625567821834550301663161624707787222815936182638968203;
}

// in <= 10000.
template Bps10k() {
    signal input in;

    component b = Num2Bits(14);
    b.in <== in;
    signal cap <== 10000;
    component capB = Num2Bits(14);
    capB.in <== cap;
    component le = LessEqThan(14);
    le.in[0] <== in;
    le.in[1] <== cap;
    le.out === 1;
}

// Poseidon4(DOM_BLIND, collBlind, i, nonce).
template OutBlind(i) {
    signal input collBlind;
    signal input nonce;
    signal output out;

    component h = Poseidon(4);
    h.inputs[0] <== DOM_BLIND();
    h.inputs[1] <== collBlind;
    h.inputs[2] <== i;
    h.inputs[3] <== nonce;
    out <== h.out;
}

// early = time_s < maturity_s + GRACE_S. V3's Deadline also outputs `past`; HEARTBEAT reads `early` here, so the
// second maturity_s + GRACE_S belongs to DEFAULT alone (design default D-M12).
template DeadlineEarly() {
    signal input time_s;
    signal input maturity_s;
    signal output early;

    component tB = Num2Bits(64);
    tB.in <== time_s;
    component mB = Num2Bits(64);
    mB.in <== maturity_s;
    signal deadline <== maturity_s + GRACE_S();
    component dB = Num2Bits(65);
    dB.in <== deadline;
    component t65 = Num2Bits(65);
    t65.in <== time_s;

    component lt = LessThan(65);
    lt.in[0] <== time_s;
    lt.in[1] <== deadline;
    early <== lt.out;
}

// ok = (a + b <= cap) for three 14-bit rates.
template RateSumLe() {
    signal input a;
    signal input b;
    signal input cap;
    signal output ok;

    component aB = Num2Bits(14);
    aB.in <== a;
    component bB = Num2Bits(14);
    bB.in <== b;
    signal sum <== a + b;
    component sumB = Num2Bits(15);
    sumB.in <== sum;
    component capB = Num2Bits(15);
    capB.in <== cap;
    component le = LessEqThan(15);
    le.in[0] <== sum;
    le.in[1] <== cap;
    ok <== le.out;
}
