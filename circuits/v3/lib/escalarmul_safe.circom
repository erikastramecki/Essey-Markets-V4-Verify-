pragma circom 2.1.6;

include "circomlib/circuits/babyjub.circom";
include "circomlib/circuits/comparators.circom";
include "circomlib/circuits/montgomery.circom";

// MontgomeryAdd is unsound when x1 = x2 and y1 = y2: lambda is free and the
// sum can be anything. That case is point doubling. When x1 = x2 and y1 = -y2
// there is no affine sum, and the witness is rejected.
template MontgomeryAddSafe() {
    signal input in1[2];
    signal input in2[2];
    signal output out[2];

    var a = 168700;
    var d = 168696;
    var A = (2 * (a + d)) / (a - d);
    var B = 4 / (a - d);

    signal dx <== in2[0] - in1[0];
    signal dy <== in2[1] - in1[1];
    component sameX = IsZero();
    sameX.in <== dx;
    component sameY = IsZero();
    sameY.in <== dy;
    sameX.out * (1 - sameY.out) === 0;

    // dx + sameX is never 0, so the hint does not invert zero.
    signal lamda <-- dy * (1 - sameX.out) / (dx + sameX.out);
    lamda * dx === dy;
    sameX.out * lamda === 0;

    signal addX <== B * lamda * lamda - A - in1[0] - in2[0];
    signal addY <== lamda * (in1[0] - addX) - in1[1];

    component dbl = MontgomeryDouble();
    dbl.in[0] <== in1[0];
    dbl.in[1] <== in1[1];

    out[0] <== addX + sameX.out * (dbl.out[0] - addX);
    out[1] <== addY + sameX.out * (dbl.out[1] - addY);
}

template Mux2Safe() {
    signal input sel;
    signal input in[2][2];
    signal output out[2];

    out[0] <== (in[1][0] - in[0][0]) * sel + in[0][0];
    out[1] <== (in[1][1] - in[0][1]) * sel + in[0][1];
}

template BitMulSafe() {
    signal input sel;
    signal input dblIn[2];
    signal input addIn[2];
    signal output dblOut[2];
    signal output addOut[2];

    component doubler = MontgomeryDouble();
    component adder = MontgomeryAddSafe();
    component selector = Mux2Safe();

    sel ==> selector.sel;
    dblIn[0] ==> doubler.in[0];
    dblIn[1] ==> doubler.in[1];
    doubler.out[0] ==> adder.in1[0];
    doubler.out[1] ==> adder.in1[1];
    addIn[0] ==> adder.in2[0];
    addIn[1] ==> adder.in2[1];
    addIn[0] ==> selector.in[0][0];
    addIn[1] ==> selector.in[0][1];
    adder.out[0] ==> selector.in[1][0];
    adder.out[1] ==> selector.in[1][1];
    doubler.out[0] ==> dblOut[0];
    doubler.out[1] ==> dblOut[1];
    selector.out[0] ==> addOut[0];
    selector.out[1] ==> addOut[1];
}

template SegmentMulSafe(n) {
    signal input e[n];
    signal input p[2];
    signal output out[2];
    signal output dbl[2];

    component bits[n - 1];
    component e2m = Edwards2Montgomery();
    p[0] ==> e2m.in[0];
    p[1] ==> e2m.in[1];

    bits[0] = BitMulSafe();
    e2m.out[0] ==> bits[0].dblIn[0];
    e2m.out[1] ==> bits[0].dblIn[1];
    e2m.out[0] ==> bits[0].addIn[0];
    e2m.out[1] ==> bits[0].addIn[1];
    e[1] ==> bits[0].sel;

    for (var i = 1; i < n - 1; i++) {
        bits[i] = BitMulSafe();
        bits[i - 1].dblOut[0] ==> bits[i].dblIn[0];
        bits[i - 1].dblOut[1] ==> bits[i].dblIn[1];
        bits[i - 1].addOut[0] ==> bits[i].addIn[0];
        bits[i - 1].addOut[1] ==> bits[i].addIn[1];
        e[i + 1] ==> bits[i].sel;
    }

    bits[n - 2].dblOut[0] ==> dbl[0];
    bits[n - 2].dblOut[1] ==> dbl[1];

    component m2e = Montgomery2Edwards();
    bits[n - 2].addOut[0] ==> m2e.in[0];
    bits[n - 2].addOut[1] ==> m2e.in[1];

    component eadder = BabyAdd();
    m2e.out[0] ==> eadder.x1;
    m2e.out[1] ==> eadder.y1;
    -p[0] ==> eadder.x2;
    p[1] ==> eadder.y2;

    component lastSel = Mux2Safe();
    e[0] ==> lastSel.sel;
    eadder.xout ==> lastSel.in[0][0];
    eadder.yout ==> lastSel.in[0][1];
    m2e.out[0] ==> lastSel.in[1][0];
    m2e.out[1] ==> lastSel.in[1][1];
    lastSel.out[0] ==> out[0];
    lastSel.out[1] ==> out[1];
}

// Same window layout as circomlib EscalarMulAny. Additions use MontgomeryAddSafe.
template EscalarMulSafe(n) {
    signal input e[n];
    signal input p[2];
    signal output out[2];

    var nsegments = (n - 1) \ 148 + 1;
    var nlastsegment = n - (nsegments - 1) * 148;

    component segments[nsegments];
    component doublers[nsegments - 1];
    component m2e[nsegments - 1];
    component adders[nsegments - 1];
    component zeropoint = IsZero();
    zeropoint.in <== p[0];

    for (var s = 0; s < nsegments; s++) {
        var nseg = (s < nsegments - 1) ? 148 : nlastsegment;
        segments[s] = SegmentMulSafe(nseg);
        for (var i = 0; i < nseg; i++) {
            e[s * 148 + i] ==> segments[s].e[i];
        }
        if (s == 0) {
            segments[s].p[0] <== p[0] + (5299619240641551281634865583518297030282874472190772894086521144482721001553 - p[0]) * zeropoint.out;
            segments[s].p[1] <== p[1] + (16950150798460657717958625567821834550301663161624707787222815936182638968203 - p[1]) * zeropoint.out;
        } else {
            doublers[s - 1] = MontgomeryDouble();
            m2e[s - 1] = Montgomery2Edwards();
            adders[s - 1] = BabyAdd();
            segments[s - 1].dbl[0] ==> doublers[s - 1].in[0];
            segments[s - 1].dbl[1] ==> doublers[s - 1].in[1];
            doublers[s - 1].out[0] ==> m2e[s - 1].in[0];
            doublers[s - 1].out[1] ==> m2e[s - 1].in[1];
            m2e[s - 1].out[0] ==> segments[s].p[0];
            m2e[s - 1].out[1] ==> segments[s].p[1];
            if (s == 1) {
                segments[s - 1].out[0] ==> adders[s - 1].x1;
                segments[s - 1].out[1] ==> adders[s - 1].y1;
            } else {
                adders[s - 2].xout ==> adders[s - 1].x1;
                adders[s - 2].yout ==> adders[s - 1].y1;
            }
            segments[s].out[0] ==> adders[s - 1].x2;
            segments[s].out[1] ==> adders[s - 1].y2;
        }
    }

    if (nsegments == 1) {
        segments[0].out[0] * (1 - zeropoint.out) ==> out[0];
        segments[0].out[1] + (1 - segments[0].out[1]) * zeropoint.out ==> out[1];
    } else {
        adders[nsegments - 2].xout * (1 - zeropoint.out) ==> out[0];
        adders[nsegments - 2].yout + (1 - adders[nsegments - 2].yout) * zeropoint.out ==> out[1];
    }
}
