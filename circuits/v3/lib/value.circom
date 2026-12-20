pragma circom 2.1.6;

include "circomlib/circuits/bitify.circom";
include "circomlib/circuits/comparators.circom";
include "divrem.circom";

// 10^e for e in 0..maxE. One-hot on the exponent.
template Pow10(maxE) {
    signal input e;
    signal output out;

    var POWS[37];
    POWS[0] = 1;
    for (var i = 1; i < 37; i++) POWS[i] = POWS[i - 1] * 10;

    component eq[maxE + 1];
    signal term[maxE + 1];
    var sum = 0;
    for (var i = 0; i <= maxE; i++) {
        eq[i] = IsEqual();
        eq[i].in[0] <== e;
        eq[i].in[1] <== i;
        term[i] <== eq[i].out * POWS[i];
        sum += eq[i].out;
    }
    sum === 1;

    var acc = 0;
    for (var i = 0; i <= maxE; i++) acc += term[i];
    out <== acc;
}

// v = floor(amount * price * 10^l_dec / 10^(c_dec+expo)).
// The equation is that single division: n = q*powD + r, 0 <= r < powD.
// Width budget for every c_dec, l_dec, expo in 0..18:
//   n = amount*price*10^l_dec < 2^188 < p.
//   Up (l_dec >= c_dec+expo, so powD = 10^(c+e) <= 10^18 < 2^60):
//     q < 2^188. bits(q)+bits(powD) = 188+60 = 248 <= 252.
//     A field wrap needs q ≈ p/powD > 2^194, which Num2Bits(188) rejects.
//   Down (powD >= 10^(l_dec+1), powD <= 10^36 < 2^120):
//     honest q < 2^128. bits(q)+bits(powD) = 128+120 = 248 <= 252.
//     q*powD + r < 2^248 + 2^120 < p.
//     The wrap quotient is at least ~2^134, so the 128-bit bound rejects it.
template ValueAt() {
    signal input amount;
    signal input price;
    signal input c_dec;
    signal input l_dec;
    signal input expo;
    signal input q;
    signal input r;
    signal output v;

    component decC = Num2Bits(5);
    decC.in <== c_dec;
    component decL = Num2Bits(5);
    decL.in <== l_dec;
    component decE = Num2Bits(5);
    decE.in <== expo;
    signal decMax <== 18;
    component decMaxB = Num2Bits(5);
    decMaxB.in <== decMax;
    component leC = LessEqThan(5);
    leC.in[0] <== c_dec;
    leC.in[1] <== decMax;
    leC.out === 1;
    component leL = LessEqThan(5);
    leL.in[0] <== l_dec;
    leL.in[1] <== decMax;
    leL.out === 1;
    component leE = LessEqThan(5);
    leE.in[0] <== expo;
    leE.in[1] <== decMax;
    leE.out === 1;

    signal cPlus <== c_dec + expo;
    component cPlusB = Num2Bits(6);
    cPlusB.in <== cPlus;
    signal sumMax <== 36;
    component sumMaxB = Num2Bits(6);
    sumMaxB.in <== sumMax;
    component cPlusLe = LessEqThan(6);
    cPlusLe.in[0] <== cPlus;
    cPlusLe.in[1] <== sumMax;
    cPlusLe.out === 1;
    component l6 = Num2Bits(6);
    l6.in <== l_dec;

    component up = LessEqThan(6);
    up.in[0] <== cPlus;
    up.in[1] <== l_dec;

    component powL = Pow10(18);
    powL.e <== l_dec;
    component powD = Pow10(36);
    powD.e <== cPlus;

    component amtB = Num2Bits(64);
    amtB.in <== amount;
    component pxB = Num2Bits(64);
    pxB.in <== price;
    signal n1 <== amount * price;
    signal n <== n1 * powL.out;

    component qB = Num2Bits(188);
    qB.in <== q;
    signal qDown <== (1 - up.out) * q;
    component qDownB = Num2Bits(128);
    qDownB.in <== qDown;
    // On the up arm powD = 10^(c+e) <= 10^18 < 2^60.
    signal denUp <== up.out * powD.out;
    component denUpB = Num2Bits(60);
    denUpB.in <== denUp;

    component rB = Num2Bits(120);
    rB.in <== r;
    component denB = Num2Bits(120);
    denB.in <== powD.out;
    component rLt = LessThan(120);
    rLt.in[0] <== r;
    rLt.in[1] <== powD.out;
    rLt.out === 1;

    n === q * powD.out + r;
    v <== q;
}

// floor(value * 10^(c_dec+expo) / (price * 10^l_dec)).
// Width budget (value and price are u64, decimals and expo are 0..18):
//   Numerator arm (c_dec+expo >= l_dec): num = value*10^shift < 2^184,
//     den = price < 2^64, q < 2^184. bits(q)+bits(den) = 184+64 = 248 <= 252.
//   Denominator arm: num = value < 2^64, den = price*10^shift < 2^124, q < 2^64.
//     bits(q)+bits(den) = 64+124 = 188 <= 252.
//   In both arms q*den + r < 2^248 + 2^124 < p.
template CollFor() {
    signal input value;
    signal input price;
    signal input c_dec;
    signal input l_dec;
    signal input expo;
    signal input q;
    signal input r;
    signal output out;

    component decC = Num2Bits(5);
    decC.in <== c_dec;
    component decL = Num2Bits(5);
    decL.in <== l_dec;
    component decE = Num2Bits(5);
    decE.in <== expo;
    signal decMax <== 18;
    component decMaxB = Num2Bits(5);
    decMaxB.in <== decMax;
    component leC = LessEqThan(5);
    leC.in[0] <== c_dec;
    leC.in[1] <== decMax;
    leC.out === 1;
    component leL = LessEqThan(5);
    leL.in[0] <== l_dec;
    leL.in[1] <== decMax;
    leL.out === 1;
    component leE = LessEqThan(5);
    leE.in[0] <== expo;
    leE.in[1] <== decMax;
    leE.out === 1;

    signal cPlus <== c_dec + expo;
    component cPlusB = Num2Bits(6);
    cPlusB.in <== cPlus;
    signal sumMax <== 36;
    component sumMaxB = Num2Bits(6);
    sumMaxB.in <== sumMax;
    component cPlusLe = LessEqThan(6);
    cPlusLe.in[0] <== cPlus;
    cPlusLe.in[1] <== sumMax;
    cPlusLe.out === 1;
    component l6 = Num2Bits(6);
    l6.in <== l_dec;

    component scale = LessEqThan(6);
    scale.in[0] <== l_dec;
    scale.in[1] <== cPlus;
    signal upShift <== scale.out * (cPlus - l_dec);
    signal downShift <== (1 - scale.out) * (l_dec - cPlus);
    component upB = Num2Bits(6);
    upB.in <== upShift;
    component downB = Num2Bits(6);
    downB.in <== downShift;

    component powUp = Pow10(36);
    powUp.e <== upShift;
    component powDown = Pow10(18);
    powDown.e <== downShift;

    component valB = Num2Bits(64);
    valB.in <== value;
    component pxB = Num2Bits(64);
    pxB.in <== price;

    component qB = Num2Bits(184);
    qB.in <== q;
    signal qDown <== (1 - scale.out) * q;
    component qDownB = Num2Bits(64);
    qDownB.in <== qDown;

    signal num <== value * powUp.out;
    signal den <== price * powDown.out;
    component rB = Num2Bits(124);
    rB.in <== r;
    component denB = Num2Bits(124);
    denB.in <== den;
    component rLt = LessThan(124);
    rLt.in[0] <== r;
    rLt.in[1] <== den;
    rLt.out === 1;

    num === q * den + r;
    out <== q;
}

// owed * 10000 > v * liq_bps.
// v < 2^188 (ValueAt up arm), liq_bps <= 10000, so the right side is < 2^202.
// owed < 2^64, so the left side is < 2^78. Both are ranged to 202 bits.
template OverLine() {
    signal input v;
    signal input owed;
    signal input liq_bps;
    signal output over;

    component vB = Num2Bits(188);
    vB.in <== v;
    component owedB = Num2Bits(64);
    owedB.in <== owed;
    component bpsB = Num2Bits(14);
    bpsB.in <== liq_bps;
    signal bpsMax <== 10000;
    component bpsMaxB = Num2Bits(14);
    bpsMaxB.in <== bpsMax;
    component bpsLe = LessEqThan(14);
    bpsLe.in[0] <== liq_bps;
    bpsLe.in[1] <== bpsMax;
    bpsLe.out === 1;

    signal left <== owed * 10000;
    signal right <== v * liq_bps;
    component leftB = Num2Bits(202);
    leftB.in <== left;
    component rightB = Num2Bits(202);
    rightB.in <== right;
    component gt = GreaterThan(202);
    gt.in[0] <== left;
    gt.in[1] <== right;
    over <== gt.out;
}

// min(a, b) with both inputs < 2^184. collFor.out is not narrowed to 64 bits:
// a price crash produces a seize quotient above 2^64, and 18-decimal collateral
// can reach about 2^184. 184 + 64 <= 252 on the division that produces a.
template Min184() {
    signal input a;
    signal input b;
    signal output out;

    component aB = Num2Bits(184);
    aB.in <== a;
    component bB = Num2Bits(184);
    bB.in <== b;
    component lt = LessThan(184);
    lt.in[0] <== a;
    lt.in[1] <== b;
    out <== lt.out * (a - b) + b;
}
