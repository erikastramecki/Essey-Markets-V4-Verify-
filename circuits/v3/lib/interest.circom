pragma circom 2.1.6;

include "circomlib/circuits/bitify.circom";
include "circomlib/circuits/comparators.circom";
include "divrem.circom";

// A §5.3. Mirrors essey_sui::interest::owed(principal, rate_bps, 0, floor(term_ms/1000)).
// owed = principal + ceil(principal * rate_bps * term_s / (10000 * 31536000))
// term_s = floor(term_ms / 1000). term_ms <= 90 days. rate_bps <= 10000.
// Move saturates at u64::MAX. This gadget does not: Num2Bits(64)(owed) makes an
// overflowing debt unprovable, which is stricter than clipping the amount owed.
//
// Every LessEqThan input is a same-template Num2Bits at that comparator's width.
// DivRem's own LessThan inputs are ranged inside DivRem (main's template).
// q*den+r bit budget, both <= 252:
//   term:    bits(q)=64, bits(den)=64, sum 128. den is the constant 1000.
//   ceiling: bits(q)=96, bits(den)=96, sum 192. den is 315360000000 < 2^39.
// term_s is also < 2^23 (7_776_000 seconds). A wrapped remainder p-k would
// otherwise inflate term_s by up to floor((2^64-1000)/1000) ≈ 1.844e16 seconds.
template Interest() {
    signal input principal;
    signal input rate_bps;
    signal input term_ms;
    signal input q_term;
    signal input r_term;
    signal input q_intr;
    signal input r_intr;
    signal output owed;
    signal output term_s;

    component pb = Num2Bits(64);
    pb.in <== principal;

    component rb = Num2Bits(14);
    rb.in <== rate_bps;
    signal rateMax <== 10000;
    component rateMaxB = Num2Bits(14);
    rateMaxB.in <== rateMax;
    component rle = LessEqThan(14);
    rle.in[0] <== rate_bps;
    rle.in[1] <== rateMax;
    rle.out === 1;

    component tb = Num2Bits(64);
    tb.in <== term_ms;
    signal termMax <== 7776000000;
    component termMaxB = Num2Bits(64);
    termMaxB.in <== termMax;
    component maxT = LessEqThan(64);
    maxT.in[0] <== term_ms;
    maxT.in[1] <== termMax;
    maxT.out === 1;

    signal den1 <== 1000;
    component den1B = Num2Bits(64);
    den1B.in <== den1;
    component qTermB = Num2Bits(64);
    qTermB.in <== q_term;
    component rTermB = Num2Bits(64);
    rTermB.in <== r_term;
    component termSBits = Num2Bits(23);
    termSBits.in <== q_term;

    component d1 = DivRem(64);
    d1.num <== term_ms;
    d1.den <== den1;
    d1.q <== q_term;
    d1.r <== r_term;
    term_s <== q_term;

    signal t1 <== principal * rate_bps;
    signal num <== t1 * term_s;
    signal numAdj <== num + 315360000000 - 1;

    signal den2 <== 315360000000;
    component den2B = Num2Bits(96);
    den2B.in <== den2;
    component qIntrB = Num2Bits(96);
    qIntrB.in <== q_intr;
    component rIntrB = Num2Bits(96);
    rIntrB.in <== r_intr;

    component d2 = DivRem(96);
    d2.num <== numAdj;
    d2.den <== den2;
    d2.q <== q_intr;
    d2.r <== r_intr;

    owed <== principal + q_intr;
    component ob = Num2Bits(64);
    ob.in <== owed;
}
