pragma circom 2.1.6;

include "circomlib/circuits/bitify.circom";
include "circomlib/circuits/comparators.circom";

// 2026-12-05-B §3.2 condition 1: the expiry/horizon lane of circuits/v4/membership/membership_v4.circom (stream
// V4B), its lines copied verbatim so the three boundary witnesses run without an issuer signature.
template Range64Lane() {
    signal input horizon_ms;
    signal input expiry;

    component expiryBits = Num2Bits(64);
    expiryBits.in <== expiry;
    component horizonBits = Num2Bits(64);
    horizonBits.in <== horizon_ms;

    // V4-3: strict. expiry == horizon_ms has no witness.
    component notExpired = LessThan(64);
    notExpired.in[0] <== horizon_ms;
    notExpired.in[1] <== expiry;
    notExpired.out === 1;
}

component main = Range64Lane();
