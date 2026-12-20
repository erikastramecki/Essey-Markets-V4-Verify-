pragma circom 2.2.2;

include "circomlib/circuits/poseidon.circom";
include "circomlib/circuits/eddsaposeidon.circom";
include "circomlib/circuits/babyjub.circom";
include "circomlib/circuits/comparators.circom";
include "circomlib/circuits/bitify.circom";

// Membership v3, kind 30. TESTNET-DEV single-party. NOT A CEREMONY. NOT FOR VALUE.
//
// Public lanes, in this order: tag, ctx, expiry, epoch, issuerAx, issuerAy, nonce.
// Seven public inputs, under Sui's Groth16 cap of 8 (SP-01).
//
// ctx = Poseidon(domain, roomLo, roomHi, bindLo, bindHi), arity 5.
//   domain 1 = SENDER: bind = the transaction sender's 32-byte address
//   domain 2 = SPEND:  bind = n0 as 32 bytes big-endian
//   domain 3 = KEEPER: bind = the transaction sender, room = the keeper registry id
// Move rebuilds ctx, so a proof for one domain is not a proof for another.
// B §7.1 pins the set with t <== (domain-1)*(domain-2); t*(domain-3) === 0.
//
// msg = Poseidon(commit, expiry, epoch, role) (design decision 0067 §11, 0070-2). The issuer
// signs the role, not the domain. `role` is a private witness: 0 MEMBER when domain is 1
// or 2, 1 KEEPER when domain is 3, so a member credential proves no keeper pass.
// Move still takes the role from PassKey, which the proof cannot swap.
//
// SP-08 (after an earlier review): every LessThan input is Num2Bits-checked at
// that comparator's width. Without that, a field element p-k passes LessThan as if
// it were a small non-negative integer. Expiry and epoch are u64 values, so each is
// checked with LessThan(128) against 2^64 after Num2Bits(128) on both sides.
// Raw LessThan(128) accepts (p-254) < 2^64; the range check does not.
template Membership() {
    signal input tag;
    signal input ctx;
    signal input expiry;
    signal input epoch;
    signal input issuerAx;
    signal input issuerAy;
    signal input nonce;

    signal input secret;
    signal input nullSecret;
    signal input roomLo;
    signal input roomHi;
    signal input domain;
    signal input bindLo;
    signal input bindHi;
    signal input sigR8x;
    signal input sigR8y;
    signal input sigS;
    signal input role;

    component commit = Poseidon(2);
    commit.inputs[0] <== secret;
    commit.inputs[1] <== nullSecret;

    component msg = Poseidon(4);
    msg.inputs[0] <== commit.out;
    msg.inputs[1] <== expiry;
    msg.inputs[2] <== epoch;
    msg.inputs[3] <== role;

    // P1(b): circomlib's verifier does not check that R8 is on the curve.
    component r8 = BabyCheck();
    r8.x <== sigR8x;
    r8.y <== sigR8y;

    // Gate 2: constant 1, never a witness. circomlib gates every check on `enabled`.
    component sig = EdDSAPoseidonVerifier();
    sig.enabled <== 1;
    sig.Ax <== issuerAx;
    sig.Ay <== issuerAy;
    sig.S <== sigS;
    sig.R8x <== sigR8x;
    sig.R8y <== sigR8y;
    sig.M <== msg.out;

    component t = Poseidon(4);
    t.inputs[0] <== nullSecret;
    t.inputs[1] <== roomLo;
    t.inputs[2] <== roomHi;
    t.inputs[3] <== nonce;
    tag === t.out;

    // B §7.1. Exact set {1, 2, 3}, not a range.
    signal domainGap;
    domainGap <== (domain - 1) * (domain - 2);
    domainGap * (domain - 3) === 0;

    // 0 < domain < 4, both sides of each LessThan(8) range-checked at width 8.
    // p-1 satisfies raw LessThan(8) against 4. Num2Bits(8) rejects it.
    signal zero;
    zero <== 0;
    signal domainLimit;
    domainLimit <== 4;
    component domainBits = Num2Bits(8);
    domainBits.in <== domain;
    component zeroBits = Num2Bits(8);
    zeroBits.in <== zero;
    component domainLimitBits = Num2Bits(8);
    domainLimitBits.in <== domainLimit;
    component domainAboveZero = LessThan(8);
    domainAboveZero.in[0] <== zero;
    domainAboveZero.in[1] <== domain;
    domainAboveZero.out === 1;
    component domainBelowFour = LessThan(8);
    domainBelowFour.in[0] <== domain;
    domainBelowFour.in[1] <== domainLimit;
    domainBelowFour.out === 1;

    // role is 0 or 1, and it is 1 exactly when domain is 3.
    component domainIsKeeper = IsZero();
    domainIsKeeper.in <== domain - 3;
    signal keeper;
    keeper <== domainIsKeeper.out;
    role === keeper;
    signal roleLimit;
    roleLimit <== 2;
    component roleBits = Num2Bits(8);
    roleBits.in <== role;
    component roleLimitBits = Num2Bits(8);
    roleLimitBits.in <== roleLimit;
    component roleBelowTwo = LessThan(8);
    roleBelowTwo.in[0] <== role;
    roleBelowTwo.in[1] <== roleLimit;
    roleBelowTwo.out === 1;

    // expiry and epoch are u64. Width 128, bound 2^64.
    // Measured: LessThan(128) of (p-254) against 2^64 returns 1. Num2Bits(128) rejects p-254.
    signal u64Bound;
    u64Bound <== 18446744073709551616;
    component u64BoundBits = Num2Bits(128);
    u64BoundBits.in <== u64Bound;
    component expiryBits = Num2Bits(128);
    expiryBits.in <== expiry;
    component expiryInU64 = LessThan(128);
    expiryInU64.in[0] <== expiry;
    expiryInU64.in[1] <== u64Bound;
    expiryInU64.out === 1;
    component epochBits = Num2Bits(128);
    epochBits.in <== epoch;
    component epochInU64 = LessThan(128);
    epochInU64.in[0] <== epoch;
    epochInU64.in[1] <== u64Bound;
    epochInU64.out === 1;

    component c = Poseidon(5);
    c.inputs[0] <== domain;
    c.inputs[1] <== roomLo;
    c.inputs[2] <== roomHi;
    c.inputs[3] <== bindLo;
    c.inputs[4] <== bindHi;
    ctx === c.out;
}

component main { public [tag, ctx, expiry, epoch, issuerAx, issuerAy, nonce] } = Membership();
