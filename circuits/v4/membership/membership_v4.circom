pragma circom 2.2.2;

include "circomlib/circuits/poseidon.circom";
include "circomlib/circuits/eddsaposeidon.circom";
include "circomlib/circuits/babyjub.circom";
include "circomlib/circuits/comparators.circom";
include "circomlib/circuits/bitify.circom";

// Membership v4 (V4-3, H9). NOT KEYED. The key comes from the batch-3 2^18 ceremony.
//
// Statement: the prover holds (secret, nullSecret) and an issuer signature over
// Poseidon(DOM_MCRED, commit, expiry, epoch, role) with horizon_ms < expiry, and tag and ctx are the hashes below.
// `expiry` is a private input. No public lane depends on it.
//
// Public lanes, in this order: tag, ctx, horizon_ms, epoch, issuerAx, issuerAy, nonce.
// Seven public inputs, under Sui's Groth16 cap of 8.
//
// horizon_ms is never a caller's value. Move builds it from the clock: the end of the clock's hour or of the next
// one (move/v4/membership/sources/membership.move, `horizons`). Both are later than the clock, so
// horizon_ms < expiry gives clock < expiry.
//
// commit = Poseidon(DOM_MCOMMIT, secret, nullSecret)
// tag    = Poseidon(DOM_MTAG, nullSecret, roomLo, roomHi, nonce)
// ctx    = Poseidon(DOM_MCTX, domain, roomLo, roomHi, bindLo, bindHi)
//   domain 1 = SENDER: bind = the transaction sender's 32-byte address
//   domain 2 = SPEND:  bind = n0 as 32 bytes big-endian
//   domain 3 = KEEPER: bind = the transaction sender, room = the keeper registry id
// Move rebuilds ctx, so a proof for one domain is not a proof for another.
//
// The issuer signs the role, not the domain. `role` is a private witness: 0 MEMBER when domain is 1 or 2,
// 1 KEEPER when domain is 3, so a member credential proves no keeper pass.
//
// Ranges: expiry, horizon_ms and epoch are u64 by Num2Bits(64). The one comparison, LessThan(64), has both inputs
// checked at its own width, so no field element near p passes as a small integer (the v3 SP-08 rule,
// circuits/v3/membership/membership.circom:26-30). domain and role are checked at width 8 before LessThan(8).

// ess4/mcommit
function DOM_MCOMMIT() {
    return 31397556496005253160862837108;
}

// ess4/mcred
function DOM_MCRED() {
    return 479088691650470782068068;
}

// ess4/mtag
function DOM_MTAG() {
    return 1871440201759652602215;
}

// ess4/mctx
function DOM_MCTX() {
    return 1871440201759651492984;
}

template MembershipV4() {
    signal input tag;
    signal input ctx;
    signal input horizon_ms;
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
    signal input expiry;

    component commit = Poseidon(3);
    commit.inputs[0] <== DOM_MCOMMIT();
    commit.inputs[1] <== secret;
    commit.inputs[2] <== nullSecret;

    component msg = Poseidon(5);
    msg.inputs[0] <== DOM_MCRED();
    msg.inputs[1] <== commit.out;
    msg.inputs[2] <== expiry;
    msg.inputs[3] <== epoch;
    msg.inputs[4] <== role;

    // circomlib's verifier does not check that R8 is on the curve.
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

    component t = Poseidon(5);
    t.inputs[0] <== DOM_MTAG();
    t.inputs[1] <== nullSecret;
    t.inputs[2] <== roomLo;
    t.inputs[3] <== roomHi;
    t.inputs[4] <== nonce;
    tag === t.out;

    // Exact set {1, 2, 3}, not a range.
    signal domainGap;
    domainGap <== (domain - 1) * (domain - 2);
    domainGap * (domain - 3) === 0;

    // 0 < domain < 4, both sides of each LessThan(8) range-checked at width 8.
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

    component expiryBits = Num2Bits(64);
    expiryBits.in <== expiry;
    component horizonBits = Num2Bits(64);
    horizonBits.in <== horizon_ms;
    component epochBits = Num2Bits(64);
    epochBits.in <== epoch;

    // V4-3: strict. expiry == horizon_ms has no witness.
    component notExpired = LessThan(64);
    notExpired.in[0] <== horizon_ms;
    notExpired.in[1] <== expiry;
    notExpired.out === 1;

    component c = Poseidon(6);
    c.inputs[0] <== DOM_MCTX();
    c.inputs[1] <== domain;
    c.inputs[2] <== roomLo;
    c.inputs[3] <== roomHi;
    c.inputs[4] <== bindLo;
    c.inputs[5] <== bindHi;
    ctx === c.out;
}

component main { public [tag, ctx, horizon_ms, epoch, issuerAx, issuerAy, nonce] } = MembershipV4();
