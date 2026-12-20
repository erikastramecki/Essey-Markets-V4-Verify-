/// M4: a consume variant returns only for a pass of its own class. Each clause reads "if the call returns, then".
/// That it returns for every pass of the class is a Lean theorem in `lean/Proofs/MembershipPass.lean`: the
/// prover refuses an abort condition on a spec that names no target.
/// `Membership` has private fields and the package has no spec accessor, so each spec builds the pass with the
/// package's own `#[test_only]` constructors and states the class over the constructor's arguments.
/// `mint_for_testing` gives every pass without a seal context; `mint_seal_for_testing` gives domain 4, no `n0`.
module essey_v4_membership_specs::consume;

use essey_v4_membership::membership::{Self, SealContext};

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

#[mode(spec), ext(spec(prove, ignore_abort))]
fun consume_class(tag: u256, room: ID, domain: u8, role: u8, n0: Option<u256>, nonce: u256): (u256, ID) {
    let (t, r) = membership::consume(membership::mint_for_testing(tag, room, domain, role, n0, nonce));
    ensures(role == 0);
    ensures(domain != 4);
    ensures(n0.is_none());
    ensures(nonce == 0);
    ensures(t == tag);
    ensures(r == room);
    (t, r)
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun consume_for_deposit_class(
    tag: u256,
    room: ID,
    domain: u8,
    role: u8,
    n0: Option<u256>,
    nonce: u256,
): (u256, ID) {
    let (t, r) = membership::consume_for_deposit(membership::mint_for_testing(tag, room, domain, role, n0, nonce));
    ensures(role == 0);
    ensures(domain != 4);
    ensures(n0.is_none());
    ensures(t == tag);
    ensures(r == room);
    (t, r)
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun consume_for_spend_class(
    tag: u256,
    room: ID,
    domain: u8,
    role: u8,
    n0: Option<u256>,
    nonce: u256,
    spend_n0: u256,
): (u256, ID) {
    let (t, r) = membership::consume_for_spend(
        membership::mint_for_testing(tag, room, domain, role, n0, nonce),
        spend_n0,
    );
    ensures(role == 0);
    ensures(n0 == option::some(spend_n0));
    ensures(nonce == 0);
    ensures(t == tag);
    ensures(r == room);
    (t, r)
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun consume_for_keeper_class(
    tag: u256,
    room: ID,
    domain: u8,
    role: u8,
    n0: Option<u256>,
    nonce: u256,
    registry: ID,
): u256 {
    let t = membership::consume_for_keeper(
        membership::mint_for_testing(tag, room, domain, role, n0, nonce),
        registry,
    );
    ensures(role == 1);
    ensures(domain == 3);
    ensures(room == registry);
    ensures(n0.is_none());
    ensures(nonce == 0);
    ensures(t == tag);
    t
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun consume_for_keeper_read_class(
    tag: u256,
    room: ID,
    domain: u8,
    role: u8,
    n0: Option<u256>,
    nonce: u256,
    registry: ID,
) {
    membership::consume_for_keeper_read(membership::mint_for_testing(tag, room, domain, role, n0, nonce), registry);
    ensures(role == 1);
    ensures(domain == 3);
    ensures(room == registry);
    ensures(n0.is_none());
    ensures(nonce != 0);
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun consume_for_seal_class(tag: u256, seal: SealContext, role: u8, nonce: u256, expected: SealContext): (u256, ID) {
    let (t, r) = membership::consume_for_seal(membership::mint_seal_for_testing(tag, seal, role, nonce), expected);
    ensures(role == 0);
    ensures(seal == expected);
    ensures(t == tag);
    (t, r)
}

/// A pass with no seal context is never a seal pass.
#[mode(spec), ext(spec(prove, ignore_abort))]
fun consume_for_seal_refuses_unsealed(
    tag: u256,
    room: ID,
    domain: u8,
    role: u8,
    n0: Option<u256>,
    nonce: u256,
    expected: SealContext,
): (u256, ID) {
    let (t, r) = membership::consume_for_seal(
        membership::mint_for_testing(tag, room, domain, role, n0, nonce),
        expected,
    );
    ensures(false);
    (t, r)
}

/// A seal pass is refused by the five other variants.
#[mode(spec), ext(spec(prove, ignore_abort))]
fun consume_refuses_seal(tag: u256, seal: SealContext, role: u8, nonce: u256): (u256, ID) {
    let (t, r) = membership::consume(membership::mint_seal_for_testing(tag, seal, role, nonce));
    ensures(false);
    (t, r)
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun consume_for_deposit_refuses_seal(tag: u256, seal: SealContext, role: u8, nonce: u256): (u256, ID) {
    let (t, r) = membership::consume_for_deposit(membership::mint_seal_for_testing(tag, seal, role, nonce));
    ensures(false);
    (t, r)
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun consume_for_spend_refuses_seal(
    tag: u256,
    seal: SealContext,
    role: u8,
    nonce: u256,
    spend_n0: u256,
): (u256, ID) {
    let (t, r) = membership::consume_for_spend(membership::mint_seal_for_testing(tag, seal, role, nonce), spend_n0);
    ensures(false);
    (t, r)
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun consume_for_keeper_refuses_seal(tag: u256, seal: SealContext, role: u8, nonce: u256, registry: ID): u256 {
    let out = membership::consume_for_keeper(membership::mint_seal_for_testing(tag, seal, role, nonce), registry);
    ensures(false);
    out
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun consume_for_keeper_read_refuses_seal(tag: u256, seal: SealContext, role: u8, nonce: u256, registry: ID) {
    membership::consume_for_keeper_read(membership::mint_seal_for_testing(tag, seal, role, nonce), registry);
    ensures(false);
}
