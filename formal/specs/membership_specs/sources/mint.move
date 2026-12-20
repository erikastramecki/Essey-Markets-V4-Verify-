/// M1, M2: the two functions that build a pass. A call that returns had canonical field arguments and a binding
/// of the right shape for its domain. That the proof verified under the key's current epoch and issuer key, and
/// what the returned pass holds, are Lean theorems over the same rendered functions, in
/// `lean/Proofs/MembershipMint.lean` (`Membership` has private fields and the package has no spec accessor).
module essey_v4_membership_specs::mint;

use essey_v4_membership::membership::{Self, Membership, PassKey, SealContext};
use sui::clock::Clock;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

const R: u256 = 21888242871839275222246405745257275088548364400416034343698204186575808495617;

#[mode(spec), ext(spec(prove, ignore_abort))]
fun from_proof_canonical(
    key: &PassKey,
    tag: u256,
    proof: vector<u8>,
    room: ID,
    n0: Option<u256>,
    nonce: u256,
    domain: u8,
    clock: &Clock,
    ctx: &TxContext,
): Membership {
    let m = membership::from_proof(key, tag, proof, room, n0, nonce, domain, clock, ctx);
    ensures(tag < R);
    ensures(nonce < R);
    ensures(domain == 1 || domain == 2 || domain == 3);
    ensures(n0.is_some() == (domain == 2));
    m
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun from_proof_seal_canonical(
    key: &PassKey,
    tag: u256,
    proof: vector<u8>,
    seal: SealContext,
    nonce: u256,
    clock: &Clock,
): Membership {
    let m = membership::from_proof_seal(key, tag, proof, seal, nonce, clock);
    ensures(tag < R);
    ensures(nonce < R);
    m
}
