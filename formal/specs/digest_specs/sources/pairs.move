/// The two Merkle node hashes take no tag: each is Poseidon over exactly `[left, right]`. Their separation from
/// the tagged digests is by input length alone (2 against 4 or more), which is a property asked of the hash and
/// is assumed here.
module essey_v4_digest_specs::pairs;

use essey_v4::state_tree;
use essey_v4_pool::merkle_tree;
use sui::poseidon::poseidon_bn254;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

#[ext(pure)]
fun pair_input(left: u256, right: u256): vector<u256> { vector[left, right] }

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_pool::merkle_tree::hash_pair))]
fun pool_hash_pair_spec(left: u256, right: u256): u256 {
    let h = merkle_tree::hash_pair(left, right);
    let input = pair_input(left, right);
    ensures(h == poseidon_bn254(&input));
    ensures(input.length() == 2);
    h
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::state_tree::hash_pair))]
fun state_hash_pair_spec(left: u256, right: u256): u256 {
    let h = state_tree::hash_pair(left, right);
    let input = pair_input(left, right);
    ensures(h == poseidon_bn254(&input));
    ensures(input.length() == 2);
    h
}
