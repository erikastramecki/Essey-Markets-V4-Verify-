/// Opaque summaries of natives (P4.1.1 "Natives are opaque"). No `prove`: the prover uses each as the meaning of
/// its target in callers, so no proof can depend on what Poseidon computes. Aborts follow the framework's checks.
module essey_v4_pool_specs::natives;

#[mode(spec), ext(spec_only)]
use prover::prover::asserts;
#[mode(spec), ext(spec_only)]
use prover::vector_iter::all;

const BN254_MAX: u256 =
    21888242871839275222246405745257275088548364400416034343698204186575808495617u256;

#[ext(pure)]
fun canonical(e: &u256): bool { *e < BN254_MAX }

#[mode(spec), ext(spec(target = sui::poseidon::poseidon_bn254))]
fun poseidon_bn254_spec(data: &vector<u256>): u256 {
    asserts(data.length() > 0);
    asserts(data.length() <= 16);
    asserts(all!<u256>(data, |e| canonical(e)));
    sui::poseidon::poseidon_bn254(data)
}
