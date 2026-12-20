/// D2 and D3 for `outer::inner_digest`, a chain of three hashes over the 34 words of the inner ciphertext. Only
/// the first input starts with a tag. The second and third start with the hash before them, so their separation
/// from the tagged inputs of length 16 and 5 needs a Poseidon output to differ from those tags. That is a property
/// asked of the hash and is assumed here.
module essey_v4_digest_specs::inner;

use essey_v4::{domains, outer};
use sui::poseidon::poseidon_bn254;

#[mode(spec), ext(spec_only)]
use prover::prover::{ensures, requires};

#[ext(pure)]
public(package) fun inner_a_input(c1: &vector<u256>): vector<u256> {
    vector[
        7310313288124216427, c1[0], c1[1], c1[2], c1[3], c1[4], c1[5], c1[6], c1[7], c1[8], c1[9], c1[10], c1[11],
        c1[12], c1[13], c1[14],
    ]
}

#[ext(pure)]
fun inner_b_input(h_a: u256, c1: &vector<u256>): vector<u256> {
    vector[
        h_a, c1[15], c1[16], c1[17], c1[18], c1[19], c1[20], c1[21], c1[22], c1[23], c1[24], c1[25], c1[26], c1[27],
        c1[28], c1[29],
    ]
}

#[ext(pure)]
fun inner_c_input(h_b: u256, c1: &vector<u256>): vector<u256> {
    vector[h_b, c1[30], c1[31], c1[32], c1[33]]
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::outer::inner_digest))]
fun inner_digest_spec(c1: &vector<u256>): u256 {
    requires(c1.length() >= 34);
    let h = outer::inner_digest(c1);
    let a = inner_a_input(c1);
    let h_a = poseidon_bn254(&a);
    let b = inner_b_input(h_a, c1);
    let h_b = poseidon_bn254(&b);
    let c = inner_c_input(h_b, c1);
    ensures(h == poseidon_bn254(&c));
    ensures(a.length() == 16 && b.length() == 16 && c.length() == 5);
    ensures(a[0] == domains::dom_v4k() && b[0] == h_a && c[0] == h_b);
    h
}

#[mode(spec), ext(spec(prove))]
fun inner_bound_spec(h_a: u256, h_b: u256, c1: &vector<u256>, h_a2: u256, h_b2: u256, c2: &vector<u256>) {
    requires(inner_a_input(c1) == inner_a_input(c2));
    requires(inner_b_input(h_a, c1) == inner_b_input(h_a2, c2));
    requires(inner_c_input(h_b, c1) == inner_c_input(h_b2, c2));
    ensures(h_a == h_a2 && h_b == h_b2);
    ensures(c1[0] == c2[0] && c1[1] == c2[1] && c1[2] == c2[2] && c1[3] == c2[3] && c1[4] == c2[4]);
    ensures(c1[5] == c2[5] && c1[6] == c2[6] && c1[7] == c2[7] && c1[8] == c2[8] && c1[9] == c2[9]);
    ensures(c1[10] == c2[10] && c1[11] == c2[11] && c1[12] == c2[12] && c1[13] == c2[13] && c1[14] == c2[14]);
    ensures(c1[15] == c2[15] && c1[16] == c2[16] && c1[17] == c2[17] && c1[18] == c2[18] && c1[19] == c2[19]);
    ensures(c1[20] == c2[20] && c1[21] == c2[21] && c1[22] == c2[22] && c1[23] == c2[23] && c1[24] == c2[24]);
    ensures(c1[25] == c2[25] && c1[26] == c2[26] && c1[27] == c2[27] && c1[28] == c2[28] && c1[29] == c2[29]);
    ensures(c1[30] == c2[30] && c1[31] == c2[31] && c1[32] == c2[32] && c1[33] == c2[33]);
}
