/// F5 (canonical inner text): `outer::matches` aborts for no input and is true only for a plaintext of exactly
/// 1088 bytes; `outer::inner_digest` returns a canonical field element.
module essey_v4_fault_specs::inner;

use essey_v3_config::domains::r;
use essey_v4::outer;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

#[mode(spec), ext(spec(prove, target = essey_v4::outer::matches))]
fun matches_spec(plain: &Option<vector<u8>>, h1: u256): bool {
    let ok = outer::matches(plain, h1);
    ensures(!ok || plain.is_some());
    ensures(!ok || plain.borrow().length() == 1088);
    ok
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::outer::inner_digest))]
fun inner_digest_spec(c1: &vector<u256>): u256 {
    let digest = outer::inner_digest(c1);
    ensures(digest < r());
    digest
}
