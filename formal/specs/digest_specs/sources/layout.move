/// D6 (layout): `public_inputs_bytes` returns the seven words in the order given, each as its 32 bytes, and
/// only for exactly seven words. Equal layouts have equal words in all seven places.
module essey_v4_digest_specs::layout;

use essey_v4::digests;
use sui::bcs;

#[mode(spec), ext(spec_only)]
use prover::prover::{ensures, requires};

#[ext(pure)]
fun seven_words(xs: &vector<u256>): vector<u8> {
    let mut out = bcs::to_bytes(&xs[0]);
    out.append(bcs::to_bytes(&xs[1]));
    out.append(bcs::to_bytes(&xs[2]));
    out.append(bcs::to_bytes(&xs[3]));
    out.append(bcs::to_bytes(&xs[4]));
    out.append(bcs::to_bytes(&xs[5]));
    out.append(bcs::to_bytes(&xs[6]));
    out
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::digests::public_inputs_bytes))]
fun public_inputs_bytes_spec(xs: vector<u256>): vector<u8> {
    let out = digests::public_inputs_bytes(xs);
    ensures(xs.length() == 7);
    ensures(out == seven_words(&xs));
    ensures(out.length() == 224);
    out
}

#[mode(spec), ext(spec(prove))]
fun layout_bound_spec(xs: &vector<u256>, ys: &vector<u256>) {
    requires(seven_words(xs) == seven_words(ys));
    ensures(xs[0] == ys[0] && xs[1] == ys[1] && xs[2] == ys[2] && xs[3] == ys[3]);
    ensures(xs[4] == ys[4] && xs[5] == ys[5] && xs[6] == ys[6]);
}
