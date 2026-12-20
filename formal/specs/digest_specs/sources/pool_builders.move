/// D2, D3 and D6 for the pool package. `<name>_input` writes each hash input out with its tag as a literal, as
/// `builders` does for the loan package. `DOM_JS2` (pool.move:48) has no getter: `h_ctx_js2_spec` holds only while
/// the deployed constant is the literal of `tags::dom_js2`.
module essey_v4_digest_specs::pool_builders;

use essey_v3_config::domains as v3;
use essey_v4_digest_specs::tags;
use essey_v4_pool::pool;
use sui::bcs;
use sui::poseidon::poseidon_bn254;

#[mode(spec), ext(spec_only)]
use prover::prover::{ensures, requires};

#[ext(pure)]
public(package) fun h_ctx_dep_input(
    value: u256,
    base: u256,
    fee_commit: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    cfg_version: u256,
): vector<u256> {
    vector[7310313283828082032, value, base, fee_commit, eph_x, eph_y, fee_ct, cfg_version]
}

#[ext(pure)]
public(package) fun h_out_js_input(out0: u256, out1: u256, fee_note: u256, pad: u256): vector<u256> {
    vector[7310313283828478831, out0, out1, fee_note, pad]
}

#[ext(pure)]
public(package) fun h_ctx_js_input(
    public_amount: u256,
    ext_hash: u256,
    fee_commit: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    cfg_version: u256,
    relayer_fee: u256,
): vector<u256> {
    vector[
        28555911264954995, public_amount, ext_hash, fee_commit, eph_x, eph_y, fee_ct, cfg_version, relayer_fee,
    ]
}

#[ext(pure)]
public(package) fun h_ctx_js2_input(
    public_amount: u256,
    ext_hash: u256,
    fee_commit: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    cfg_version: u256,
    relayer_fee: u256,
    now_s: u256,
    cap_ct0: u256,
    cap_ct1: u256,
): vector<u256> {
    vector[
        7310313288123446066, public_amount, ext_hash, fee_commit, eph_x, eph_y, fee_ct, cfg_version, relayer_fee,
        now_s, cap_ct0, cap_ct1,
    ]
}

#[ext(pure)]
fun three_words(xs: &vector<u256>): vector<u8> {
    let mut out = bcs::to_bytes(&xs[0]);
    out.append(bcs::to_bytes(&xs[1]));
    out.append(bcs::to_bytes(&xs[2]));
    out
}

#[ext(pure)]
fun five_words(xs: &vector<u256>): vector<u8> {
    let mut out = bcs::to_bytes(&xs[0]);
    out.append(bcs::to_bytes(&xs[1]));
    out.append(bcs::to_bytes(&xs[2]));
    out.append(bcs::to_bytes(&xs[3]));
    out.append(bcs::to_bytes(&xs[4]));
    out
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_pool::pool::h_ctx_dep))]
fun h_ctx_dep_spec(
    value: u256,
    base: u256,
    fee_commit: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    cfg_version: u256,
): u256 {
    let h = pool::h_ctx_dep(value, base, fee_commit, eph_x, eph_y, fee_ct, cfg_version);
    let input = h_ctx_dep_input(value, base, fee_commit, eph_x, eph_y, fee_ct, cfg_version);
    ensures(h == poseidon_bn254(&input));
    ensures(input.length() == 8);
    ensures(input[0] == v3::dom_dep());
    h
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_pool::pool::h_out_js))]
fun h_out_js_spec(out0: u256, out1: u256, fee_note: u256, pad: u256): u256 {
    let h = pool::h_out_js(out0, out1, fee_note, pad);
    let input = h_out_js_input(out0, out1, fee_note, pad);
    ensures(h == poseidon_bn254(&input));
    ensures(input.length() == 5);
    ensures(input[0] == v3::dom_jso());
    h
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_pool::pool::h_ctx_js))]
fun h_ctx_js_spec(
    public_amount: u256,
    ext_hash: u256,
    fee_commit: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    cfg_version: u256,
    relayer_fee: u256,
): u256 {
    let h = pool::h_ctx_js(public_amount, ext_hash, fee_commit, eph_x, eph_y, fee_ct, cfg_version, relayer_fee);
    let input = h_ctx_js_input(
        public_amount, ext_hash, fee_commit, eph_x, eph_y, fee_ct, cfg_version, relayer_fee,
    );
    ensures(h == poseidon_bn254(&input));
    ensures(input.length() == 9);
    ensures(input[0] == v3::dom_js());
    h
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_pool::pool::h_ctx_js2))]
fun h_ctx_js2_spec(
    public_amount: u256,
    ext_hash: u256,
    fee_commit: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    cfg_version: u256,
    relayer_fee: u256,
    now_s: u256,
    cap_ct0: u256,
    cap_ct1: u256,
): u256 {
    let h = pool::h_ctx_js2(
        public_amount, ext_hash, fee_commit, eph_x, eph_y, fee_ct, cfg_version, relayer_fee, now_s, cap_ct0,
        cap_ct1,
    );
    let input = h_ctx_js2_input(
        public_amount, ext_hash, fee_commit, eph_x, eph_y, fee_ct, cfg_version, relayer_fee, now_s, cap_ct0,
        cap_ct1,
    );
    ensures(h == poseidon_bn254(&input));
    ensures(input.length() == 12);
    ensures(input[0] == tags::dom_js2());
    h
}

/// D6 for `pack`: the words in the order given, each as its 32 bytes, at the two lengths the pool calls it with
/// (pool.move:363, :397, :861, :906).
#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_pool::pool::pack))]
fun pack_spec(xs: &vector<u256>): vector<u8> {
    let out = pool::pack(xs);
    ensures(xs.length() != 3 || out == three_words(xs));
    ensures(xs.length() != 5 || out == five_words(xs));
    out
}

#[mode(spec), ext(spec(prove))]
fun three_words_bound_spec(xs: &vector<u256>, ys: &vector<u256>) {
    requires(three_words(xs) == three_words(ys));
    ensures(xs[0] == ys[0] && xs[1] == ys[1] && xs[2] == ys[2]);
}

#[mode(spec), ext(spec(prove))]
fun five_words_bound_spec(xs: &vector<u256>, ys: &vector<u256>) {
    requires(five_words(xs) == five_words(ys));
    ensures(xs[0] == ys[0] && xs[1] == ys[1] && xs[2] == ys[2] && xs[3] == ys[3] && xs[4] == ys[4]);
}

#[mode(spec), ext(spec(prove))]
fun h_ctx_dep_bound_spec(
    value: u256,
    base: u256,
    fee_commit: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    cfg_version: u256,
    value2: u256,
    base2: u256,
    fee_commit2: u256,
    eph_x2: u256,
    eph_y2: u256,
    fee_ct2: u256,
    cfg_version2: u256,
) {
    requires(
        h_ctx_dep_input(value, base, fee_commit, eph_x, eph_y, fee_ct, cfg_version)
            == h_ctx_dep_input(value2, base2, fee_commit2, eph_x2, eph_y2, fee_ct2, cfg_version2),
    );
    ensures(value == value2 && base == base2 && fee_commit == fee_commit2);
    ensures(eph_x == eph_x2 && eph_y == eph_y2 && fee_ct == fee_ct2 && cfg_version == cfg_version2);
}

#[mode(spec), ext(spec(prove))]
fun h_out_js_bound_spec(
    out0: u256,
    out1: u256,
    fee_note: u256,
    pad: u256,
    out02: u256,
    out12: u256,
    fee_note2: u256,
    pad2: u256,
) {
    requires(h_out_js_input(out0, out1, fee_note, pad) == h_out_js_input(out02, out12, fee_note2, pad2));
    ensures(out0 == out02 && out1 == out12 && fee_note == fee_note2 && pad == pad2);
}

#[mode(spec), ext(spec(prove))]
fun h_ctx_js_bound_spec(
    public_amount: u256,
    ext_hash: u256,
    fee_commit: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    cfg_version: u256,
    relayer_fee: u256,
    public_amount2: u256,
    ext_hash2: u256,
    fee_commit2: u256,
    eph_x2: u256,
    eph_y2: u256,
    fee_ct2: u256,
    cfg_version2: u256,
    relayer_fee2: u256,
) {
    requires(
        h_ctx_js_input(public_amount, ext_hash, fee_commit, eph_x, eph_y, fee_ct, cfg_version, relayer_fee)
            == h_ctx_js_input(
                public_amount2, ext_hash2, fee_commit2, eph_x2, eph_y2, fee_ct2, cfg_version2, relayer_fee2,
            ),
    );
    ensures(public_amount == public_amount2 && ext_hash == ext_hash2 && fee_commit == fee_commit2);
    ensures(eph_x == eph_x2 && eph_y == eph_y2 && fee_ct == fee_ct2);
    ensures(cfg_version == cfg_version2 && relayer_fee == relayer_fee2);
}

#[mode(spec), ext(spec(prove))]
fun h_ctx_js2_bound_spec(
    public_amount: u256,
    ext_hash: u256,
    fee_commit: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    cfg_version: u256,
    relayer_fee: u256,
    now_s: u256,
    cap_ct0: u256,
    cap_ct1: u256,
    public_amount2: u256,
    ext_hash2: u256,
    fee_commit2: u256,
    eph_x2: u256,
    eph_y2: u256,
    fee_ct2: u256,
    cfg_version2: u256,
    relayer_fee2: u256,
    now_s2: u256,
    cap_ct02: u256,
    cap_ct12: u256,
) {
    requires(
        h_ctx_js2_input(
            public_amount, ext_hash, fee_commit, eph_x, eph_y, fee_ct, cfg_version, relayer_fee, now_s, cap_ct0,
            cap_ct1,
        ) == h_ctx_js2_input(
            public_amount2, ext_hash2, fee_commit2, eph_x2, eph_y2, fee_ct2, cfg_version2, relayer_fee2, now_s2,
            cap_ct02, cap_ct12,
        ),
    );
    ensures(public_amount == public_amount2 && ext_hash == ext_hash2 && fee_commit == fee_commit2);
    ensures(eph_x == eph_x2 && eph_y == eph_y2 && fee_ct == fee_ct2);
    ensures(cfg_version == cfg_version2 && relayer_fee == relayer_fee2);
    ensures(now_s == now_s2 && cap_ct0 == cap_ct02 && cap_ct1 == cap_ct12);
}
