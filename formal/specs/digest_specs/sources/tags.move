/// D1 (tag table): the 13 loan tags and the 40 V3 tags, listed in increasing order. Every link of the chain is
/// strict, so the 53 tags are pairwise different, and the largest is below the field modulus. The two tags kept as
/// private constants, `DOM_JS2` (pool.move:48) and `DOM_MCTX` (membership.move:36), sit strictly between two
/// neighbours of that chain, which makes 55.
module essey_v4_digest_specs::tags;

use essey_v3_config::domains as v3;
use essey_v4::domains as v4;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

/// The value of `DOM_JS2`. `pool_builders::h_ctx_js2_spec` ties it to the deployed constant.
#[ext(pure)]
public(package) fun dom_js2(): u256 { 7310313288123446066 }

/// The value of `DOM_MCTX`. `membership_ctx::context_of_spec` ties it to the deployed constant.
#[ext(pure)]
public(package) fun dom_mctx(): u256 { 1871440201759651492984 }

#[mode(spec), ext(spec(prove))]
fun private_tags_spec() {
    ensures(v3::dom_req() < dom_js2());
    ensures(dom_js2() < v4::dom_v4c());
    ensures(v3::dom_lock() < dom_mctx());
    ensures(dom_mctx() < v4::dom_v4px());
}

#[mode(spec), ext(spec(prove))]
fun tag_chain_spec() {
    ensures(v3::dom_a1() < v3::dom_a2());
    ensures(v3::dom_a2() < v3::dom_a3());
    ensures(v3::dom_a3() < v3::dom_a6());
    ensures(v3::dom_a6() < v3::dom_js());
    ensures(v3::dom_js() < v3::dom_a2d());
    ensures(v3::dom_a2d() < v3::dom_a2o());
    ensures(v3::dom_a2o() < v3::dom_a6d());
    ensures(v3::dom_a6d() < v3::dom_a6o());
    ensures(v3::dom_a6o() < v3::dom_a6p());
    ensures(v3::dom_a6p() < v3::dom_act());
    ensures(v3::dom_act() < v3::dom_bid());
    ensures(v3::dom_bid() < v3::dom_dep());
    ensures(v3::dom_dep() < v3::dom_fee());
    ensures(v3::dom_fee() < v3::dom_jso());
    ensures(v3::dom_jso() < v3::dom_kpr());
    ensures(v3::dom_kpr() < v3::dom_req());
    ensures(v3::dom_req() < v4::dom_v4c());
    ensures(v4::dom_v4c() < v4::dom_v4d());
    ensures(v4::dom_v4d() < v4::dom_v4k());
    ensures(v4::dom_v4k() < v4::dom_v4l());
    ensures(v4::dom_v4l() < v3::dom_item());
    ensures(v3::dom_item() < v3::dom_lock());
    ensures(v3::dom_lock() < v4::dom_v4px());
    ensures(v4::dom_v4px() < v3::dom_blind());
    ensures(v3::dom_blind() < v3::dom_cnull());
    ensures(v3::dom_cnull() < v3::dom_dummy());
    ensures(v3::dom_dummy() < v3::dom_inull());
    ensures(v3::dom_inull() < v3::dom_isalt());
    ensures(v3::dom_isalt() < v3::dom_lnull());
    ensures(v3::dom_lnull() < v3::dom_offer());
    ensures(v3::dom_offer() < v3::dom_price());
    ensures(v3::dom_price() < v3::dom_resid());
    ensures(v3::dom_resid() < v3::dom_round());
    ensures(v3::dom_round() < v3::dom_tsalt());
    ensures(v3::dom_tsalt() < v4::dom_v4fault());
    ensures(v4::dom_v4fault() < v4::dom_v4kread());
    ensures(v4::dom_v4kread() < v4::dom_stcfg());
    ensures(v4::dom_stcfg() < v4::dom_v4ctx());
    ensures(v4::dom_v4ctx() < v4::dom_v4dir());
    ensures(v4::dom_v4dir() < v4::dom_venue());
    ensures(v4::dom_venue() < v3::dom_bounds());
    ensures(v3::dom_bounds() < v3::dom_fblind());
    ensures(v3::dom_fblind() < v3::dom_health());
    ensures(v3::dom_health() < v3::dom_lblind());
    ensures(v3::dom_lblind() < v3::dom_rblind());
    ensures(v3::dom_rblind() < v3::dom_sblind());
    ensures(v3::dom_sblind() < v3::dom_seller());
    ensures(v3::dom_seller() < v4::dom_v4krnull());
    ensures(v4::dom_v4krnull() < v4::dom_v4ctx2());
    ensures(v4::dom_v4ctx2() < v3::dom_salekey());
    ensures(v3::dom_salekey() < v3::dom_cl());
    ensures(v3::dom_cl() < v3::dom_lock_coll());
    ensures(v3::dom_lock_coll() < v3::r());
}
