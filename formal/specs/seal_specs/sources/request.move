/// F6 (request key release): what holds whenever `seal_approve_request` returns.
module essey_v4_seal_specs::request;

use essey_v3_config::fee_config::FeeConfig;
use essey_v3_market::market::Market;
use essey_v4::seal_policy;
use essey_v4::state_book::StateBook;
use essey_v4_membership::membership::{Self, PassKey};
use essey_v4_pool::funds_read_vk;
use essey_v4_pool::pool::{Self, Pool};
use sui::bcs;
use sui::clock::Clock;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::seal_policy::seal_approve_request))]
fun seal_approve_request_spec<C, L>(
    id: vector<u8>,
    book: &StateBook,
    leaf: u256,
    m: &Market<C, L>,
    pool_l: &Pool<L>,
    cfg_l: &FeeConfig<L>,
    key: &PassKey,
    tag: u256,
    nonce: u256,
    pass_proof: vector<u8>,
    root: u256,
    funds_proof: vector<u8>,
    clock: &Clock,
    ctx: &TxContext,
) {
    seal_policy::seal_approve_request(
        id, book, leaf, m, pool_l, cfg_l, key, tag, nonce, pass_proof, root, funds_proof, clock, ctx,
    );
    ensures(id == seal_policy::request_key_id(leaf, object::id(m)));
    ensures(book.has_leaf(leaf));
    ensures(nonce != 0);
    ensures(object::id(pool_l) == m.pool_l());
    ensures(object::id(cfg_l) == pool_l.fee_cfg_id());
    ensures(pool::is_known_root(pool_l, root));
    let seal = membership::seal_listing(object::id_from_bytes(id), ctx.sender());
    let (lo, hi) = membership::funds_bind(&seal, nonce);
    ensures(funds_read_vk::verify(funds_publics(root, cfg_l.commit(), lo, hi), funds_proof));
}

/// The four funds-read publics as bytes: `seal_policy::words` of `[root, fee_commit, bind_lo, bind_hi]`.
#[ext(pure)]
fun funds_publics(root: u256, fee_commit: u256, bind_lo: u256, bind_hi: u256): vector<u8> {
    let mut out = bcs::to_bytes(&root);
    out.append(bcs::to_bytes(&fee_commit));
    out.append(bcs::to_bytes(&bind_lo));
    out.append(bcs::to_bytes(&bind_hi));
    out
}
