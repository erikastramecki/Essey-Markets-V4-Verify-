/// L2.31 for `action::act`, with R4 and X2: a call that returns verified the loan-action proof over the public
/// inputs `checked_publics` builds from this call's own arguments, spent `st_null` and stored `st_leaf` with its
/// record in the book, and spent both nullifiers of each pool. `act` expands `act_by!` and `apply_by!`, so the spec
/// is stated through the public wrapper.
module essey_v4_loan_specs::action;

use essey_v3_config::fee_config::FeeConfig;
use essey_v3_market::market::Market;
use essey_v3_market::price::Reading;
use essey_v4::action;
use essey_v4::keeper_key;
use essey_v4::loan_action_vk;
use essey_v4::outer;
use essey_v4::state_book::StateBook;
use essey_v4_membership::membership::Membership;
use essey_v4_pool::pool::Pool;
use sui::clock::Clock;

#[mode(spec), ext(spec_only)]
use prover::prover::{clone, ensures};

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::action::act))]
fun act_spec<C, L>(
    book: &mut StateBook,
    pool_l: &mut Pool<L>,
    pool_c: &mut Pool<C>,
    m: &Market<C, L>,
    r: &Reading,
    cfg_l: &FeeConfig<L>,
    cfg_c: &FeeConfig<C>,
    pass: Membership,
    proof: vector<u8>,
    st_root: u256,
    st_null: u256,
    st_leaf: u256,
    root_l: u256,
    nulls_l: vector<u256>,
    leaves_l: vector<u256>,
    encs_l: vector<vector<u8>>,
    root_c: u256,
    nulls_c: vector<u256>,
    leaves_c: vector<u256>,
    encs_c: vector<vector<u8>>,
    delivery: vector<u256>,
    h1: u256,
    p_down: u64,
    p_up_spot: u64,
    p_up_ema: u64,
    now_s: u64,
    blobs: vector<vector<u8>>,
    clock: &Clock,
) {
    let old_l = clone!(pool_l);
    let old_c = clone!(pool_c);
    let (kx, ky) = keeper_key::point();
    let (publics, ext) = action::checked_publics(
        pool_l, pool_c, m, r, cfg_l, cfg_c, st_root, st_null, st_leaf, root_l, &nulls_l, &leaves_l, &encs_l, root_c,
        &nulls_c, &leaves_c, &encs_c, &delivery, h1, p_down, p_up_spot, p_up_ema, now_s, &blobs, clock, 0, kx, ky, 0,
    );
    let verified = loan_action_vk::verify(publics, proof);
    let outer = outer::parse_for(st_leaf, blobs[2]);
    action::act(
        book, pool_l, pool_c, m, r, cfg_l, cfg_c, pass, proof, st_root, st_null, st_leaf, root_l, nulls_l, leaves_l,
        encs_l, root_c, nulls_c, leaves_c, encs_c, delivery, h1, p_down, p_up_spot, p_up_ema, now_s, blobs, clock,
    );
    ensures(verified);
    ensures(book.is_spent(st_null));
    ensures(book.has_leaf(st_leaf));
    let (rec_delivery, rec_h1, rec_outer, rec_ext) = book.record(st_leaf);
    ensures(rec_delivery == delivery && rec_h1 == h1 && rec_outer == outer && rec_ext == ext);
    ensures(!book.is_faulted(st_leaf));
    ensures(pool_l.is_spent(nulls_l[0]) && pool_l.is_spent(nulls_l[1]));
    ensures(pool_c.is_spent(nulls_c[0]) && pool_c.is_spent(nulls_c[1]));
    ensures(pool_l.balance_value_for_spec() == old_l.balance_value_for_spec());
    ensures(pool_c.balance_value_for_spec() == old_c.balance_value_for_spec());
}
