/// L2.31 for `action::act_pair`, with R4, X2 and L2.26: a call that returns verified the loan-action proof over the
/// public inputs `publics_of` builds from both markets' direction digests and this call's own arguments
/// (`action.move:406-411`), spent `st_null` and stored `st_leaf` with its record in the book, spent both nullifiers
/// of each pool, and had `now_s` on the 15 s grid inside the clock's window.
module essey_v4_loan_specs::action_pair;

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

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::action::act_pair))]
fun act_pair_spec<A, B>(
    book: &mut StateBook,
    pool_a: &mut Pool<A>,
    pool_b: &mut Pool<B>,
    m_ab: &Market<A, B>,
    m_ba: &Market<B, A>,
    r_ab: &Reading,
    r_ba: &Reading,
    cfg_a: &FeeConfig<A>,
    cfg_b: &FeeConfig<B>,
    pass: Membership,
    proof: vector<u8>,
    st_root: u256,
    fault_root: u256,
    st_null: u256,
    st_leaf: u256,
    root_a: u256,
    nulls_a: vector<u256>,
    leaves_a: vector<u256>,
    encs_a: vector<vector<u8>>,
    root_b: u256,
    nulls_b: vector<u256>,
    leaves_b: vector<u256>,
    encs_b: vector<vector<u8>>,
    delivery: vector<u256>,
    h1: u256,
    prices_ab: vector<u64>,
    prices_ba: vector<u64>,
    now_s: u64,
    blobs: vector<vector<u8>>,
    clock: &Clock,
) {
    let old_a = clone!(pool_a);
    let old_b = clone!(pool_b);
    let (kx, ky) = keeper_key::point();
    let dir_ab = action::priced_dir(pool_b, pool_a, m_ab, r_ab, cfg_b, cfg_a, &prices_ab);
    let dir_ba = action::priced_dir(pool_a, pool_b, m_ba, r_ba, cfg_a, cfg_b, &prices_ba);
    let (publics, ext) = action::publics_of(
        dir_ab, dir_ba, st_root, st_null, st_leaf, root_a, &nulls_a, &leaves_a, &encs_a, root_b, &nulls_b, &leaves_b,
        &encs_b, &delivery, h1, now_s, &blobs, clock, 0, kx, ky, fault_root, 0,
    );
    let verified = loan_action_vk::verify(publics, proof);
    let outer = outer::parse_for(st_leaf, blobs[2]);
    let known_fault_root = book.is_known_fault_root(fault_root);
    action::act_pair(
        book, pool_a, pool_b, m_ab, m_ba, r_ab, r_ba, cfg_a, cfg_b, pass, proof, st_root, fault_root, st_null, st_leaf,
        root_a, nulls_a, leaves_a, encs_a, root_b, nulls_b, leaves_b, encs_b, delivery, h1, prices_ab, prices_ba, now_s,
        blobs, clock,
    );
    ensures(verified);
    ensures(known_fault_root);
    ensures(book.is_spent(st_null));
    ensures(book.has_leaf(st_leaf));
    let (rec_delivery, rec_h1, rec_outer, rec_ext) = book.record(st_leaf);
    ensures(rec_delivery == delivery && rec_h1 == h1 && rec_outer == outer && rec_ext == ext);
    ensures(!book.is_faulted(st_leaf));
    ensures(pool_a.is_spent(nulls_a[0]) && pool_a.is_spent(nulls_a[1]));
    ensures(pool_b.is_spent(nulls_b[0]) && pool_b.is_spent(nulls_b[1]));
    ensures(pool_a.balance_value_for_spec() == old_a.balance_value_for_spec());
    ensures(pool_b.balance_value_for_spec() == old_b.balance_value_for_spec());
    let clock_s = clock.timestamp_ms() / 1000;
    ensures(now_s % 15 == 0 && now_s <= clock_s && clock_s - now_s <= 120);
}
