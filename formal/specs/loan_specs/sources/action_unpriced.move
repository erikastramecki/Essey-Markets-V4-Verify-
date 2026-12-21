/// L2.31 for the unpriced lane, `action::act_unpriced` and `action::act_unpriced_standin`, with R4, X2 and L2.26: a
/// call that returns verified the loan-action proof over the public inputs `publics_of` builds from the zero-price
/// direction digest and this call's own arguments (`action.move:496-500`), spent `st_null` and stored `st_leaf` with
/// its record in the book, spent both nullifiers of each pool, and had `now_s` on the 15 s grid inside the clock's
/// window. It also found the lane's door open on the state it was called in (`action.move:221`, `:259`;
/// `unpriced.move:30-32`): the market's feed was down, or `pool_c` was inside its reserve for the call's
/// `NEW_BUSINESS_PAIRS` (`action.move:53`, 2) pairs.
module essey_v4_loan_specs::action_unpriced;

use essey_v3_config::fee_config::FeeConfig;
use essey_v3_market::market::Market;
use essey_v3_oracle_local::standin::PriceInfoObject as StandinPrice;
use essey_v4::action;
use essey_v4::digests;
use essey_v4::keeper_key;
use essey_v4::loan_action_vk;
use essey_v4::outer;
use essey_v4::state_book::{Self, StateBook};
use essey_v4::unpriced;
use essey_v4_membership::membership::Membership;
use essey_v4_pool::pool::Pool;
use pyth::price_info::PriceInfoObject;
use sui::clock::Clock;

#[mode(spec), ext(spec_only)]
use prover::prover::{clone, ensures};

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::action::act_unpriced))]
fun act_unpriced_spec<C, L>(
    book: &mut StateBook,
    pool_l: &mut Pool<L>,
    pool_c: &mut Pool<C>,
    m: &Market<C, L>,
    price: &PriceInfoObject,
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
    now_s: u64,
    blobs: vector<vector<u8>>,
    clock: &Clock,
) {
    let old_l = clone!(pool_l);
    let old_c = clone!(pool_c);
    let (kx, ky) = keeper_key::point();
    let h_dir = action::dir_of(pool_l, pool_c, m, cfg_l, cfg_c, digests::prices(0, 0, 0, &vector[0, 0, 0], 0));
    let (publics, ext) = action::publics_of(
        0, h_dir, st_root, st_null, st_leaf, root_l, &nulls_l, &leaves_l, &encs_l, root_c, &nulls_c, &leaves_c,
        &encs_c, &delivery, h1, now_s, &blobs, clock, 0, kx, ky, state_book::no_fault_root(), 0,
    );
    let verified = loan_action_vk::verify(publics, proof);
    let outer = outer::parse_for(st_leaf, blobs[2]);
    let feed_down = unpriced::pyth_down(m, price, clock);
    let reserve = unpriced::in_reserve(pool_c, 2);
    action::act_unpriced(
        book, pool_l, pool_c, m, price, cfg_l, cfg_c, pass, proof, st_root, st_null, st_leaf, root_l, nulls_l, leaves_l,
        encs_l, root_c, nulls_c, leaves_c, encs_c, delivery, h1, now_s, blobs, clock,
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
    let clock_s = clock.timestamp_ms() / 1000;
    ensures(now_s % 15 == 0 && now_s <= clock_s && clock_s - now_s <= 120);
    ensures(feed_down || reserve);
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::action::act_unpriced_standin))]
fun act_unpriced_standin_spec<C, L>(
    book: &mut StateBook,
    pool_l: &mut Pool<L>,
    pool_c: &mut Pool<C>,
    m: &Market<C, L>,
    price: &StandinPrice,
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
    now_s: u64,
    blobs: vector<vector<u8>>,
    clock: &Clock,
) {
    let old_l = clone!(pool_l);
    let old_c = clone!(pool_c);
    let (kx, ky) = keeper_key::point();
    let h_dir = action::dir_of(pool_l, pool_c, m, cfg_l, cfg_c, digests::prices(0, 0, 0, &vector[0, 0, 0], 0));
    let (publics, ext) = action::publics_of(
        0, h_dir, st_root, st_null, st_leaf, root_l, &nulls_l, &leaves_l, &encs_l, root_c, &nulls_c, &leaves_c,
        &encs_c, &delivery, h1, now_s, &blobs, clock, 0, kx, ky, state_book::no_fault_root(), 0,
    );
    let verified = loan_action_vk::verify(publics, proof);
    let outer = outer::parse_for(st_leaf, blobs[2]);
    let feed_down = unpriced::standin_down(m, price, clock);
    let reserve = unpriced::in_reserve(pool_c, 2);
    action::act_unpriced_standin(
        book, pool_l, pool_c, m, price, cfg_l, cfg_c, pass, proof, st_root, st_null, st_leaf, root_l, nulls_l, leaves_l,
        encs_l, root_c, nulls_c, leaves_c, encs_c, delivery, h1, now_s, blobs, clock,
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
    let clock_s = clock.timestamp_ms() / 1000;
    ensures(now_s % 15 == 0 && now_s <= clock_s && clock_s - now_s <= 120);
    ensures(feed_down || reserve);
}
