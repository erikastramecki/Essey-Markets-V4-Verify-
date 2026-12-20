/// A2 and L2.26. `grid_start_s` is the clock's second rounded up to the 300 s close grid; it never aborts. A returning
/// `act` had `now_s` on the 15 s grid, not ahead of the clock's second and at most 120 s behind it. `assert_now` is
/// private: its exact abort set is a theorem over the generated model in `lean/Proofs/TimeGrid.lean`.
module essey_v4_loan_math_specs::time_grid;

use essey_v3_config::fee_config::FeeConfig;
use essey_v3_market::market::Market;
use essey_v3_market::price::Reading;
use essey_v4::action;
use essey_v4::state_book::StateBook;
use essey_v4_membership::membership::Membership;
use essey_v4_pool::pool::Pool;
use sui::clock::Clock;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

#[mode(spec), ext(spec(prove, target = essey_v4::action::grid_start_s))]
fun grid_start_s_spec(clock: &Clock): u64 {
    let s = clock.timestamp_ms() / 1000;
    let g = action::grid_start_s(clock);
    ensures(g % 300 == 0);
    ensures(s <= g && g < s + 300);
    g
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::action::act))]
fun act_now_spec<C, L>(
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
    action::act(
        book, pool_l, pool_c, m, r, cfg_l, cfg_c, pass, proof, st_root, st_null, st_leaf, root_l, nulls_l, leaves_l,
        encs_l, root_c, nulls_c, leaves_c, encs_c, delivery, h1, p_down, p_up_spot, p_up_ema, now_s, blobs, clock,
    );
    let clock_s = clock.timestamp_ms() / 1000;
    ensures(now_s % 15 == 0 && now_s <= clock_s && clock_s - now_s <= 120);
}
