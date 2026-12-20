/// A3 price windows. With `live = min(spot, ema)`: `open_price_ok(r, p, p)` is `floor(live * 9950 / 10000) <= p <= live`.
/// `liquidate_price_ok(r, ps, pe)` is `spot <= ps <= floor(spot * 10050 / 10000)` and the same for `pe` against `ema`.
/// `assert_reading` returns exactly when the reading's oracle type and feed id are the market's. `priced_dir`
/// returns only for three prices inside those windows of a reading the market accepts.
module essey_v4_price_specs::windows;

use essey_v3_config::fee_config::FeeConfig;
use essey_v3_market::market::{Self, Market};
use essey_v3_market::price::Reading;
use essey_v4::action;
use essey_v4_pool::pool::Pool;

#[mode(spec), ext(spec_only)]
use prover::prover::{asserts, ensures};

#[ext(pure)]
public fun in_down_window(live: u64, p: u64): bool {
    (live as u128) * 9950 / 10_000 <= (p as u128) && p <= live
}

#[ext(pure)]
public fun in_up_window(live: u64, p: u64): bool {
    live <= p && (p as u128) <= (live as u128) * 10_050 / 10_000
}

#[mode(spec), ext(spec(prove, target = essey_v3_market::market::open_price_ok))]
fun open_price_ok_spec(r: &Reading, p_spot: u64, p_ema: u64): bool {
    let ok = market::open_price_ok(r, p_spot, p_ema);
    ensures(ok == (p_spot == p_ema && in_down_window(r.spot().min(r.ema()), p_spot)));
    ok
}

#[mode(spec), ext(spec(prove, target = essey_v3_market::market::liquidate_price_ok))]
fun liquidate_price_ok_spec(r: &Reading, p_spot: u64, p_ema: u64): bool {
    let ok = market::liquidate_price_ok(r, p_spot, p_ema);
    ensures(ok == (in_up_window(r.spot(), p_spot) && in_up_window(r.ema(), p_ema)));
    ok
}

#[mode(spec), ext(spec(prove, target = essey_v3_market::market::assert_reading))]
fun assert_reading_spec<C, L>(m: &Market<C, L>, r: &Reading) {
    let (oracle, feed) = m.oracle_of();
    asserts(r.oracle() == oracle && r.feed_id() == feed);
    market::assert_reading(m, r);
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::action::priced_dir))]
fun priced_dir_spec<C, L>(
    pool_l: &Pool<L>,
    pool_c: &Pool<C>,
    m: &Market<C, L>,
    r: &Reading,
    cfg_l: &FeeConfig<L>,
    cfg_c: &FeeConfig<C>,
    prices: &vector<u64>,
): u256 {
    let h_dir = action::priced_dir(pool_l, pool_c, m, r, cfg_l, cfg_c, prices);
    let (oracle, feed) = m.oracle_of();
    ensures(r.oracle() == oracle && r.feed_id() == feed);
    ensures(prices.length() == 3);
    ensures(in_down_window(r.spot().min(r.ema()), prices[0]));
    ensures(in_up_window(r.spot(), prices[1]));
    ensures(in_up_window(r.ema(), prices[2]));
    h_dir
}
