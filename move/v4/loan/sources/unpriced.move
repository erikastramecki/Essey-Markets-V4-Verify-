/// The door of the unpriced lane (`action::act_unpriced`, 2026-12-06 §2, review finding M1). The lane opens
/// only while one of two facts is publicly true, so using it shows nothing the chain does not already show:
/// (a) the market's reader would abort on its feed: any `price::new` refusal (45_001 stale, 45_002 wide, 45_003
///     non-positive, 45_004 exponent) on the values the reader would pass it, or the Pyth reader's own 45_501 and
///     45_502, all tested without aborting; or
/// (b) the collateral pool is inside its last `pool::heartbeat_reserve()` leaves, where
///     `pool::assert_new_business_room` refuses every priced call (B4).
module essey_v4::unpriced;

use essey_v3_market::market::Market;
use essey_v3_market::price;
use essey_v3_oracle_local::standin::{Self, PriceInfoObject as StandinPrice};
use essey_v3_oracle_local::standin_oracle::StandinOracle;
use essey_v3_oracle_pyth::pyth_oracle::{PythOracle, PythOracleInverse};
use essey_v4_pool::pool::{Self, Pool};
use pyth::i64::{Self, I64};
use pyth::price::{Self as pyth_price, Price};
use pyth::price_feed;
use pyth::price_info::{Self, PriceInfoObject};
use std::type_name;
use sui::clock::Clock;

/// `price.move` keeps its `BPS` private; `narrow` there is `conf * 10_000 <= price * max_conf_bps()`.
const BPS: u128 = 10_000;

const E_WRONG_FEED: u64 = 47_080;
const E_LANE_CLOSED: u64 = 47_081;

/// `pairs`: what the call inserts in `pool_c` (`action.move` `NEW_BUSINESS_PAIRS`).
public fun assert_open<C>(feed_down: bool, pool_c: &Pool<C>, pairs: u64) {
    assert!(feed_down || in_reserve(pool_c, pairs), E_LANE_CLOSED);
}

/// (a) on a Pyth market: exactly when the market's reader, `pyth_oracle::read` or `read_inverse`, would abort.
public fun pyth_down<C, L>(m: &Market<C, L>, obj: &PriceInfoObject, clock: &Clock): bool {
    let (oracle, feed) = m.oracle_of();
    let inverse = oracle == type_name::with_original_ids<PythOracleInverse>();
    assert!((inverse || oracle == type_name::with_original_ids<PythOracle>()) && feed == object::id(obj), E_WRONG_FEED);
    let info = price_info::get_price_info_from_price_info_object(obj);
    let quote = price_info::get_price_feed(&info);
    let (spot, ema) = (price_feed::get_price(quote), price_feed::get_ema_price(quote));
    if (inverse) inverse_refused(&spot, &ema, clock) else forward_refused(&spot, &ema, clock)
}

/// (a) on a market bound to the stand-in, whose reader passes these fields to `price::new` unchanged.
public fun standin_down<C, L>(m: &Market<C, L>, obj: &StandinPrice, clock: &Clock): bool {
    let (oracle, feed) = m.oracle_of();
    assert!(oracle == type_name::with_original_ids<StandinOracle>() && feed == object::id(obj), E_WRONG_FEED);
    let info = standin::price_info(obj);
    let (spot, ema) = (standin::spot(info), standin::ema(info));
    refused(
        standin::is_negative(&spot),
        standin::magnitude(&spot),
        standin::conf(&spot),
        standin::timestamp(&spot),
        standin::is_negative(&ema),
        standin::magnitude(&ema),
        standin::conf(&ema),
        standin::timestamp(&ema),
        standin::expo_negative(&spot),
        standin::expo_magnitude(&spot),
        clock,
    )
}

/// (b): `pool.move` `room_for` for `pairs` as new business, false: `assert_new_business_room(p, pairs)` would refuse.
public fun in_reserve<C>(p: &Pool<C>, pairs: u64): bool {
    let after = (p.next_index() as u128) + 2 * (p.reserved_pairs() as u128) + 2 * (pairs as u128);
    after + (pool::heartbeat_reserve() as u128) > (pool::cap_leaves() as u128)
}

/// `price::new`'s four asserts, negated: true when it would abort on these arguments.
fun refused(
    spot_negative: bool,
    spot: u64,
    spot_conf: u64,
    spot_s: u64,
    ema_negative: bool,
    ema: u64,
    ema_conf: u64,
    ema_s: u64,
    expo_negative: bool,
    expo: u64,
    clock: &Clock,
): bool {
    let now_s = clock.timestamp_ms() / 1000;
    let non_positive = spot_negative || spot == 0 || ema_negative || ema == 0;
    let stale = now_s.diff(spot_s) > price::max_age_s() || now_s.diff(ema_s) > price::max_age_s();
    non_positive || !expo_negative || expo > price::max_expo() || stale || wide(spot, spot_conf) || wide(ema, ema_conf)
}

fun wide(mag: u64, conf: u64): bool { (conf as u128) * BPS > (mag as u128) * (price::max_conf_bps() as u128) }

// The Pyth readers cannot be asked: their helpers are private and they abort. Each function below mirrors the one it
// names in `move/v3/oracle_pyth/sources/pyth_oracle.move`, with every abort turned into a refusal.

/// `from_prices`: 45_502 unless both exponents are negative, then `price::new` on the EMA rescaled to the spot's.
fun forward_refused(spot: &Price, ema: &Price, clock: &Clock): bool {
    let (expo, ema_expo) = (pyth_price::get_expo(spot), pyth_price::get_expo(ema));
    if (!i64::get_is_negative(&expo) || !i64::get_is_negative(&ema_expo)) return true;
    let ema_px = pyth_price::get_price(ema);
    let (fits, ema_mag, ema_conf) = align_to_expo(
        magnitude(&ema_px),
        pyth_price::get_conf(ema),
        magnitude(&ema_expo),
        magnitude(&expo),
    );
    !fits || quote_refused(spot, ema, ema_mag, ema_conf, clock)
}

/// `from_prices_inverse`: a quote `rejected_forward` refuses goes to `price::new` uninverted (`abort_uninverted`).
fun inverse_refused(spot: &Price, ema: &Price, clock: &Clock): bool {
    let (spot_px, ema_px) = (pyth_price::get_price(spot), pyth_price::get_price(ema));
    let (spot_expo, ema_expo) = (pyth_price::get_expo(spot), pyth_price::get_expo(ema));
    if (rejected_forward(&spot_px, &spot_expo) || rejected_forward(&ema_px, &ema_expo)) {
        return quote_refused(spot, ema, magnitude(&ema_px), pyth_price::get_conf(ema), clock)
    };
    let (s_fwd, s_fe) = (magnitude(&spot_px), magnitude(&spot_expo));
    let (e_fwd, e_fe) = (magnitude(&ema_px), magnitude(&ema_expo));
    let (s_mag, s_exp) = invert_floor(s_fwd, s_fe);
    let (e_mag, e_exp) = invert_floor(e_fwd, e_fe);
    let expo = s_exp.min(e_exp);
    let (s_mag, e_mag) = (scale_price(s_mag, s_exp, expo), scale_price(e_mag, e_exp, expo));
    refused(
        false,
        s_mag,
        conf_ceil(pyth_price::get_conf(spot), s_fwd, s_fe, expo),
        pyth_price::get_timestamp(spot),
        false,
        e_mag,
        conf_ceil(pyth_price::get_conf(ema), e_fwd, e_fe, expo),
        pyth_price::get_timestamp(ema),
        true,
        expo,
        clock,
    )
}

/// `price::new` on the spot as quoted and the EMA as `ema_mag`, `ema_conf`.
fun quote_refused(spot: &Price, ema: &Price, ema_mag: u64, ema_conf: u64, clock: &Clock): bool {
    let (px, ema_px, expo) = (pyth_price::get_price(spot), pyth_price::get_price(ema), pyth_price::get_expo(spot));
    refused(
        i64::get_is_negative(&px),
        magnitude(&px),
        pyth_price::get_conf(spot),
        pyth_price::get_timestamp(spot),
        i64::get_is_negative(&ema_px),
        ema_mag,
        ema_conf,
        pyth_price::get_timestamp(ema),
        i64::get_is_negative(&expo),
        magnitude(&expo),
        clock,
    )
}

/// `align_to_expo`; `false` where it aborts 45_502.
fun align_to_expo(mag: u64, conf: u64, from_expo: u64, to_expo: u64): (bool, u64, u64) {
    if (from_expo == to_expo) return (true, mag, conf);
    let diff = if (from_expo > to_expo) from_expo - to_expo else to_expo - from_expo;
    if (diff > 18) return (false, 0, 0);
    let factor = pow10(diff as u8);
    let cap = (std::u64::max_value!() as u256);
    if (from_expo < to_expo) {
        let (m, c) = ((mag as u256) * factor, (conf as u256) * factor);
        if (m > cap || c > cap) (false, 0, 0) else (true, m as u64, c as u64)
    } else (true, ((mag as u256) / factor) as u64, (((conf as u256) + factor - 1) / factor) as u64)
}

fun rejected_forward(px: &I64, expo: &I64): bool {
    i64::get_is_negative(px) || magnitude(px) == 0 || !i64::get_is_negative(expo) || magnitude(expo) > 18
}

/// `invert_floor` without its final 45_501: `refused` refuses a zero quote as 45_003 would.
fun invert_floor(mag: u64, forward_expo: u64): (u64, u64) {
    let cap = (std::u64::max_value!() as u256);
    let mut out = forward_expo;
    let mut quote = pow10((forward_expo + out) as u8) / (mag as u256);
    while (quote > cap) {
        out = out - 1;
        quote = quote / 10;
    };
    while (quote == 0 && out < 18) {
        out = out + 1;
        quote = pow10((forward_expo + out) as u8) / (mag as u256);
    };
    (quote as u64, out)
}

fun scale_price(mag: u64, from: u64, to: u64): u64 {
    if (from == to) mag else ((mag as u256) / pow10((from - to) as u8) as u64)
}

fun conf_ceil(conf: u64, mag: u64, forward_expo: u64, out_expo: u64): u64 {
    if (conf == 0) return 0;
    let den = (mag as u256) * (mag as u256);
    let c = ((conf as u256) * pow10((forward_expo + out_expo) as u8) + den - 1) / den;
    if (c > (std::u64::max_value!() as u256)) std::u64::max_value!() else (c as u64)
}

fun pow10(e: u8): u256 { std::u256::pow(10, e) }

fun magnitude(i: &I64): u64 {
    if (i64::get_is_negative(i)) i64::get_magnitude_if_negative(i) else i64::get_magnitude_if_positive(i)
}

#[test_only]
public fun codes_for_testing(): (u64, u64) { (E_WRONG_FEED, E_LANE_CLOSED) }
