/// V3 copy of the testnet Pyth reader. This is not an edit of `essey_oracle_pyth`.
/// It builds an `essey_v3_market::price::Reading`. Abort codes are 45_501 and 45_502.
/// Testnet Pyth only: the git dependency is the testnet manifest, and there is no mainnet replacement.
module essey_v3_oracle_pyth::pyth_oracle;

use essey_v3_market::price::{Self, Reading};
use pyth::i64::{Self, I64};
use pyth::price::{Self as pyth_price, Price};
use pyth::price_feed;
use pyth::price_info::{Self, PriceInfoObject};
use sui::clock::Clock;

public struct PythOracle has drop {}

/// A SUI loan market is created with this witness, not `PythOracle`. `market::assert_reading` keys on the witness
/// type, so `read`'s uninverted SUI/USD quote cannot satisfy `Market<USD, SUI>`.
public struct PythOracleInverse has drop {}

const E_INVERSE_ZERO: u64 = 45_501;
/// Magnitude or confidence does not fit in u64 at the spot exponent, or the spot exponent is negative
/// while the EMA exponent is not. A non-negative spot exponent is not this abort; price::new rejects it.
/// On the inverse path: an EMA quote `rejected_forward` refuses that `price::new` would still accept.
const E_SCALE_OVERFLOW: u64 = 45_502;

public fun read(obj: &PriceInfoObject, clock: &Clock): Reading {
    let info = price_info::get_price_info_from_price_info_object(obj);
    let feed = price_info::get_price_feed(&info);
    from_prices(object::id(obj), &price_feed::get_price(feed), &price_feed::get_ema_price(feed), clock)
}

/// Inverse of the same Pyth object: whole units of the forward quote per 1 unit of the base, floored.
/// Confidence is rounded up. Spot and EMA keep their publish times, so `price::new` still enforces staleness.
public fun read_inverse(obj: &PriceInfoObject, clock: &Clock): Reading {
    let info = price_info::get_price_info_from_price_info_object(obj);
    let feed = price_info::get_price_feed(&info);
    from_prices_inverse(object::id(obj), &price_feed::get_price(feed), &price_feed::get_ema_price(feed), clock)
}

/// Private: pyth::price::new is public, so a public from_prices let anyone mint a Reading for the market's feed id at a
/// price of their choosing (audit F1). `read` is the only way in; tests reach the mapping through the wrapper below.
fun from_prices(feed_id: ID, spot: &Price, ema: &Price, clock: &Clock): Reading {
    let expo = pyth_price::get_expo(spot);
    let ema_expo = pyth_price::get_expo(ema);
    // The Reading has one exponent, the spot's. An EMA at another negative exponent is the same
    // dollars only after its magnitude and confidence are rewritten into that exponent.
    // A positive EMA exponent is not rewritten as if it were negative. A positive spot exponent is
    // left for price::new, which refuses it.
    let (ema_mag, ema_conf) = if (i64::get_is_negative(&expo) && i64::get_is_negative(&ema_expo)) {
        align_to_expo(
            magnitude(&pyth_price::get_price(ema)),
            pyth_price::get_conf(ema),
            magnitude(&ema_expo),
            magnitude(&expo),
        )
    } else if (i64::get_is_negative(&expo)) {
        abort E_SCALE_OVERFLOW
    } else {
        (magnitude(&pyth_price::get_price(ema)), pyth_price::get_conf(ema))
    };
    price::new(
        PythOracle {},
        feed_id,
        i64::get_is_negative(&pyth_price::get_price(spot)),
        magnitude(&pyth_price::get_price(spot)),
        pyth_price::get_conf(spot),
        pyth_price::get_timestamp(spot),
        i64::get_is_negative(&pyth_price::get_price(ema)),
        ema_mag,
        ema_conf,
        pyth_price::get_timestamp(ema),
        i64::get_is_negative(&expo),
        magnitude(&expo),
        clock,
    )
}

/// Integer rescale of a magnitude quoted at negative exponent `from_expo` into negative exponent `to_expo`.
/// `diff` is a non-negative integer. `factor` is 10^diff from integer `pow`, not a float.
/// Coarser to finer (from < to) multiplies. Finer to coarser divides; confidence rounds up by
/// `(conf + factor - 1) / factor`. A product that does not fit in u64 aborts. There is no clamp.
/// from_prices calls this only when both exponents are negative. A non-negative spot exponent is
/// passed through to price::new, which aborts EBadExponent. Dollars are mag * 10^(-expo).
fun align_to_expo(mag: u64, conf: u64, from_expo: u64, to_expo: u64): (u64, u64) {
    if (from_expo == to_expo) return (mag, conf);
    let diff = if (from_expo > to_expo) from_expo - to_expo else to_expo - from_expo;
    assert!(diff <= 18, E_SCALE_OVERFLOW);
    let factor = pow10((diff as u8));
    let cap = (std::u64::max_value!() as u256);
    if (from_expo < to_expo) {
        let m = (mag as u256) * factor;
        let c = (conf as u256) * factor;
        assert!(m <= cap && c <= cap, E_SCALE_OVERFLOW);
        (m as u64, c as u64)
    } else {
        let m = (mag as u256) / factor;
        let c = ((conf as u256) + factor - 1) / factor;
        assert!(m <= cap && c <= cap, E_SCALE_OVERFLOW);
        (m as u64, c as u64)
    }
}

fun magnitude(i: &I64): u64 {
    if (i64::get_is_negative(i)) i64::get_magnitude_if_negative(i) else i64::get_magnitude_if_positive(i)
}

fun rejected_forward(px: &I64, expo: &I64): bool {
    i64::get_is_negative(px) || magnitude(px) == 0 || !i64::get_is_negative(expo) || magnitude(expo) > 18
}

/// Never returns. A quote `price::new` refuses on `read`'s arguments aborts there with its own code. Otherwise only
/// the EMA exponent was rejected, which `price::new` does not check, so this aborts 45_502 instead of returning the
/// uninverted quote under `PythOracleInverse`.
fun abort_uninverted(feed_id: ID, spot: &Price, ema: &Price, clock: &Clock): Reading {
    let expo = pyth_price::get_expo(spot);
    let _ = price::new(
        PythOracleInverse {},
        feed_id,
        i64::get_is_negative(&pyth_price::get_price(spot)),
        magnitude(&pyth_price::get_price(spot)),
        pyth_price::get_conf(spot),
        pyth_price::get_timestamp(spot),
        i64::get_is_negative(&pyth_price::get_price(ema)),
        magnitude(&pyth_price::get_price(ema)),
        pyth_price::get_conf(ema),
        pyth_price::get_timestamp(ema),
        i64::get_is_negative(&expo),
        magnitude(&expo),
        clock,
    );
    abort E_SCALE_OVERFLOW
}

fun from_prices_inverse(feed_id: ID, spot: &Price, ema: &Price, clock: &Clock): Reading {
    let spot_px = pyth_price::get_price(spot);
    let ema_px = pyth_price::get_price(ema);
    let spot_expo = pyth_price::get_expo(spot);
    let ema_expo = pyth_price::get_expo(ema);
    if (rejected_forward(&spot_px, &spot_expo) || rejected_forward(&ema_px, &ema_expo)) {
        return abort_uninverted(feed_id, spot, ema, clock)
    };
    let (s_mag, s_exp) = invert_floor(magnitude(&spot_px), magnitude(&spot_expo));
    let (e_mag, e_exp) = invert_floor(magnitude(&ema_px), magnitude(&ema_expo));
    let expo = if (s_exp < e_exp) s_exp else e_exp;
    let s_mag = scale_price(s_mag, s_exp, expo);
    let e_mag = scale_price(e_mag, e_exp, expo);
    assert!(s_mag > 0 && e_mag > 0, E_INVERSE_ZERO);
    price::new(
        PythOracleInverse {},
        feed_id,
        false,
        s_mag,
        conf_ceil(pyth_price::get_conf(spot), magnitude(&spot_px), magnitude(&spot_expo), expo),
        pyth_price::get_timestamp(spot),
        false,
        e_mag,
        conf_ceil(pyth_price::get_conf(ema), magnitude(&ema_px), magnitude(&ema_expo), expo),
        pyth_price::get_timestamp(ema),
        true,
        expo,
        clock,
    )
}

/// floor(10^forward_expo / mag) fitted into a u64, preferring `forward_expo` and never rounding up.
fun invert_floor(mag: u64, forward_expo: u64): (u64, u64) {
    let cap = (std::u64::max_value!() as u256);
    let mut out = forward_expo;
    let mut quote = pow10_sum(forward_expo, out) / (mag as u256);
    while (quote > cap) {
        out = out - 1;
        quote = quote / 10;
    };
    while (quote == 0 && out < 18) {
        out = out + 1;
        quote = pow10_sum(forward_expo, out) / (mag as u256);
    };
    assert!(quote > 0, E_INVERSE_ZERO);
    (quote as u64, out)
}

fun scale_price(mag: u64, from: u64, to: u64): u64 {
    if (from == to) mag else ((mag as u256) / pow10((from - to) as u8) as u64)
}

/// ceil(conf * 10^(forward_expo + out_expo) / mag^2). A u64 overflow saturates, which fails the 100 bps check.
fun conf_ceil(conf: u64, mag: u64, forward_expo: u64, out_expo: u64): u64 {
    if (conf == 0) return 0;
    let den = (mag as u256) * (mag as u256);
    let c = ((conf as u256) * pow10_sum(forward_expo, out_expo) + den - 1) / den;
    let cap = (std::u64::max_value!() as u256);
    if (c > cap) std::u64::max_value!() else (c as u64)
}

fun pow10(e: u8): u256 { std::u256::pow(10, e) }

fun pow10_sum(a: u64, b: u64): u256 { pow10((a + b) as u8) }

#[test_only]
public fun codes_for_testing(): (u64, u64) { (E_INVERSE_ZERO, E_SCALE_OVERFLOW) }

#[test_only]
public fun from_prices_for_testing(feed_id: ID, spot: &Price, ema: &Price, clock: &Clock): Reading {
    from_prices(feed_id, spot, ema, clock)
}

#[test_only]
public fun from_prices_inverse_for_testing(feed_id: ID, spot: &Price, ema: &Price, clock: &Clock): Reading {
    from_prices_inverse(feed_id, spot, ema, clock)
}
