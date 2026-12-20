/// The price seam. Loan and liquidation code read only `Reading`. An oracle package builds one with its
/// witness, and a market accepts only readings from the witness and feed it was created with.
/// Age is |clock_s - publish_s| <= 300 for spot and EMA. Confidence is conf * 10_000 <= price * 100.
/// The exponent cap is 18 (D-B6). Abort codes are the market range in §2.9.
module essey_v3_market::price;

use std::type_name::{Self, TypeName};
use sui::clock::Clock;

const E_STALE: u64 = 45_001;
const E_WIDE_CONFIDENCE: u64 = 45_002;
const E_NON_POSITIVE: u64 = 45_003;
const E_BAD_EXPONENT: u64 = 45_004;

const MAX_AGE_S: u64 = 300;
const MAX_CONF_BPS: u64 = 100;
const MAX_EXPO: u64 = 18;
const BPS: u64 = 10_000;

/// No store and no copy: it cannot outlive the transaction whose clock vouched for it.
public struct Reading has drop {
    oracle: TypeName,
    feed_id: ID,
    spot: u64,
    ema: u64,
    expo: u8,
    publish_s: u64,
}

/// Public because its callers are the separate oracle packages (0025 item 1). Any witness can
/// build a `Reading`; `market::assert_reading` refuses one whose `W` is not the market's (45_009).
public fun new<W: drop>(
    _witness: W,
    feed_id: ID,
    spot_negative: bool,
    spot: u64,
    spot_conf: u64,
    spot_publish_s: u64,
    ema_negative: bool,
    ema: u64,
    ema_conf: u64,
    ema_publish_s: u64,
    expo_negative: bool,
    expo: u64,
    clock: &Clock,
): Reading {
    assert!(!spot_negative && spot > 0 && !ema_negative && ema > 0, E_NON_POSITIVE);
    assert!(expo_negative && expo <= MAX_EXPO, E_BAD_EXPONENT);
    let now_s = clock.timestamp_ms() / 1000;
    assert!(now_s.diff(spot_publish_s) <= MAX_AGE_S && now_s.diff(ema_publish_s) <= MAX_AGE_S, E_STALE);
    assert!(narrow(spot, spot_conf) && narrow(ema, ema_conf), E_WIDE_CONFIDENCE);
    Reading {
        oracle: type_name::with_original_ids<W>(),
        feed_id,
        spot,
        ema,
        expo: expo as u8,
        publish_s: spot_publish_s.min(ema_publish_s),
    }
}

public fun oracle(r: &Reading): TypeName { r.oracle }

public fun feed_id(r: &Reading): ID { r.feed_id }

public fun spot(r: &Reading): u64 { r.spot }

public fun ema(r: &Reading): u64 { r.ema }

public fun expo(r: &Reading): u8 { r.expo }

public fun publish_s(r: &Reading): u64 { r.publish_s }

public fun max_age_s(): u64 { MAX_AGE_S }

public fun max_conf_bps(): u64 { MAX_CONF_BPS }

public fun max_expo(): u64 { MAX_EXPO }

#[test_only]
public fun codes_for_testing(): (u64, u64, u64, u64) {
    (E_STALE, E_WIDE_CONFIDENCE, E_NON_POSITIVE, E_BAD_EXPONENT)
}

fun narrow(price: u64, conf: u64): bool {
    (conf as u128) * (BPS as u128) <= (price as u128) * (MAX_CONF_BPS as u128)
}
