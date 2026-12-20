/// TEST-ONLY. Not Pyth. Field layout mirrors the V2 stand-in, which mirrors testnet Pyth
/// `PriceInfoObject`. Copied into this package so V3 does not depend on a V2 package (E-33).
/// Localnet, and a labelled testnet test market. Abort codes are 45_901 and 45_902.
module essey_v3_oracle_local::standin;

const E_WRONG_FEED: u64 = 45_901;
const E_ZERO_PRICE: u64 = 45_902;

public struct I64 has copy, drop, store { negative: bool, magnitude: u64 }

public struct Price has copy, drop, store { price: I64, conf: u64, expo: I64, timestamp: u64 }

public struct PriceIdentifier has copy, drop, store { bytes: vector<u8> }

public struct PriceFeed has copy, drop, store { price_identifier: PriceIdentifier, price: Price, ema_price: Price }

public struct PriceInfo has copy, drop, store { attestation_time: u64, arrival_time: u64, price_feed: PriceFeed }

public struct PriceInfoObject has key, store { id: UID, price_info: PriceInfo }

public struct StandinAdminCap has key, store { id: UID, feed: ID }

public fun create(
    identifier: vector<u8>,
    price: u64,
    conf: u64,
    expo: u64,
    timestamp_s: u64,
    ctx: &mut TxContext,
): StandinAdminCap {
    assert!(price > 0, E_ZERO_PRICE);
    let p = new_price(price, conf, expo, timestamp_s);
    let feed = PriceFeed { price_identifier: PriceIdentifier { bytes: identifier }, price: p, ema_price: p };
    let info = PriceInfo { attestation_time: timestamp_s, arrival_time: timestamp_s, price_feed: feed };
    let obj = PriceInfoObject { id: object::new(ctx), price_info: info };
    let cap = StandinAdminCap { id: object::new(ctx), feed: object::id(&obj) };
    transfer::share_object(obj);
    cap
}

public fun set(
    cap: &StandinAdminCap,
    obj: &mut PriceInfoObject,
    price: u64,
    conf: u64,
    ema: u64,
    ema_conf: u64,
    timestamp_s: u64,
) {
    assert!(cap.feed == object::id(obj), E_WRONG_FEED);
    assert!(price > 0 && ema > 0, E_ZERO_PRICE);
    let expo = obj.price_info.price_feed.price.expo.magnitude;
    obj.price_info.price_feed.price = new_price(price, conf, expo, timestamp_s);
    obj.price_info.price_feed.ema_price = new_price(ema, ema_conf, expo, timestamp_s);
    obj.price_info.attestation_time = timestamp_s;
    obj.price_info.arrival_time = timestamp_s;
}

public fun feed(cap: &StandinAdminCap): ID { cap.feed }

public fun price_info(obj: &PriceInfoObject): &PriceInfo { &obj.price_info }

public fun spot(info: &PriceInfo): Price { info.price_feed.price }

public fun ema(info: &PriceInfo): Price { info.price_feed.ema_price }

public fun identifier(info: &PriceInfo): vector<u8> { info.price_feed.price_identifier.bytes }

public fun magnitude(p: &Price): u64 { p.price.magnitude }

public fun is_negative(p: &Price): bool { p.price.negative }

public fun conf(p: &Price): u64 { p.conf }

public fun expo_magnitude(p: &Price): u64 { p.expo.magnitude }

public fun expo_negative(p: &Price): bool { p.expo.negative }

public fun timestamp(p: &Price): u64 { p.timestamp }

#[test_only]
public fun codes_for_testing(): (u64, u64) { (E_WRONG_FEED, E_ZERO_PRICE) }

fun new_price(price: u64, conf: u64, expo: u64, timestamp: u64): Price {
    Price {
        price: I64 { negative: false, magnitude: price },
        conf,
        expo: I64 { negative: true, magnitude: expo },
        timestamp,
    }
}
