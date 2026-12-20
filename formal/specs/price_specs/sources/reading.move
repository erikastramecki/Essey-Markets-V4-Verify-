/// V3 reading integrity. `accepted` is the whole acceptance rule of `price::new`: both prices positive, a negative
/// exponent of magnitude at most 18, both publish times within 300 s of the clock, each confidence at most 1% of its
/// price. `price::new` returns exactly when it holds, and the `Reading` carries the arguments unchanged. The stand-in
/// reader returns exactly when the stored feed passes the same rule, and its `Reading` is what the feed holds.
module essey_v4_price_specs::reading;

use essey_v3_market::price::{Self, Reading};
use essey_v3_oracle_local::standin::{Self, PriceInfoObject};
use essey_v3_oracle_local::standin_oracle::{Self, StandinOracle};
use std::type_name;
use sui::clock::Clock;

#[mode(spec), ext(spec_only)]
use prover::prover::{asserts, ensures};

#[ext(pure)]
public fun within_300(now_s: u64, publish_s: u64): bool {
    (now_s as u128) <= (publish_s as u128) + 300 && (publish_s as u128) <= (now_s as u128) + 300
}

#[ext(pure)]
public fun accepted(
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
    now_s: u64,
): bool {
    !spot_negative && spot > 0 && !ema_negative && ema > 0 && expo_negative && expo <= 18
        && within_300(now_s, spot_publish_s) && within_300(now_s, ema_publish_s)
        && (spot_conf as u128) * 100 <= (spot as u128) && (ema_conf as u128) * 100 <= (ema as u128)
}

#[mode(spec), ext(spec(prove, target = essey_v3_market::price::new))]
fun new_spec<W: drop>(
    witness: W,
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
    asserts(
        accepted(
            spot_negative, spot, spot_conf, spot_publish_s, ema_negative, ema, ema_conf, ema_publish_s, expo_negative,
            expo, clock.timestamp_ms() / 1000,
        ),
    );
    let r = price::new(
        witness, feed_id, spot_negative, spot, spot_conf, spot_publish_s, ema_negative, ema, ema_conf, ema_publish_s,
        expo_negative, expo, clock,
    );
    ensures(r.oracle() == type_name::with_original_ids<W>());
    ensures(r.feed_id() == feed_id);
    ensures(r.spot() == spot);
    ensures(r.ema() == ema);
    ensures((r.expo() as u64) == expo);
    ensures(r.publish_s() == spot_publish_s.min(ema_publish_s));
    r
}

#[mode(spec), ext(spec(prove, target = essey_v3_oracle_local::standin_oracle::read))]
fun read_spec(obj: &PriceInfoObject, clock: &Clock): Reading {
    let info = standin::price_info(obj);
    let (spot, ema) = (standin::spot(info), standin::ema(info));
    asserts(
        accepted(
            standin::is_negative(&spot), standin::magnitude(&spot), standin::conf(&spot), standin::timestamp(&spot),
            standin::is_negative(&ema), standin::magnitude(&ema), standin::conf(&ema), standin::timestamp(&ema),
            standin::expo_negative(&spot), standin::expo_magnitude(&spot), clock.timestamp_ms() / 1000,
        ),
    );
    let r = standin_oracle::read(obj, clock);
    ensures(r.oracle() == type_name::with_original_ids<StandinOracle>());
    ensures(r.feed_id() == object::id(obj));
    ensures(r.spot() == standin::magnitude(&spot));
    ensures(r.ema() == standin::magnitude(&ema));
    ensures((r.expo() as u64) == standin::expo_magnitude(&spot));
    ensures(r.publish_s() == standin::timestamp(&spot).min(standin::timestamp(&ema)));
    r
}
