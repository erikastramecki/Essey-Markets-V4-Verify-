/// A5 unpriced door. `assert_open` returns only when the feed is down or the collateral pool is in its heartbeat
/// reserve. `in_reserve` is `next_index + 2 * reserved_pairs + 2 * pairs + 64 > 2^20`, and
/// `pool::assert_new_business_room` returns only outside it. `standin_down` aborts only on a wrong feed, and is true
/// exactly when the stored feed fails `reading::accepted`, the rule under which `standin_oracle::read` returns.
/// `pyth_down` aborts only on a wrong feed: it returns exactly for the market's own Pyth feed. Each Pyth reader stamps
/// its own witness type and the object's id on the reading.
module essey_v4_price_specs::door;

use essey_v3_market::market::Market;
use essey_v3_market::price::Reading;
use essey_v3_oracle_local::standin::{Self, PriceInfoObject as StandinPrice};
use essey_v3_oracle_local::standin_oracle::StandinOracle;
use essey_v3_oracle_pyth::pyth_oracle::{Self, PythOracle, PythOracleInverse};
use essey_v4::unpriced;
use essey_v4_pool::pool::{Self, Pool};
use essey_v4_price_specs::reading::accepted;
use pyth::price_info::PriceInfoObject;
use std::type_name;
use sui::clock::Clock;

#[mode(spec), ext(spec_only)]
use prover::prover::{asserts, ensures};

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::unpriced::in_reserve))]
fun in_reserve_spec<C>(p: &Pool<C>, pairs: u64): bool {
    let after = (p.next_index() as u128) + 2 * (p.reserved_pairs() as u128) + 2 * (pairs as u128);
    let inside = unpriced::in_reserve(p, pairs);
    ensures(inside == (after + 64 > 1_048_576));
    inside
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::unpriced::assert_open))]
fun assert_open_spec<C>(feed_down: bool, pool_c: &Pool<C>, pairs: u64) {
    unpriced::assert_open(feed_down, pool_c, pairs);
    ensures(feed_down || unpriced::in_reserve(pool_c, pairs));
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_pool::pool::assert_new_business_room))]
fun assert_new_business_room_spec<C>(p: &Pool<C>, pairs: u64) {
    pool::assert_new_business_room(p, pairs);
    ensures(!unpriced::in_reserve(p, pairs));
}

#[mode(spec), ext(spec(prove, target = essey_v4::unpriced::standin_down))]
fun standin_down_spec<C, L>(m: &Market<C, L>, obj: &StandinPrice, clock: &Clock): bool {
    let (oracle, feed) = m.oracle_of();
    asserts(oracle == type_name::with_original_ids<StandinOracle>() && feed == object::id(obj));
    let info = standin::price_info(obj);
    let (spot, ema) = (standin::spot(info), standin::ema(info));
    let down = unpriced::standin_down(m, obj, clock);
    ensures(
        down == !accepted(
            standin::is_negative(&spot), standin::magnitude(&spot), standin::conf(&spot), standin::timestamp(&spot),
            standin::is_negative(&ema), standin::magnitude(&ema), standin::conf(&ema), standin::timestamp(&ema),
            standin::expo_negative(&spot), standin::expo_magnitude(&spot), clock.timestamp_ms() / 1000,
        ),
    );
    down
}

#[mode(spec), ext(spec(prove, target = essey_v4::unpriced::pyth_down))]
fun pyth_down_spec<C, L>(m: &Market<C, L>, obj: &PriceInfoObject, clock: &Clock): bool {
    let (oracle, feed) = m.oracle_of();
    asserts(
        (oracle == type_name::with_original_ids<PythOracleInverse>()
            || oracle == type_name::with_original_ids<PythOracle>()) && feed == object::id(obj),
    );
    unpriced::pyth_down(m, obj, clock)
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v3_oracle_pyth::pyth_oracle::read))]
fun pyth_read_spec(obj: &PriceInfoObject, clock: &Clock): Reading {
    let r = pyth_oracle::read(obj, clock);
    ensures(r.oracle() == type_name::with_original_ids<PythOracle>());
    ensures(r.feed_id() == object::id(obj));
    r
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v3_oracle_pyth::pyth_oracle::read_inverse))]
fun pyth_read_inverse_spec(obj: &PriceInfoObject, clock: &Clock): Reading {
    let r = pyth_oracle::read_inverse(obj, clock);
    ensures(r.oracle() == type_name::with_original_ids<PythOracleInverse>());
    ensures(r.feed_id() == object::id(obj));
    r
}
