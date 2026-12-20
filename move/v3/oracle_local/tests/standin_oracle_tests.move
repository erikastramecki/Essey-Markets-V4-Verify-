#[test_only]
module essey_v3_oracle_local::standin_oracle_tests;

use essey_v3_market::price;
use essey_v3_oracle_local::standin::{Self, PriceInfoObject, StandinAdminCap};
use essey_v3_oracle_local::standin_oracle::{Self, StandinOracle};
use std::unit_test::{assert_eq, destroy};
use sui::clock::{Self, Clock};
use sui::test_scenario::{Self as ts, Scenario};

const NOW_S: u64 = 1_792_722_749;
const SEED: u64 = 98_940_807;

fun setup(published_s: u64): (Scenario, Clock, StandinAdminCap) {
    let mut sc = ts::begin(@0xd);
    let mut c = clock::create_for_testing(sc.ctx());
    c.set_for_testing(NOW_S * 1000);
    let cap = standin::create(b"sui/usd", SEED, 10_000, 8, published_s, sc.ctx());
    sc.next_tx(@0xd);
    (sc, c, cap)
}

fun read(sc: &Scenario, c: &Clock): (u64, u64, u8, u64, ID, ID) {
    let obj = sc.take_shared<PriceInfoObject>();
    let r = standin_oracle::read(&obj, c);
    let (a, b, e, p, f, id) = (r.spot(), r.ema(), r.expo(), r.publish_s(), r.feed_id(), object::id(&obj));
    assert_eq!(r.oracle(), std::type_name::with_original_ids<StandinOracle>());
    ts::return_shared(obj);
    (a, b, e, p, f, id)
}

#[test]
fun the_abort_codes_are_45901_and_45902() {
    let (wrong, zero) = standin::codes_for_testing();
    assert_eq!(wrong, 45_901);
    assert_eq!(zero, 45_902);
}

#[test]
fun a_fresh_stand_in_reads_as_its_fields_under_this_witness() {
    let (sc, c, cap) = setup(NOW_S - 30);
    let (spot, ema, expo, publish_s, feed, obj_id) = read(&sc, &c);
    assert_eq!(spot, SEED);
    assert_eq!(ema, SEED);
    assert_eq!(expo, 8);
    assert_eq!(publish_s, NOW_S - 30);
    assert_eq!(feed, obj_id);
    destroy(cap);
    c.destroy_for_testing();
    sc.end();
}

#[test]
fun a_set_moves_spot_and_ema_apart() {
    let (mut sc, c, cap) = setup(NOW_S);
    let mut obj = sc.take_shared<PriceInfoObject>();
    standin::set(&cap, &mut obj, 39_999_999, 1, 40_000_000, 1, NOW_S);
    ts::return_shared(obj);
    sc.next_tx(@0xd);
    let (spot, ema, _, _, _, _) = read(&sc, &c);
    assert_eq!(spot, 39_999_999);
    assert_eq!(ema, 40_000_000);
    destroy(cap);
    c.destroy_for_testing();
    sc.end();
}

#[test, expected_failure(abort_code = price::E_STALE)]
fun a_stand_in_one_second_past_max_age_is_refused() {
    let (sc, c, cap) = setup(NOW_S - 301);
    read(&sc, &c);
    destroy(cap);
    c.destroy_for_testing();
    sc.end();
}

#[test]
fun a_stand_in_exactly_at_max_age_reads() {
    let (sc, c, cap) = setup(NOW_S - 300);
    read(&sc, &c);
    destroy(cap);
    c.destroy_for_testing();
    sc.end();
}

#[test, expected_failure(abort_code = price::E_WIDE_CONFIDENCE)]
fun a_stand_in_with_a_wide_band_is_refused() {
    let (mut sc, c, cap) = setup(NOW_S);
    let mut obj = sc.take_shared<PriceInfoObject>();
    standin::set(&cap, &mut obj, SEED, SEED / 100 + 1, SEED, 1, NOW_S);
    ts::return_shared(obj);
    sc.next_tx(@0xd);
    read(&sc, &c);
    destroy(cap);
    c.destroy_for_testing();
    sc.end();
}

#[test, expected_failure(abort_code = price::E_WIDE_CONFIDENCE)]
fun a_stand_in_with_a_wide_ema_band_is_refused() {
    let (mut sc, c, cap) = setup(NOW_S);
    let mut obj = sc.take_shared<PriceInfoObject>();
    standin::set(&cap, &mut obj, SEED, 1, SEED, SEED / 100 + 1, NOW_S);
    ts::return_shared(obj);
    sc.next_tx(@0xd);
    read(&sc, &c);
    destroy(cap);
    c.destroy_for_testing();
    sc.end();
}

#[test]
fun the_stand_in_exponent_is_forwarded() {
    let mut sc = ts::begin(@0xd);
    let mut c = clock::create_for_testing(sc.ctx());
    c.set_for_testing(NOW_S * 1000);
    let cap = standin::create(b"sui/usd", 989_408, 100, 6, NOW_S, sc.ctx());
    sc.next_tx(@0xd);
    let (spot, _, expo, _, _, _) = read(&sc, &c);
    assert_eq!(spot, 989_408);
    assert_eq!(expo, 6);
    destroy(cap);
    c.destroy_for_testing();
    sc.end();
}

#[test]
fun exponent_eighteen_reads() {
    let mut sc = ts::begin(@0xd);
    let mut c = clock::create_for_testing(sc.ctx());
    c.set_for_testing(NOW_S * 1000);
    let cap = standin::create(b"sui/usd", 1_000, 1, 18, NOW_S, sc.ctx());
    sc.next_tx(@0xd);
    let (_, _, expo, _, _, _) = read(&sc, &c);
    assert_eq!(expo, 18);
    destroy(cap);
    c.destroy_for_testing();
    sc.end();
}

#[test, expected_failure(abort_code = price::E_BAD_EXPONENT)]
fun exponent_nineteen_is_refused() {
    let mut sc = ts::begin(@0xd);
    let mut c = clock::create_for_testing(sc.ctx());
    c.set_for_testing(NOW_S * 1000);
    let cap = standin::create(b"sui/usd", 1_000, 1, 19, NOW_S, sc.ctx());
    sc.next_tx(@0xd);
    read(&sc, &c);
    destroy(cap);
    c.destroy_for_testing();
    sc.end();
}

#[test, expected_failure(abort_code = standin::E_ZERO_PRICE)]
fun a_zero_price_is_refused_at_create() {
    let mut sc = ts::begin(@0xd);
    let cap = standin::create(b"sui/usd", 0, 0, 8, NOW_S, sc.ctx());
    destroy(cap);
    sc.end();
}

#[test, expected_failure(abort_code = standin::E_ZERO_PRICE)]
fun a_zero_ema_is_refused_at_set() {
    let (mut sc, c, cap) = setup(NOW_S);
    let mut obj = sc.take_shared<PriceInfoObject>();
    standin::set(&cap, &mut obj, SEED, 1, 0, 0, NOW_S);
    ts::return_shared(obj);
    destroy(cap);
    c.destroy_for_testing();
    sc.end();
}

#[test, expected_failure(abort_code = standin::E_WRONG_FEED)]
fun set_refuses_a_cap_for_another_object() {
    let (mut sc, c, cap) = setup(NOW_S);
    let other = standin::create(b"other", SEED, 1, 8, NOW_S, sc.ctx());
    sc.next_tx(@0xd);
    let mut obj = sc.take_shared_by_id<PriceInfoObject>(standin::feed(&other));
    standin::set(&cap, &mut obj, SEED, 1, SEED, 1, NOW_S);
    ts::return_shared(obj);
    destroy(cap);
    destroy(other);
    c.destroy_for_testing();
    sc.end();
}
