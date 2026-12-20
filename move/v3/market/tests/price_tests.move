#[test_only]
module essey_v3_market::price_tests;

use essey_v3_market::fixture as f;
use essey_v3_market::price;
use std::unit_test::assert_eq;
use sui::clock;
use sui::test_scenario as ts;

const P: u64 = 100_000_000;

macro fun with_clock($body: |&clock::Clock|) {
    let mut sc = ts::begin(@0x1);
    let mut c = clock::create_for_testing(sc.ctx());
    c.set_for_testing(f::t0_ms());
    $body(&c);
    c.destroy_for_testing();
    sc.end();
}

fun now_s(): u64 { f::t0_ms() / 1000 }

#[test]
fun the_abort_codes_are_the_market_register() {
    let (stale, wide, non_pos, expo) = price::codes_for_testing();
    assert_eq!(stale, 45_001);
    assert_eq!(wide, 45_002);
    assert_eq!(non_pos, 45_003);
    assert_eq!(expo, 45_004);
}

#[test]
fun a_fresh_narrow_reading_carries_every_field() {
    with_clock!(|c| {
        let r = f::reading_raw(c, f::feed(), false, P, 100, now_s() - 7, false, 98_000_000, 90, now_s() - 3, true, 8);
        assert_eq!(r.spot(), P);
        assert_eq!(r.ema(), 98_000_000);
        assert_eq!(r.expo(), 8);
        assert_eq!(r.publish_s(), now_s() - 7);
        assert_eq!(r.feed_id(), f::feed());
        assert_eq!(r.oracle(), std::type_name::with_original_ids<f::TestOracle>());
    });
}

#[test]
fun the_age_bound_is_inclusive_on_both_sides() {
    with_clock!(|c| {
        f::reading_raw(c, f::feed(), false, P, 1, now_s() - 300, false, P, 1, now_s() + 300, true, 8);
    });
}

#[test, expected_failure(abort_code = price::E_STALE)]
fun a_spot_one_second_too_old_is_stale() {
    with_clock!(|c| { f::reading_raw(c, f::feed(), false, P, 1, now_s() - 301, false, P, 1, now_s(), true, 8); });
}

#[test, expected_failure(abort_code = price::E_STALE)]
fun an_ema_one_second_too_old_is_stale() {
    with_clock!(|c| { f::reading_raw(c, f::feed(), false, P, 1, now_s(), false, P, 1, now_s() - 301, true, 8); });
}

#[test, expected_failure(abort_code = price::E_STALE)]
fun a_spot_dated_past_max_age_ahead_is_stale() {
    with_clock!(|c| { f::reading_raw(c, f::feed(), false, P, 1, now_s() + 301, false, P, 1, now_s(), true, 8); });
}

#[test, expected_failure(abort_code = price::E_STALE)]
fun an_ema_dated_past_max_age_ahead_is_stale() {
    with_clock!(|c| { f::reading_raw(c, f::feed(), false, P, 1, now_s(), false, P, 1, now_s() + 301, true, 8); });
}

#[test]
fun confidence_at_exactly_one_percent_passes() {
    with_clock!(|c| { f::reading_raw(c, f::feed(), false, P, P / 100, now_s(), false, P, P / 100, now_s(), true, 8); });
}

#[test, expected_failure(abort_code = price::E_WIDE_CONFIDENCE)]
fun spot_confidence_one_unit_over_one_percent_is_wide() {
    with_clock!(|c| { f::reading_raw(c, f::feed(), false, P, P / 100 + 1, now_s(), false, P, 1, now_s(), true, 8); });
}

#[test, expected_failure(abort_code = price::E_WIDE_CONFIDENCE)]
fun ema_confidence_one_unit_over_one_percent_is_wide() {
    with_clock!(|c| { f::reading_raw(c, f::feed(), false, P, 1, now_s(), false, P, P / 100 + 1, now_s(), true, 8); });
}

#[test, expected_failure(abort_code = price::E_WIDE_CONFIDENCE)]
fun an_ema_conf_narrow_for_spot_but_wide_for_the_ema_is_refused() {
    with_clock!(|c| { f::reading_raw(c, f::feed(), false, P, 1, now_s(), false, P / 2, P / 100, now_s(), true, 8); });
}

#[test, expected_failure(abort_code = price::E_WIDE_CONFIDENCE)]
fun a_spot_conf_narrow_for_the_ema_but_wide_for_spot_is_refused() {
    with_clock!(|c| { f::reading_raw(c, f::feed(), false, P / 2, P / 100, now_s(), false, P, 1, now_s(), true, 8); });
}

#[test, expected_failure(abort_code = price::E_NON_POSITIVE)]
fun a_negative_spot_is_refused() {
    with_clock!(|c| { f::reading_raw(c, f::feed(), true, P, 1, now_s(), false, P, 1, now_s(), true, 8); });
}

#[test, expected_failure(abort_code = price::E_NON_POSITIVE)]
fun a_zero_spot_is_refused() {
    with_clock!(|c| { f::reading_raw(c, f::feed(), false, 0, 0, now_s(), false, P, 1, now_s(), true, 8); });
}

#[test, expected_failure(abort_code = price::E_NON_POSITIVE)]
fun a_negative_ema_is_refused() {
    with_clock!(|c| { f::reading_raw(c, f::feed(), false, P, 1, now_s(), true, P, 1, now_s(), true, 8); });
}

#[test, expected_failure(abort_code = price::E_NON_POSITIVE)]
fun a_zero_ema_is_refused() {
    with_clock!(|c| { f::reading_raw(c, f::feed(), false, P, 1, now_s(), false, 0, 0, now_s(), true, 8); });
}

#[test, expected_failure(abort_code = price::E_BAD_EXPONENT)]
fun a_positive_exponent_is_refused() {
    with_clock!(|c| { f::reading_raw(c, f::feed(), false, P, 1, now_s(), false, P, 1, now_s(), false, 8); });
}

#[test]
fun exponent_eighteen_is_the_largest_accepted() {
    with_clock!(|c| { f::reading_raw(c, f::feed(), false, P, 1, now_s(), false, P, 1, now_s(), true, 18); });
}

#[test, expected_failure(abort_code = price::E_BAD_EXPONENT)]
fun exponent_nineteen_is_refused() {
    with_clock!(|c| { f::reading_raw(c, f::feed(), false, P, 1, now_s(), false, P, 1, now_s(), true, 19); });
}

#[test]
fun the_published_bounds_are_the_justified_constants() {
    assert_eq!(price::max_age_s(), 300);
    assert_eq!(price::max_conf_bps(), 100);
    assert_eq!(price::max_expo(), 18);
}

#[test]
fun each_band_is_measured_against_its_own_price() {
    with_clock!(|c| { f::reading_raw(c, f::feed(), false, P, P / 100, now_s(), false, P / 2, 1, now_s(), true, 8); });
}
