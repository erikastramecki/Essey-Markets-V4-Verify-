#[test_only]
module essey_v3_oracle_pyth::pyth_oracle_tests;

use essey_v3_market::price;
use essey_v3_oracle_pyth::pyth_oracle::{Self, PythOracle, PythOracleInverse};
use pyth::i64;
use pyth::price as pyth_price;
use std::unit_test::assert_eq;
use sui::clock;
use sui::test_scenario as ts;

/// Testnet SUI/USD 0x8678…d241 as read over GraphQL at checkpoint 398135782 (2026-10-23T03:15:53Z).
const PUBLISH_S: u64 = 1_792_725_280;
const READ_S: u64 = 1_792_725_353;

fun spot(): pyth_price::Price { pyth_price::new(i64::new(99_027_662, false), 104_019, i64::new(8, true), PUBLISH_S) }

fun ema(): pyth_price::Price { pyth_price::new(i64::new(98_475_743, false), 97_507, i64::new(8, true), PUBLISH_S) }

macro fun at($now_s: u64, $body: |&clock::Clock|) {
    let mut sc = ts::begin(@0x1);
    let mut c = clock::create_for_testing(sc.ctx());
    c.set_for_testing($now_s * 1000);
    $body(&c);
    c.destroy_for_testing();
    sc.end();
}

#[test]
fun the_live_testnet_sui_object_maps_field_for_field() {
    at!(READ_S, |c| {
        let feed = object::id_from_address(@0x867877562b5d8ac262d93b02062e04b428a2f9bfbb2f05b8af52e04cd98bd241);
        let r = pyth_oracle::from_prices_for_testing(feed, &spot(), &ema(), c);
        assert_eq!(r.spot(), 99_027_662);
        assert_eq!(r.ema(), 98_475_743);
        assert_eq!(r.expo(), 8);
        assert_eq!(r.publish_s(), PUBLISH_S);
        assert_eq!(r.feed_id(), feed);
        assert_eq!(r.oracle(), std::type_name::with_original_ids<PythOracle>());
    });
}

#[test, expected_failure(abort_code = price::E_STALE, location = essey_v3_market::price)]
fun g8_the_same_object_one_second_past_max_age_is_refused() {
    at!(PUBLISH_S + 301, |c| { pyth_oracle::from_prices_for_testing(object::id_from_address(@0x1), &spot(), &ema(), c); });
}

#[test, expected_failure(abort_code = price::E_NON_POSITIVE, location = essey_v3_market::price)]
fun a_negative_pyth_price_reaches_the_seam_as_negative() {
    at!(PUBLISH_S, |c| {
        let neg = pyth_price::new(i64::new(5, true), 0, i64::new(8, true), PUBLISH_S);
        pyth_oracle::from_prices_for_testing(object::id_from_address(@0x1), &neg, &ema(), c);
    });
}

#[test, expected_failure(abort_code = price::E_BAD_EXPONENT, location = essey_v3_market::price)]
fun a_positive_pyth_exponent_reaches_the_seam_as_positive() {
    at!(PUBLISH_S, |c| {
        let up = pyth_price::new(i64::new(99_027_662, false), 1, i64::new(8, false), PUBLISH_S);
        pyth_oracle::from_prices_for_testing(object::id_from_address(@0x1), &up, &ema(), c);
    });
}

#[test, expected_failure(abort_code = price::E_WIDE_CONFIDENCE, location = essey_v3_market::price)]
fun a_wide_pyth_band_is_refused() {
    at!(PUBLISH_S, |c| {
        let wide = pyth_price::new(i64::new(99_027_662, false), 990_277, i64::new(8, true), PUBLISH_S);
        pyth_oracle::from_prices_for_testing(object::id_from_address(@0x1), &wide, &ema(), c);
    });
}

#[test, expected_failure(abort_code = price::E_STALE, location = essey_v3_market::price)]
fun a_stale_spot_beside_a_fresh_ema_is_refused() {
    at!(PUBLISH_S + 301, |c| {
        let fresh_ema = pyth_price::new(i64::new(98_475_743, false), 97_507, i64::new(8, true), PUBLISH_S + 301);
        pyth_oracle::from_prices_for_testing(object::id_from_address(@0x1), &spot(), &fresh_ema, c);
    });
}

#[test, expected_failure(abort_code = price::E_STALE, location = essey_v3_market::price)]
fun a_fresh_spot_beside_a_stale_ema_is_refused() {
    at!(PUBLISH_S + 301, |c| {
        let fresh_spot = pyth_price::new(i64::new(99_027_662, false), 104_019, i64::new(8, true), PUBLISH_S + 301);
        pyth_oracle::from_prices_for_testing(object::id_from_address(@0x1), &fresh_spot, &ema(), c);
    });
}

#[test, expected_failure(abort_code = price::E_WIDE_CONFIDENCE, location = essey_v3_market::price)]
fun a_wide_pyth_ema_band_is_refused() {
    at!(PUBLISH_S, |c| {
        let wide = pyth_price::new(i64::new(98_475_743, false), 984_758, i64::new(8, true), PUBLISH_S);
        pyth_oracle::from_prices_for_testing(object::id_from_address(@0x1), &spot(), &wide, c);
    });
}

#[test]
fun the_pyth_exponent_is_forwarded() {
    at!(PUBLISH_S, |c| {
        let s6 = pyth_price::new(i64::new(990_276, false), 1_040, i64::new(6, true), PUBLISH_S);
        let e6 = pyth_price::new(i64::new(984_757, false), 975, i64::new(6, true), PUBLISH_S);
        let r = pyth_oracle::from_prices_for_testing(object::id_from_address(@0x1), &s6, &e6, c);
        assert_eq!(r.expo(), 6);
    });
}

fun px(mag: u64, conf: u64, expo: u64): pyth_price::Price {
    pyth_price::new(i64::new(mag, false), conf, i64::new(expo, true), PUBLISH_S)
}

/// 1 USD of collateral (6 dp) priced in SUI (9 dp) at this inverse quote.
fun sui_for_one_usd(price: u64, expo: u8): u64 {
    let num = 1_000_000u256 * (price as u256) * std::u256::pow(10, 9);
    let den = std::u256::pow(10, 6) * std::u256::pow(10, expo);
    (num / den) as u64
}

#[test]
fun two_dollars_inverts_to_half_a_sui_and_read_does_not() {
    at!(PUBLISH_S, |c| {
        let two = px(200_000_000, 1, 8);
        let feed = object::id_from_address(@0x1);
        let fwd = pyth_oracle::from_prices_for_testing(feed, &two, &two, c);
        let inv = pyth_oracle::from_prices_inverse_for_testing(feed, &two, &two, c);
        assert_eq!(fwd.spot(), 200_000_000);
        assert_eq!(fwd.oracle(), std::type_name::with_original_ids<PythOracle>());
        assert_eq!(inv.spot(), 50_000_000);
        assert_eq!(inv.ema(), 50_000_000);
        assert_eq!(inv.expo(), 8);
        assert_eq!(inv.publish_s(), PUBLISH_S);
        assert_eq!(inv.feed_id(), feed);
        assert_eq!(inv.oracle(), std::type_name::with_original_ids<PythOracleInverse>());
        assert_eq!(sui_for_one_usd(inv.spot(), inv.expo()), 500_000_000);
        assert_eq!(sui_for_one_usd(fwd.spot(), fwd.expo()), 2_000_000_000);
    });
}

#[test]
fun the_live_sui_usd_quote_inverts_without_widening_past_the_band() {
    at!(READ_S, |c| {
        let feed = object::id_from_address(@0x867877562b5d8ac262d93b02062e04b428a2f9bfbb2f05b8af52e04cd98bd241);
        let r = pyth_oracle::from_prices_inverse_for_testing(feed, &spot(), &ema(), c);
        assert_eq!(r.spot(), 100_981_885);
        assert_eq!(r.ema(), 101_547_850);
        assert_eq!(r.expo(), 8);
        assert_eq!(r.publish_s(), PUBLISH_S);
    });
}

#[test]
fun a_fraction_that_does_not_divide_floors_below_the_two_dollar_quote() {
    at!(PUBLISH_S, |c| {
        let off = px(200_000_001, 0, 8);
        let r = pyth_oracle::from_prices_inverse_for_testing(object::id_from_address(@0x1), &off, &off, c);
        assert_eq!(r.spot(), 49_999_999);
        assert_eq!(r.expo(), 8);
        assert_eq!(sui_for_one_usd(r.spot(), r.expo()), 499_999_990);
    });
}

#[test]
fun a_price_that_underflows_the_forward_exponent_raises_it_instead_of_rounding_to_zero() {
    at!(PUBLISH_S, |c| {
        let tiny = px(1_000_000_000_000_000_000, 0, 8);
        let r = pyth_oracle::from_prices_inverse_for_testing(object::id_from_address(@0x1), &tiny, &tiny, c);
        assert_eq!(r.expo(), 10);
        assert_eq!(r.spot(), 1);
    });
}

#[test]
fun spot_and_ema_exponents_meet_on_the_smaller_one() {
    at!(PUBLISH_S, |c| {
        let spot8 = px(200_000_000, 0, 8);
        let ema6 = px(200_000_000, 0, 6);
        let r = pyth_oracle::from_prices_inverse_for_testing(object::id_from_address(@0x1), &spot8, &ema6, c);
        assert_eq!(r.expo(), 6);
        assert_eq!(r.spot(), 500_000);
        assert_eq!(r.ema(), 5_000);
    });
}

#[test]
fun a_one_unit_price_at_exponent_18_shrinks_until_it_fits_in_u64() {
    at!(PUBLISH_S, |c| {
        let one = px(1, 0, 18);
        let r = pyth_oracle::from_prices_inverse_for_testing(object::id_from_address(@0x1), &one, &one, c);
        assert_eq!(r.expo(), 1);
        assert_eq!(r.spot(), 10_000_000_000_000_000_000);
    });
}

#[test]
fun the_largest_pyth_magnitude_still_inverts_instead_of_rounding_to_zero() {
    at!(PUBLISH_S, |c| {
        // pyth::i64's positive cap. At exponent -1 the reciprocal fits only as 1 * 10^(-18).
        let huge = px(9_223_372_036_854_775_807, 0, 1);
        let r = pyth_oracle::from_prices_inverse_for_testing(object::id_from_address(@0x1), &huge, &huge, c);
        assert_eq!(r.expo(), 18);
        assert_eq!(r.spot(), 1);
    });
}

#[test, expected_failure(abort_code = price::E_WIDE_CONFIDENCE, location = essey_v3_market::price)]
fun ceiling_the_inverse_band_refuses_a_forward_quote_that_sat_on_the_100_bps_line() {
    at!(PUBLISH_S, |c| {
        let on_the_line = px(300_000_000, 3_000_000, 8);
        pyth_oracle::from_prices_inverse_for_testing(object::id_from_address(@0x1), &on_the_line, &on_the_line, c);
    });
}

#[test, expected_failure(abort_code = price::E_NON_POSITIVE, location = essey_v3_market::price)]
fun a_negative_price_is_not_inverted() {
    at!(PUBLISH_S, |c| {
        let neg = pyth_price::new(i64::new(5, true), 0, i64::new(8, true), PUBLISH_S);
        pyth_oracle::from_prices_inverse_for_testing(object::id_from_address(@0x1), &neg, &ema(), c);
    });
}

#[test, expected_failure(abort_code = price::E_NON_POSITIVE, location = essey_v3_market::price)]
fun a_zero_price_is_not_inverted() {
    at!(PUBLISH_S, |c| {
        let zero = px(0, 0, 8);
        pyth_oracle::from_prices_inverse_for_testing(object::id_from_address(@0x1), &zero, &ema(), c);
    });
}

#[test, expected_failure(abort_code = price::E_BAD_EXPONENT, location = essey_v3_market::price)]
fun a_positive_exponent_is_not_inverted() {
    at!(PUBLISH_S, |c| {
        let up = pyth_price::new(i64::new(200_000_000, false), 1, i64::new(8, false), PUBLISH_S);
        pyth_oracle::from_prices_inverse_for_testing(object::id_from_address(@0x1), &up, &ema(), c);
    });
}

/// $2.00 at exponent -6 is magnitude 2_000_000. The forward Reading carries the spot exponent, so that EMA
/// has to be rescaled to exponent -8 (magnitude 200_000_000) or borrow_value treats it as $0.02.
#[test]
fun a_coarser_ema_exponent_is_scaled_onto_the_spot_exponent() {
    at!(PUBLISH_S, |c| {
        let spot = px(200_000_000, 1, 8);
        let ema = px(2_000_000, 1, 6);
        let r = pyth_oracle::from_prices_for_testing(object::id_from_address(@0x1), &spot, &ema, c);
        assert_eq!(r.expo(), 8);
        assert_eq!(r.spot(), 200_000_000);
        assert_eq!(r.ema(), 200_000_000);
    });
}

/// Four exponent steps are 10^4, not the two-step 10^2 case. $2.00 at -4 is magnitude 20_000;
/// at -12 it is 2_000_000_000_000. Both land on the spot's -8 magnitude exactly.
#[test]
fun a_four_step_exponent_gap_scales_by_ten_thousand_exactly() {
    at!(PUBLISH_S, |c| {
        let spot = px(200_000_000, 1, 8);
        let coarse = px(20_000, 1, 4);
        let fine = px(2_000_000_000_000, 1, 12);
        let up = pyth_oracle::from_prices_for_testing(object::id_from_address(@0x1), &spot, &coarse, c);
        let down = pyth_oracle::from_prices_for_testing(object::id_from_address(@0x1), &spot, &fine, c);
        assert_eq!(up.ema(), 200_000_000);
        assert_eq!(down.ema(), 200_000_000);
        assert_eq!(up.expo(), 8);
        assert_eq!(down.expo(), 8);
    });
}

#[test, expected_failure(abort_code = pyth_oracle::E_SCALE_OVERFLOW, location = essey_v3_oracle_pyth::pyth_oracle)]
fun scaling_a_magnitude_past_u64_aborts_instead_of_clamping() {
    at!(PUBLISH_S, |c| {
        // 10^18 fits in a Pyth i64. Times 10^4 it does not fit in u64. A clamp to u64::max would be a fake price.
        let spot = px(200_000_000, 1, 8);
        let huge = px(1_000_000_000_000_000_000, 1, 4);
        pyth_oracle::from_prices_for_testing(object::id_from_address(@0x1), &spot, &huge, c);
    });
}

#[test, expected_failure(abort_code = price::E_NON_POSITIVE, location = essey_v3_market::price)]
fun a_negative_forward_spot_is_refused() {
    at!(PUBLISH_S, |c| {
        let neg = pyth_price::new(i64::new(200_000_000, true), 1, i64::new(8, true), PUBLISH_S);
        let ema = px(200_000_000, 1, 8);
        pyth_oracle::from_prices_for_testing(object::id_from_address(@0x1), &neg, &ema, c);
    });
}

#[test, expected_failure(abort_code = price::E_NON_POSITIVE, location = essey_v3_market::price)]
fun a_zero_forward_spot_is_refused() {
    at!(PUBLISH_S, |c| {
        let zero = px(0, 0, 8);
        pyth_oracle::from_prices_for_testing(object::id_from_address(@0x1), &zero, &zero, c);
    });
}

#[test, expected_failure(abort_code = pyth_oracle::E_SCALE_OVERFLOW, location = essey_v3_oracle_pyth::pyth_oracle)]
fun a_positive_ema_exponent_is_not_rewritten_as_a_negative_one() {
    at!(PUBLISH_S, |c| {
        let spot = px(200_000_000, 1, 8);
        let up = pyth_price::new(i64::new(2, false), 1, i64::new(4, false), PUBLISH_S);
        pyth_oracle::from_prices_for_testing(object::id_from_address(@0x1), &spot, &up, c);
    });
}

/// Finer EMA exponent -10 onto spot -8 divides by 100. Confidence 10001 is not divisible by 100.
/// Truncating it would store 100, and 100 * 10000 == 10000 * 100, which price::new accepts.
/// Rounding up stores 101, which is over the 100 bps band, so the reading is refused.
#[test, expected_failure(abort_code = price::E_WIDE_CONFIDENCE, location = essey_v3_market::price)]
fun a_finer_ema_confidence_rounds_up_across_the_band() {
    at!(PUBLISH_S, |c| {
        let spot = px(10_000_000, 1, 8);
        let ema = px(1_000_000, 10_001, 10);
        pyth_oracle::from_prices_for_testing(object::id_from_address(@0x1), &spot, &ema, c);
    });
}

/// Same rescale, with confidence 9901. ceil(9901 / 100) = 100, which sits on the band and is kept.
/// The magnitude 1_000_050 truncates to 10_000.
#[test]
fun a_finer_ema_confidence_rounds_up_and_stays_inside_the_band() {
    at!(PUBLISH_S, |c| {
        let spot = px(10_000_000, 1, 8);
        let on_the_band = px(1_000_000, 9_901, 10);
        let kept = pyth_oracle::from_prices_for_testing(object::id_from_address(@0x1), &spot, &on_the_band, c);
        assert_eq!(kept.ema(), 10_000);
        assert_eq!(kept.expo(), 8);
        let truncated = px(1_000_050, 150, 10);
        let mag = pyth_oracle::from_prices_for_testing(object::id_from_address(@0x1), &spot, &truncated, c);
        assert_eq!(mag.ema(), 10_000);
    });
}

/// $2.00 at exponent -10 is magnitude 20_000_000_000. Stored at the spot's -8 it is 200_000_000.
#[test]
fun a_finer_ema_exponent_is_scaled_onto_the_spot_exponent() {
    at!(PUBLISH_S, |c| {
        let spot = px(200_000_000, 1, 8);
        let ema = px(20_000_000_000, 1, 10);
        let r = pyth_oracle::from_prices_for_testing(object::id_from_address(@0x1), &spot, &ema, c);
        assert_eq!(r.expo(), 8);
        assert_eq!(r.ema(), 200_000_000);
    });
}

#[test, expected_failure(abort_code = price::E_STALE, location = essey_v3_market::price)]
fun a_stale_inverse_is_refused() {
    at!(PUBLISH_S + 301, |c| {
        let two = px(200_000_000, 1, 8);
        pyth_oracle::from_prices_inverse_for_testing(object::id_from_address(@0x1), &two, &two, c);
    });
}

/// price::new checks only the spot exponent, so before 45_502 here this EMA came back uninverted.
#[test, expected_failure(abort_code = pyth_oracle::E_SCALE_OVERFLOW, location = essey_v3_oracle_pyth::pyth_oracle)]
fun a_positive_ema_exponent_is_not_returned_uninverted() {
    at!(PUBLISH_S, |c| {
        let up = pyth_price::new(i64::new(200_000_000, false), 1, i64::new(8, false), PUBLISH_S);
        pyth_oracle::from_prices_inverse_for_testing(object::id_from_address(@0x1), &px(200_000_000, 1, 8), &up, c);
    });
}

#[test, expected_failure(abort_code = pyth_oracle::E_SCALE_OVERFLOW, location = essey_v3_oracle_pyth::pyth_oracle)]
fun an_ema_exponent_past_18_is_not_returned_uninverted() {
    at!(PUBLISH_S, |c| {
        pyth_oracle::from_prices_inverse_for_testing(
            object::id_from_address(@0x1),
            &px(200_000_000, 1, 8),
            &px(200_000_000, 1, 19),
            c,
        );
    });
}

#[test, expected_failure(abort_code = price::E_NON_POSITIVE, location = essey_v3_market::price)]
fun a_negative_ema_beside_a_valid_spot_keeps_the_seam_code() {
    at!(PUBLISH_S, |c| {
        let neg = pyth_price::new(i64::new(5, true), 0, i64::new(8, true), PUBLISH_S);
        pyth_oracle::from_prices_inverse_for_testing(object::id_from_address(@0x1), &px(200_000_000, 1, 8), &neg, c);
    });
}

#[test]
fun the_abort_codes_are_45501_and_45502() {
    let (zero, scale) = pyth_oracle::codes_for_testing();
    assert_eq!(zero, 45_501);
    assert_eq!(scale, 45_502);
}
