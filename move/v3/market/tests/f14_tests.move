#[test_only]
module essey_v3_market::f14_tests;

use essey_v3_market::fixture as f;
use essey_v3_market::market::{Self, Market};
use essey_v3_market::price;
use essey_v3_market::tsui::TSUI;
use essey_v3_market::dusd::DUSD;
use std::unit_test::assert_eq;
use sui::test_scenario as ts;

const SPOT: u64 = 100_000_000;
const ONE_SUI: u64 = 1_000_000_000;

fun book(): (ts::Scenario, sui::clock::Clock, Market<TSUI, DUSD>) {
    let (mut sc, clock) = f::begin(5_000, 7_500, 500);
    sc.next_tx(f::admin());
    let m = sc.take_shared<Market<TSUI, DUSD>>();
    (sc, clock, m)
}

fun end(sc: ts::Scenario, clock: sui::clock::Clock, m: Market<TSUI, DUSD>) {
    ts::return_shared(m);
    f::finish(sc, clock);
}

#[test]
fun f14_an_underwater_position_is_liquidatable() {
    let (sc, clock, m) = book();
    let r = f::reading(&clock, SPOT, SPOT);
    assert!(m.is_underwater(&r, ONE_SUI, 800_000));
    assert!(market::liquidate_price_ok(&r, SPOT, SPOT));
    assert!(market::expo_matches(&r, 8));
    end(sc, clock, m);
}

#[test]
fun f14_a_healthy_position_is_refused() {
    let (sc, clock, m) = book();
    let r = f::reading(&clock, SPOT, SPOT);
    assert!(!m.is_underwater(&r, ONE_SUI, 500_000));
    assert!(market::liquidate_price_ok(&r, SPOT, SPOT));
    end(sc, clock, m);
}

#[test]
fun f14_underwater_at_spot_only_stays_healthy() {
    let (sc, clock, m) = book();
    let r = f::reading(&clock, SPOT, 120_000_000);
    assert!(!m.is_underwater(&r, ONE_SUI, 800_000));
    end(sc, clock, m);
}

#[test, expected_failure(abort_code = price::E_STALE)]
fun f14_a_stale_reading_is_refused() {
    let (sc, clock, m) = book();
    let now_s = clock.timestamp_ms() / 1000;
    f::reading_raw(&clock, f::feed(), false, SPOT, 1, now_s - 301, false, SPOT, 1, now_s, true, 8);
    end(sc, clock, m);
}

#[test, expected_failure(abort_code = price::E_WIDE_CONFIDENCE)]
fun f14_a_wide_band_is_refused() {
    let (sc, clock, m) = book();
    let now_s = clock.timestamp_ms() / 1000;
    f::reading_raw(&clock, f::feed(), false, SPOT, SPOT / 100 + 1, now_s, false, SPOT, 1, now_s, true, 8);
    end(sc, clock, m);
}

#[test]
fun f14_liquidate_claim_inside_the_slack_is_accepted() {
    let (sc, clock, m) = book();
    let r = f::reading(&clock, SPOT, SPOT);
    let hi = SPOT * 10_050 / 10_000;
    assert_eq!(hi, 100_500_000);
    assert!(market::liquidate_price_ok(&r, hi, hi));
    assert!(market::liquidate_price_ok(&r, SPOT, SPOT));
    end(sc, clock, m);
}

#[test]
fun f14_liquidate_claim_one_above_the_slack_is_refused() {
    let (sc, clock, m) = book();
    let r = f::reading(&clock, SPOT, SPOT);
    assert!(!market::liquidate_price_ok(&r, SPOT * 10_050 / 10_000 + 1, SPOT));
    end(sc, clock, m);
}

#[test]
fun f14_liquidate_claim_below_the_live_price_is_refused() {
    let (sc, clock, m) = book();
    let r = f::reading(&clock, SPOT, SPOT);
    assert!(!market::liquidate_price_ok(&r, SPOT - 1, SPOT));
    assert!(!market::liquidate_price_ok(&r, SPOT, SPOT - 1));
    end(sc, clock, m);
}

#[test]
fun f14_default_and_fault_use_the_liquidate_window() {
    let (sc, clock, m) = book();
    let r = f::reading(&clock, SPOT, 90_000_000);
    assert!(market::liquidate_price_ok(&r, SPOT, 90_000_000));
    assert!(!market::liquidate_price_ok(&r, SPOT, 90_000_000 - 1));
    end(sc, clock, m);
}

#[test]
fun f14_open_claim_at_the_lower_slack_is_accepted() {
    let (sc, clock, m) = book();
    let r = f::reading(&clock, SPOT, 110_000_000);
    let lo = SPOT * 9_950 / 10_000;
    assert_eq!(lo, 99_500_000);
    assert!(market::open_price_ok(&r, lo, lo));
    assert!(market::open_price_ok(&r, SPOT, SPOT));
    end(sc, clock, m);
}

#[test]
fun f14_open_claim_under_the_lower_slack_is_refused() {
    let (sc, clock, m) = book();
    let r = f::reading(&clock, SPOT, SPOT);
    let lo = SPOT * 9_950 / 10_000;
    assert!(!market::open_price_ok(&r, lo - 1, lo - 1));
    end(sc, clock, m);
}

#[test]
fun f14_open_claim_above_the_live_min_is_refused() {
    let (sc, clock, m) = book();
    let r = f::reading(&clock, SPOT, 110_000_000);
    assert!(!market::open_price_ok(&r, SPOT + 1, SPOT + 1));
    end(sc, clock, m);
}

#[test]
fun f14_open_claim_with_spot_and_ema_apart_is_refused() {
    let (sc, clock, m) = book();
    let r = f::reading(&clock, SPOT, SPOT);
    assert!(!market::open_price_ok(&r, SPOT, SPOT - 1));
    end(sc, clock, m);
}

#[test]
fun f14_topup_and_release_accept_only_a_zero_price() {
    assert!(market::flat_price_ok(0, 0, 0));
    assert!(!market::flat_price_ok(1, 0, 0));
    assert!(!market::flat_price_ok(0, 1, 0));
    assert!(!market::flat_price_ok(0, 0, 8));
}

#[test]
fun f14_an_exponent_mismatch_is_separate_from_the_window() {
    let (sc, clock, m) = book();
    let r = f::reading(&clock, SPOT, SPOT);
    assert!(market::liquidate_price_ok(&r, SPOT, SPOT));
    assert!(!market::expo_matches(&r, 7));
    assert!(market::expo_matches(&r, 8));
    end(sc, clock, m);
}
