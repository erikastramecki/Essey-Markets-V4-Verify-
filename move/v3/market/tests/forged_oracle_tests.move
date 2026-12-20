#[test_only]
module essey_v3_market::forged_oracle_tests;

use essey_v3_market::fixture as f;
use essey_v3_market::market::{Self, Market};
use essey_v3_market::price;
use essey_v3_market::tsui::TSUI;
use essey_v3_market::dusd::DUSD;
use sui::test_scenario as ts;

/// Named like the market's witness `fixture::TestOracle`; only the declaring module differs.
public struct TestOracle has drop {}

#[test, expected_failure(abort_code = market::E_WRONG_FEED)]
fun a_reading_from_a_same_named_witness_in_another_module_is_refused() {
    let (mut sc, clock) = f::begin(5_000, 7_500, 500);
    sc.next_tx(f::admin());
    let m = sc.take_shared<Market<TSUI, DUSD>>();
    let now_s = clock.timestamp_ms() / 1000;
    let p = f::price_one();
    let r = price::new(TestOracle {}, f::feed(), false, p, 1, now_s, false, p, 1, now_s, true, 8, &clock);
    m.assert_reading(&r);
    ts::return_shared(m);
    f::finish(sc, clock);
}
