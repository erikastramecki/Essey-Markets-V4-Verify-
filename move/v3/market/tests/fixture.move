#[test_only]
module essey_v3_market::fixture;

use essey_v3_market::dusd::DUSD;
use essey_v3_market::market::{Self, MarketAdminCap, Registry};
use essey_v3_market::price::{Self, Reading};
use essey_v3_market::tsui::TSUI;
use std::unit_test::destroy;
use sui::clock::{Self, Clock};
use sui::coin_registry;
use sui::test_scenario::{Self as ts, Scenario};
use sui::test_utils::create_one_time_witness;

public struct TestOracle has drop {}

public struct OtherOracle has drop {}

const ADMIN: address = @0xad;
const T0_MS: u64 = 1_800_000_000_000;
const PRICE_ONE: u64 = 100_000_000;
const CONF: u64 = 50_000;
const KEEPER_LIQ: u64 = 100;
const KEEPER_DEFAULT: u64 = 50;

public fun admin(): address { ADMIN }

public fun price_one(): u64 { PRICE_ONE }

public fun t0_ms(): u64 { T0_MS }

public fun keeper_liq(): u64 { KEEPER_LIQ }

public fun keeper_default(): u64 { KEEPER_DEFAULT }

public fun feed(): ID { object::id_from_address(@0xfeed) }

public fun pool_c(): ID { object::id_from_address(@0xc001) }

public fun pool_l(): ID { object::id_from_address(@0x1001) }

/// Market<TSUI, DUSD>: collateral 9 decimals, loan coin 6. Keeper rates are the old fee-config defaults.
public fun begin(ltv: u64, liq: u64, bonus: u64): (Scenario, Clock) {
    let mut sc = ts::begin(@0x0);
    let mut clock = clock::create_for_testing(sc.ctx());
    clock.set_for_testing(T0_MS);
    let (tsui, dusd) = currencies(&mut sc);
    sc.next_tx(ADMIN);
    market::init_for_testing(sc.ctx());
    sc.next_tx(ADMIN);
    let admin = sc.take_from_sender<MarketAdminCap>();
    let mut reg = sc.take_shared<Registry>();
    market::create<TSUI, DUSD, TestOracle>(
        &admin, &mut reg, &tsui, &dusd, feed(), pool_c(), pool_l(), ltv, liq, bonus, KEEPER_LIQ, KEEPER_DEFAULT, sc.ctx(),
    );
    sc.return_to_sender(admin);
    ts::return_shared(reg);
    destroy(tsui);
    destroy(dusd);
    (sc, clock)
}

public fun currencies(sc: &mut Scenario): (coin_registry::Currency<TSUI>, coin_registry::Currency<DUSD>) {
    let (i1, c1) = coin_registry::new_currency_with_otw(
        create_one_time_witness<TSUI>(), 9, b"TSUI".to_string(), b"t".to_string(), b"".to_string(), b"".to_string(), sc.ctx(),
    );
    let (tsui, m1) = coin_registry::finalize_unwrap_for_testing(i1, sc.ctx());
    let (i2, c2) = coin_registry::new_currency_with_otw(
        create_one_time_witness<DUSD>(), 6, b"DUSD".to_string(), b"d".to_string(), b"".to_string(), b"".to_string(), sc.ctx(),
    );
    let (dusd, m2) = coin_registry::finalize_unwrap_for_testing(i2, sc.ctx());
    destroy(c1);
    destroy(m1);
    destroy(c2);
    destroy(m2);
    (tsui, dusd)
}

public fun reading(clock: &Clock, spot: u64, ema: u64): Reading {
    let now_s = clock.timestamp_ms() / 1000;
    price::new(TestOracle {}, feed(), false, spot, CONF, now_s, false, ema, CONF, now_s, true, 8, clock)
}

public fun reading_raw(
    clock: &Clock,
    feed_id: ID,
    spot_neg: bool,
    spot: u64,
    spot_conf: u64,
    spot_s: u64,
    ema_neg: bool,
    ema: u64,
    ema_conf: u64,
    ema_s: u64,
    expo_neg: bool,
    expo: u64,
): Reading {
    price::new(
        TestOracle {}, feed_id, spot_neg, spot, spot_conf, spot_s, ema_neg, ema, ema_conf, ema_s, expo_neg, expo, clock,
    )
}

public fun other_oracle_reading(clock: &Clock, spot: u64): Reading {
    let now_s = clock.timestamp_ms() / 1000;
    price::new(OtherOracle {}, feed(), false, spot, 1, now_s, false, spot, 1, now_s, true, 8, clock)
}

public fun finish(sc: Scenario, clock: Clock) {
    clock.destroy_for_testing();
    sc.end();
}
