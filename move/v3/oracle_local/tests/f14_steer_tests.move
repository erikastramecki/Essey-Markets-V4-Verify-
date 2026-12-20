#[test_only]
module essey_v3_oracle_local::f14_steer_tests;

use essey_v3_market::market::{Self, Market, MarketAdminCap, Registry};
use essey_v3_oracle_local::coll::COLL;
use essey_v3_oracle_local::loan::LOAN;
use essey_v3_oracle_local::standin::{Self, PriceInfoObject};
use essey_v3_oracle_local::standin_oracle::{Self, StandinOracle};
use std::unit_test::{assert_eq, destroy};
use sui::clock;
use sui::coin_registry;
use sui::test_scenario::{Self as ts, Scenario};
use sui::test_utils::create_one_time_witness;

const ADMIN: address = @0xad;
const NOW_S: u64 = 1_800_000_000;
const AMOUNT: u64 = 100_000_000;
const DEBT: u64 = 50_000_000;

fun currencies(sc: &mut Scenario): (coin_registry::Currency<COLL>, coin_registry::Currency<LOAN>) {
    let (i1, c1) = coin_registry::new_currency_with_otw(
        create_one_time_witness<COLL>(), 6, b"C".to_string(), b"c".to_string(), b"".to_string(), b"".to_string(), sc.ctx(),
    );
    let (coll, m1) = coin_registry::finalize_unwrap_for_testing(i1, sc.ctx());
    let (i2, c2) = coin_registry::new_currency_with_otw(
        create_one_time_witness<LOAN>(), 6, b"L".to_string(), b"l".to_string(), b"".to_string(), b"".to_string(), sc.ctx(),
    );
    let (loan, m2) = coin_registry::finalize_unwrap_for_testing(i2, sc.ctx());
    destroy(c1);
    destroy(m1);
    destroy(c2);
    destroy(m2);
    (coll, loan)
}

#[test]
fun f14_steering_the_stand_in_flips_a_healthy_position_underwater() {
    let mut sc = ts::begin(ADMIN);
    let mut clock = clock::create_for_testing(sc.ctx());
    clock.set_for_testing(NOW_S * 1000);
    let cap = standin::create(b"test", 100_000_000, 1, 8, NOW_S, sc.ctx());
    let (coll, loan) = currencies(&mut sc);
    sc.next_tx(ADMIN);
    market::init_for_testing(sc.ctx());
    sc.next_tx(ADMIN);
    let obj = sc.take_shared<PriceInfoObject>();
    let feed = object::id(&obj);
    ts::return_shared(obj);
    let admin = sc.take_from_sender<MarketAdminCap>();
    let mut reg = sc.take_shared<Registry>();
    market::create<COLL, LOAN, StandinOracle>(
        &admin, &mut reg, &coll, &loan, feed, object::id_from_address(@0xC001), object::id_from_address(@0x1001),
        5_000, 7_500, 500, 100, 50, sc.ctx(),
    );
    sc.return_to_sender(admin);
    ts::return_shared(reg);
    destroy(coll);
    destroy(loan);

    sc.next_tx(ADMIN);
    let m = sc.take_shared<Market<COLL, LOAN>>();
    let obj = sc.take_shared<PriceInfoObject>();
    let r = standin_oracle::read(&obj, &clock);
    assert_eq!(r.oracle(), std::type_name::with_original_ids<StandinOracle>());
    assert!(!m.is_underwater(&r, AMOUNT, DEBT));
    ts::return_shared(obj);
    ts::return_shared(m);

    sc.next_tx(ADMIN);
    let mut obj = sc.take_shared<PriceInfoObject>();
    standin::set(&cap, &mut obj, 50_000_000, 1, 50_000_000, 1, NOW_S);
    let r = standin_oracle::read(&obj, &clock);
    let m = sc.take_shared<Market<COLL, LOAN>>();
    assert_eq!(r.spot(), 50_000_000);
    assert!(m.is_underwater(&r, AMOUNT, DEBT));
    assert!(market::liquidate_price_ok(&r, 50_000_000, 50_000_000));
    ts::return_shared(obj);
    ts::return_shared(m);
    destroy(cap);
    clock.destroy_for_testing();
    sc.end();
}
