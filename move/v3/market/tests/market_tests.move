#[test_only]
module essey_v3_market::market_tests;

use essey_v3_market::dusd::DUSD;
use essey_v3_market::fixture::{Self as f, TestOracle};
use essey_v3_market::market::{Self, Market, MarketAdminCap, Registry};
use essey_v3_market::tbig::TBIG;
use essey_v3_market::tsui::TSUI;
use std::unit_test::{assert_eq, destroy};
use sui::test_scenario::{Self as ts, Scenario};

fun try_create(ltv: u64, liq: u64, bonus: u64) {
    let (sc, clock) = f::begin(ltv, liq, bonus);
    f::finish(sc, clock);
}

fun propose(
    sc: &mut Scenario,
    clock: &sui::clock::Clock,
    ltv: u64,
    liq: u64,
    bonus: u64,
    k_liq: u64,
    k_def: u64,
) {
    sc.next_tx(f::admin());
    let admin = sc.take_from_sender<MarketAdminCap>();
    let mut m = sc.take_shared<Market<TSUI, DUSD>>();
    market::propose(&admin, &mut m, ltv, liq, bonus, k_liq, k_def, clock);
    sc.return_to_sender(admin);
    ts::return_shared(m);
}

fun commit(sc: &mut Scenario, clock: &sui::clock::Clock) {
    sc.next_tx(f::admin());
    let admin = sc.take_from_sender<MarketAdminCap>();
    let mut m = sc.take_shared<Market<TSUI, DUSD>>();
    market::commit(&admin, &mut m, clock);
    sc.return_to_sender(admin);
    ts::return_shared(m);
}

fun params(sc: &mut Scenario): (u64, u64, u64, u64, u64) {
    sc.next_tx(f::admin());
    let m = sc.take_shared<Market<TSUI, DUSD>>();
    let (a, b, c, d, e) = m.params();
    ts::return_shared(m);
    (a, b, c, d, e)
}

#[test]
fun the_abort_codes_are_the_market_register() {
    let (exists, bad, none, lock, feed, order, same) = market::codes_for_testing();
    assert_eq!(exists, 45_005);
    assert_eq!(bad, 45_006);
    assert_eq!(none, 45_007);
    assert_eq!(lock, 45_008);
    assert_eq!(feed, 45_009);
    assert_eq!(order, 45_010);
    assert_eq!(same, 45_011);
    assert_eq!(market::max_decimals(), 18);
    assert_eq!(market::price_slack_bps(), 50);
}

#[test]
fun a_market_reads_back_its_terms_decimals_and_oracle() {
    let (mut sc, clock) = f::begin(5_000, 7_500, 500);
    sc.next_tx(f::admin());
    let m = sc.take_shared<Market<TSUI, DUSD>>();
    let (ltv, liq, bonus, k_liq, k_def) = m.params();
    assert_eq!(ltv, 5_000);
    assert_eq!(liq, 7_500);
    assert_eq!(bonus, 500);
    assert_eq!(k_liq, f::keeper_liq());
    assert_eq!(k_def, f::keeper_default());
    let (c_dec, l_dec) = m.decimals();
    assert_eq!(c_dec, 9);
    assert_eq!(l_dec, 6);
    let (oracle, feed) = m.oracle_of();
    assert_eq!(oracle, std::type_name::with_original_ids<TestOracle>());
    assert_eq!(feed, f::feed());
    assert_eq!(m.ltv_limit(), 5_000);
    assert_eq!(m.bonus_bps(), 500);
    assert_eq!(m.keeper_liq_bps(), f::keeper_liq());
    assert_eq!(m.keeper_default_bps(), f::keeper_default());
    let (has, _, _, _, _, _, _) = m.pending();
    assert!(!has);
    ts::return_shared(m);
    f::finish(sc, clock);
}

#[test]
fun the_widest_market_the_rules_allow_is_accepted() {
    try_create(7_000, 9_000, 1_500);
}

#[test, expected_failure(abort_code = market::E_BAD_PARAMS)]
fun a_risk_gap_one_bp_under_twenty_points_is_refused() {
    try_create(5_001, 7_000, 500);
}

#[test, expected_failure(abort_code = market::E_BAD_PARAMS)]
fun a_line_over_ninety_percent_is_refused() {
    try_create(7_000, 9_001, 500);
}

#[test, expected_failure(abort_code = market::E_BAD_PARAMS)]
fun a_bonus_over_fifteen_percent_is_refused() {
    try_create(5_000, 7_500, 1_501);
}

#[test, expected_failure(abort_code = market::E_BAD_PARAMS)]
fun an_ltv_at_the_line_is_refused() {
    try_create(7_500, 7_500, 500);
}

#[test, expected_failure(abort_code = market::E_BAD_PARAMS)]
fun an_ltv_above_the_line_is_refused() {
    try_create(8_000, 7_500, 500);
}

#[test, expected_failure(abort_code = market::E_BAD_PARAMS)]
fun a_new_market_cannot_open_retired() {
    try_create(0, 7_500, 500);
}

#[test, expected_failure(abort_code = market::E_BAD_PARAMS)]
fun keeper_liq_above_bonus_is_refused() {
    let (mut sc, clock) = f::begin(5_000, 7_500, 500);
    let (tsui, dusd) = f::currencies(&mut sc);
    sc.next_tx(f::admin());
    let admin = sc.take_from_sender<MarketAdminCap>();
    let mut reg = sc.take_shared<Registry>();
    market::create<DUSD, TSUI, TestOracle>(
        &admin, &mut reg, &dusd, &tsui, f::feed(), f::pool_c(), f::pool_l(), 5_000, 7_500, 500, 501, 50, sc.ctx(),
    );
    sc.return_to_sender(admin);
    ts::return_shared(reg);
    destroy(tsui);
    destroy(dusd);
    f::finish(sc, clock);
}

#[test, expected_failure(abort_code = market::E_BAD_PARAMS)]
fun keeper_default_above_bonus_is_refused() {
    let (mut sc, clock) = f::begin(5_000, 7_500, 500);
    let (tsui, dusd) = f::currencies(&mut sc);
    sc.next_tx(f::admin());
    let admin = sc.take_from_sender<MarketAdminCap>();
    let mut reg = sc.take_shared<Registry>();
    market::create<DUSD, TSUI, TestOracle>(
        &admin, &mut reg, &dusd, &tsui, f::feed(), f::pool_c(), f::pool_l(), 5_000, 7_500, 500, 100, 501, sc.ctx(),
    );
    sc.return_to_sender(admin);
    ts::return_shared(reg);
    destroy(tsui);
    destroy(dusd);
    f::finish(sc, clock);
}

#[test]
fun keeper_bps_follow_liquidate_default_and_fault() {
    let (mut sc, clock) = f::begin(5_000, 7_500, 500);
    sc.next_tx(f::admin());
    let m = sc.take_shared<Market<TSUI, DUSD>>();
    assert_eq!(m.keeper_bps(market::mode_liquidate()), f::keeper_liq());
    assert_eq!(m.keeper_bps(market::mode_fault()), f::keeper_liq());
    assert_eq!(m.keeper_bps(market::mode_default()), f::keeper_default());
    assert_eq!(m.keeper_bps(1), 0);
    assert_eq!(m.keeper_bps(2), 0);
    assert_eq!(m.keeper_bps(3), 0);
    assert_eq!(m.keeper_bps(6), 0);
    assert_eq!(market::mode_liquidate(), 4);
    assert_eq!(market::mode_default(), 5);
    assert_eq!(market::mode_fault(), 7);
    ts::return_shared(m);
    f::finish(sc, clock);
}

#[test, expected_failure(abort_code = market::E_MARKET_EXISTS)]
fun a_second_market_for_the_same_pair_is_refused() {
    let (mut sc, clock) = f::begin(5_000, 7_500, 500);
    let (tsui, dusd) = f::currencies(&mut sc);
    sc.next_tx(f::admin());
    let admin = sc.take_from_sender<MarketAdminCap>();
    let mut reg = sc.take_shared<Registry>();
    market::create<TSUI, DUSD, TestOracle>(
        &admin, &mut reg, &tsui, &dusd, f::feed(), f::pool_c(), f::pool_l(), 5_000, 7_500, 500, f::keeper_liq(), f::keeper_default(), sc.ctx(),
    );
    sc.return_to_sender(admin);
    ts::return_shared(reg);
    destroy(tsui);
    destroy(dusd);
    f::finish(sc, clock);
}

#[test, expected_failure(abort_code = market::E_SAME_COIN)]
fun a_market_with_one_coin_on_both_sides_is_refused() {
    let (mut sc, clock) = f::begin(5_000, 7_500, 500);
    let (tsui, dusd) = f::currencies(&mut sc);
    sc.next_tx(f::admin());
    let admin = sc.take_from_sender<MarketAdminCap>();
    let mut reg = sc.take_shared<Registry>();
    market::create<TSUI, TSUI, TestOracle>(
        &admin, &mut reg, &tsui, &tsui, f::feed(), f::pool_c(), f::pool_l(), 5_000, 7_500, 500, f::keeper_liq(), f::keeper_default(), sc.ctx(),
    );
    sc.return_to_sender(admin);
    ts::return_shared(reg);
    destroy(tsui);
    destroy(dusd);
    f::finish(sc, clock);
}

#[test, expected_failure(abort_code = market::E_SAME_COIN)]
fun a_market_with_one_pool_on_both_sides_is_refused() {
    let (mut sc, clock) = f::begin(5_000, 7_500, 500);
    let (tsui, dusd) = f::currencies(&mut sc);
    sc.next_tx(f::admin());
    let admin = sc.take_from_sender<MarketAdminCap>();
    let mut reg = sc.take_shared<Registry>();
    market::create<DUSD, TSUI, TestOracle>(
        &admin, &mut reg, &dusd, &tsui, f::feed(), f::pool_c(), f::pool_c(), 5_000, 7_500, 500, f::keeper_liq(), f::keeper_default(), sc.ctx(),
    );
    sc.return_to_sender(admin);
    ts::return_shared(reg);
    destroy(tsui);
    destroy(dusd);
    f::finish(sc, clock);
}

#[test]
fun the_reverse_pair_is_a_different_market() {
    let (mut sc, clock) = f::begin(5_000, 7_500, 500);
    let (tsui, dusd) = f::currencies(&mut sc);
    sc.next_tx(f::admin());
    let admin = sc.take_from_sender<MarketAdminCap>();
    let mut reg = sc.take_shared<Registry>();
    market::create<DUSD, TSUI, TestOracle>(
        &admin, &mut reg, &dusd, &tsui, f::feed(), f::pool_c(), f::pool_l(), 5_000, 7_500, 500, f::keeper_liq(), f::keeper_default(), sc.ctx(),
    );
    sc.return_to_sender(admin);
    ts::return_shared(reg);
    destroy(tsui);
    destroy(dusd);
    sc.next_tx(f::admin());
    let m = sc.take_shared<Market<DUSD, TSUI>>();
    let (c_dec, l_dec) = m.decimals();
    assert_eq!(c_dec, 6);
    assert_eq!(l_dec, 9);
    ts::return_shared(m);
    f::finish(sc, clock);
}

fun new_registry(sc: &mut Scenario): ID {
    sc.next_tx(f::admin());
    let admin = sc.take_from_sender<MarketAdminCap>();
    market::new_registry(&admin, sc.ctx());
    sc.return_to_sender(admin);
    let fx = sc.next_tx(f::admin());
    assert_eq!(fx.shared().length(), 1);
    fx.shared()[0]
}

fun create_in(sc: &mut Scenario, registry: ID, pool_c: ID, pool_l: ID): ID {
    let (tsui, dusd) = f::currencies(sc);
    sc.next_tx(f::admin());
    let admin = sc.take_from_sender<MarketAdminCap>();
    let mut reg = sc.take_shared_by_id<Registry>(registry);
    market::create<TSUI, DUSD, TestOracle>(
        &admin, &mut reg, &tsui, &dusd, f::feed(), pool_c, pool_l, 5_000, 7_500, 500, f::keeper_liq(), f::keeper_default(), sc.ctx(),
    );
    sc.return_to_sender(admin);
    ts::return_shared(reg);
    destroy(tsui);
    destroy(dusd);
    let fx = sc.next_tx(f::admin());
    fx.shared()[0]
}

#[test]
fun the_admin_shares_a_second_registry_beside_the_first() {
    let (mut sc, clock) = f::begin(5_000, 7_500, 500);
    sc.next_tx(f::admin());
    let first = ts::most_recent_id_shared<Registry>().destroy_some();
    let second = new_registry(&mut sc);
    assert!(first != second);
    let reg = sc.take_shared_by_id<Registry>(second);
    ts::return_shared(reg);
    f::finish(sc, clock);
}

#[test]
fun a_pair_the_first_registry_holds_opens_again_in_a_second_registry() {
    let (mut sc, clock) = f::begin(5_000, 7_500, 500);
    let second = new_registry(&mut sc);
    let (pool_c, pool_l) = (object::id_from_address(@0xc004), object::id_from_address(@0x1004));
    let id = create_in(&mut sc, second, pool_c, pool_l);
    let m = sc.take_shared_by_id<Market<TSUI, DUSD>>(id);
    assert_eq!(m.pool_c(), pool_c);
    assert_eq!(m.pool_l(), pool_l);
    ts::return_shared(m);
    f::finish(sc, clock);
}

#[test, expected_failure(abort_code = market::E_MARKET_EXISTS)]
fun the_same_pair_twice_in_a_second_registry_is_refused() {
    let (mut sc, clock) = f::begin(5_000, 7_500, 500);
    let second = new_registry(&mut sc);
    create_in(&mut sc, second, f::pool_c(), f::pool_l());
    create_in(&mut sc, second, f::pool_c(), f::pool_l());
    f::finish(sc, clock);
}

#[test, expected_failure(abort_code = market::E_TIMELOCK)]
fun the_admin_cannot_commit_a_proposal_one_ms_early() {
    let (mut sc, mut clock) = f::begin(5_000, 7_500, 500);
    propose(&mut sc, &clock, 4_000, 7_000, 800, 200, 80);
    let one_ms_early = clock.timestamp_ms() + market::timelock_ms() - 1;
    clock.set_for_testing(one_ms_early);
    commit(&mut sc, &clock);
    f::finish(sc, clock);
}

#[test]
fun the_admin_commits_a_ripe_proposal_exactly_as_proposed() {
    let (mut sc, mut clock) = f::begin(5_000, 7_500, 500);
    propose(&mut sc, &clock, 4_000, 7_000, 800, 200, 80);
    sc.next_tx(f::admin());
    let m = sc.take_shared<Market<TSUI, DUSD>>();
    let (has, ltv, liq, bonus, k_liq, k_def, at) = m.pending();
    assert!(has);
    assert_eq!(ltv, 4_000);
    assert_eq!(liq, 7_000);
    assert_eq!(bonus, 800);
    assert_eq!(k_liq, 200);
    assert_eq!(k_def, 80);
    assert_eq!(at, f::t0_ms() + 2 * 86_400_000);
    ts::return_shared(m);
    let (ltv, liq, bonus, k_liq, k_def) = params(&mut sc);
    assert_eq!(ltv, 5_000);
    assert_eq!(liq, 7_500);
    assert_eq!(bonus, 500);
    assert_eq!(k_liq, f::keeper_liq());
    assert_eq!(k_def, f::keeper_default());
    let ripe_instant = clock.timestamp_ms() + market::timelock_ms();
    clock.set_for_testing(ripe_instant);
    commit(&mut sc, &clock);
    let (ltv, liq, bonus, k_liq, k_def) = params(&mut sc);
    assert_eq!(ltv, 4_000);
    assert_eq!(liq, 7_000);
    assert_eq!(bonus, 800);
    assert_eq!(k_liq, 200);
    assert_eq!(k_def, 80);
    sc.next_tx(f::admin());
    let m = sc.take_shared<Market<TSUI, DUSD>>();
    let (has, _, _, _, _, _, _) = m.pending();
    assert!(!has);
    assert_eq!(m.keeper_bps(market::mode_liquidate()), 200);
    assert_eq!(m.keeper_bps(market::mode_default()), 80);
    ts::return_shared(m);
    f::finish(sc, clock);
}

#[test]
fun the_timelock_is_two_days() {
    assert_eq!(market::timelock_ms(), 172_800_000);
}

#[test, expected_failure(abort_code = market::E_NO_PENDING)]
fun a_commit_cannot_run_twice() {
    let (mut sc, mut clock) = f::begin(5_000, 7_500, 500);
    propose(&mut sc, &clock, 4_000, 7_000, 800, 100, 50);
    clock.increment_for_testing(market::timelock_ms());
    commit(&mut sc, &clock);
    commit(&mut sc, &clock);
    f::finish(sc, clock);
}

#[test, expected_failure(abort_code = market::E_BAD_PARAMS)]
fun a_proposal_is_validated_like_a_market() {
    let (mut sc, clock) = f::begin(5_000, 7_500, 500);
    propose(&mut sc, &clock, 6_000, 7_500, 500, 100, 50);
    f::finish(sc, clock);
}

#[test, expected_failure(abort_code = market::E_NO_PENDING)]
fun a_cancelled_proposal_cannot_commit() {
    let (mut sc, mut clock) = f::begin(5_000, 7_500, 500);
    propose(&mut sc, &clock, 4_000, 7_000, 800, 100, 50);
    sc.next_tx(f::admin());
    let admin = sc.take_from_sender<MarketAdminCap>();
    let mut m = sc.take_shared<Market<TSUI, DUSD>>();
    market::cancel(&admin, &mut m);
    sc.return_to_sender(admin);
    ts::return_shared(m);
    clock.increment_for_testing(market::timelock_ms());
    commit(&mut sc, &clock);
    f::finish(sc, clock);
}

#[test, expected_failure(abort_code = market::E_NO_PENDING)]
fun cancel_without_a_proposal_aborts() {
    let (mut sc, clock) = f::begin(5_000, 7_500, 500);
    sc.next_tx(f::admin());
    let admin = sc.take_from_sender<MarketAdminCap>();
    let mut m = sc.take_shared<Market<TSUI, DUSD>>();
    market::cancel(&admin, &mut m);
    sc.return_to_sender(admin);
    ts::return_shared(m);
    f::finish(sc, clock);
}

#[test]
fun a_re_proposal_restarts_the_clock() {
    let (mut sc, mut clock) = f::begin(5_000, 7_500, 500);
    propose(&mut sc, &clock, 4_000, 7_000, 800, 100, 50);
    let one_ms_before_ripe = clock.timestamp_ms() + market::timelock_ms() - 1;
    clock.set_for_testing(one_ms_before_ripe);
    propose(&mut sc, &clock, 3_000, 7_000, 800, 100, 50);
    sc.next_tx(f::admin());
    let m = sc.take_shared<Market<TSUI, DUSD>>();
    let (_, _, _, _, _, _, at) = m.pending();
    assert_eq!(at, clock.timestamp_ms() + market::timelock_ms());
    ts::return_shared(m);
    f::finish(sc, clock);
}

#[test, expected_failure(abort_code = market::E_DEPRECATION_ORDER)]
fun a_dust_line_cannot_skip_the_retirement_stage() {
    let (mut sc, mut clock) = f::begin(5_000, 7_500, 500);
    propose(&mut sc, &clock, 0, 1_000, 0, 0, 0);
    clock.increment_for_testing(market::timelock_ms());
    commit(&mut sc, &clock);
    f::finish(sc, clock);
}

#[test]
fun a_dust_line_follows_a_committed_retirement() {
    let (mut sc, mut clock) = f::begin(5_000, 7_500, 500);
    propose(&mut sc, &clock, 0, 7_500, 500, 100, 50);
    clock.increment_for_testing(market::timelock_ms());
    commit(&mut sc, &clock);
    propose(&mut sc, &clock, 0, 1_000, 0, 0, 0);
    clock.increment_for_testing(market::timelock_ms());
    commit(&mut sc, &clock);
    let (ltv, liq, bonus, k_liq, k_def) = params(&mut sc);
    assert_eq!(ltv, 0);
    assert_eq!(liq, 1_000);
    assert_eq!(bonus, 0);
    assert_eq!(k_liq, 0);
    assert_eq!(k_def, 0);
    f::finish(sc, clock);
}

#[test]
fun a_line_exactly_at_twenty_points_needs_no_retirement() {
    let (mut sc, mut clock) = f::begin(5_000, 7_500, 500);
    propose(&mut sc, &clock, 0, 2_000, 0, 0, 0);
    clock.increment_for_testing(market::timelock_ms());
    commit(&mut sc, &clock);
    let (ltv, liq, bonus, _, _) = params(&mut sc);
    assert_eq!(ltv, 0);
    assert_eq!(liq, 2_000);
    assert_eq!(bonus, 0);
    f::finish(sc, clock);
}

#[test, expected_failure(abort_code = market::E_WRONG_FEED)]
fun a_reading_from_another_oracle_is_refused() {
    let (mut sc, clock) = f::begin(5_000, 7_500, 500);
    sc.next_tx(f::admin());
    let m = sc.take_shared<Market<TSUI, DUSD>>();
    let r = f::other_oracle_reading(&clock, f::price_one());
    m.borrow_value(&r, 1);
    ts::return_shared(m);
    f::finish(sc, clock);
}

#[test, expected_failure(abort_code = market::E_WRONG_FEED)]
fun a_reading_of_another_feed_is_refused() {
    let (mut sc, clock) = f::begin(5_000, 7_500, 500);
    sc.next_tx(f::admin());
    let m = sc.take_shared<Market<TSUI, DUSD>>();
    let now_s = clock.timestamp_ms() / 1000;
    let other = object::id_from_address(@0xbad);
    let r = f::reading_raw(&clock, other, false, 1, 0, now_s, false, 1, 0, now_s, true, 8);
    m.is_underwater(&r, 1, 1);
    ts::return_shared(m);
    f::finish(sc, clock);
}

#[test]
fun values_normalise_nine_decimals_of_collateral_into_six_of_loan_coin() {
    let (mut sc, clock) = f::begin(5_000, 7_500, 500);
    sc.next_tx(f::admin());
    let m = sc.take_shared<Market<TSUI, DUSD>>();
    let r = f::reading(&clock, 98_940_807, 98_940_807);
    assert_eq!(m.borrow_value(&r, 25_000_000_000), 24_735_201u256);
    assert_eq!(m.value_at(25_000_000_000, 98_940_807, 8), 24_735_201u256);
    assert_eq!(m.borrow_value(&r, 1), 0u256);
    assert_eq!(m.collateral_for(&r, 24_735_201u256), 24_999_999_241u256);
    assert_eq!(m.ltv_bps(&r, 25_000_000_000, 10_000_000), 4_043);
    assert_eq!(m.ltv_bps(&r, 1, 1), 100_000_000);
    assert_eq!(m.ltv_bps(&r, 1_000_000, 10_000_000_000_000), 100_000_000);
    ts::return_shared(m);
    f::finish(sc, clock);
}

#[test]
fun the_insolvency_floor_is_the_higher_value() {
    let (mut sc, clock) = f::begin(5_000, 7_500, 500);
    sc.next_tx(f::admin());
    let m = sc.take_shared<Market<TSUI, DUSD>>();
    let r = f::reading(&clock, 28_000_000, 29_000_000);
    let (broke, floor) = m.insolvency_floor(&r, 25_000_000_000, 7_500_000);
    assert!(broke);
    assert_eq!(floor, 7_250_000u256);
    let (broke, floor) = m.insolvency_floor(&r, 25_000_000_000, 7_250_000);
    assert!(!broke);
    assert_eq!(floor, 7_250_000u256);
    let (broke, floor) = m.insolvency_floor(&r, 25_000_000_000, 7_250_001);
    assert!(broke);
    assert_eq!(floor, 7_250_000u256);
    let r2 = f::reading(&clock, 29_000_000, 28_000_000);
    let (broke, floor) = m.insolvency_floor(&r2, 25_000_000_000, 7_250_000);
    assert!(!broke);
    assert_eq!(floor, 7_250_000u256);
    ts::return_shared(m);
    f::finish(sc, clock);
}

fun create_with_decimals(c_dec: u8, l_dec: u8) {
    let (mut sc, clock) = f::begin(5_000, 7_500, 500);
    let (i1, c1) = sui::coin_registry::new_currency_with_otw(
        sui::test_utils::create_one_time_witness<TBIG>(),
        c_dec,
        b"TB".to_string(),
        b"".to_string(),
        b"".to_string(),
        b"".to_string(),
        sc.ctx(),
    );
    let (big, m1) = sui::coin_registry::finalize_unwrap_for_testing(i1, sc.ctx());
    let (i2, c2) = sui::coin_registry::new_currency_with_otw(
        sui::test_utils::create_one_time_witness<DUSD>(),
        l_dec,
        b"D".to_string(),
        b"".to_string(),
        b"".to_string(),
        b"".to_string(),
        sc.ctx(),
    );
    let (dusd, m2) = sui::coin_registry::finalize_unwrap_for_testing(i2, sc.ctx());
    sc.next_tx(f::admin());
    let admin = sc.take_from_sender<MarketAdminCap>();
    let mut reg = sc.take_shared<Registry>();
    market::create<TBIG, DUSD, TestOracle>(
        &admin, &mut reg, &big, &dusd, f::feed(), f::pool_c(), f::pool_l(), 5_000, 7_500, 500, f::keeper_liq(), f::keeper_default(), sc.ctx(),
    );
    sc.return_to_sender(admin);
    ts::return_shared(reg);
    destroy(big);
    destroy(dusd);
    destroy(c1);
    destroy(c2);
    destroy(m1);
    destroy(m2);
    f::finish(sc, clock);
}

#[test]
fun eighteen_decimals_on_both_sides_is_the_most_accepted() {
    create_with_decimals(18, 18);
}

#[test, expected_failure(abort_code = market::E_BAD_PARAMS)]
fun collateral_with_nineteen_decimals_is_refused() {
    create_with_decimals(19, 6);
}

#[test, expected_failure(abort_code = market::E_BAD_PARAMS)]
fun a_loan_coin_with_nineteen_decimals_is_refused() {
    create_with_decimals(9, 19);
}

#[test, expected_failure(abort_code = market::E_BAD_PARAMS)]
fun thirty_six_decimals_is_over_the_v3_cap() {
    create_with_decimals(36, 6);
}

#[test]
fun a_value_above_u64_max_stays_exact_and_the_line_uses_it() {
    let (mut sc, clock) = f::begin(5_000, 7_500, 500);
    let (i1, c1) = sui::coin_registry::new_currency_with_otw(
        sui::test_utils::create_one_time_witness<TBIG>(), 0, b"Z".to_string(), b"".to_string(), b"".to_string(), b"".to_string(), sc.ctx(),
    );
    let (big, m1) = sui::coin_registry::finalize_unwrap_for_testing(i1, sc.ctx());
    let (i2, c2) = sui::coin_registry::new_currency_with_otw(
        sui::test_utils::create_one_time_witness<DUSD>(), 0, b"Y".to_string(), b"".to_string(), b"".to_string(), b"".to_string(), sc.ctx(),
    );
    let (dusd, m2) = sui::coin_registry::finalize_unwrap_for_testing(i2, sc.ctx());
    sc.next_tx(f::admin());
    let admin = sc.take_from_sender<MarketAdminCap>();
    let mut reg = sc.take_shared<Registry>();
    let feed = object::id_from_address(@0xfee0);
    market::create<TBIG, DUSD, TestOracle>(
        &admin, &mut reg, &big, &dusd, feed, f::pool_c(), f::pool_l(), 5_000, 7_500, 500, 100, 50, sc.ctx(),
    );
    sc.return_to_sender(admin);
    ts::return_shared(reg);
    destroy(big);
    destroy(dusd);
    destroy(c1);
    destroy(c2);
    destroy(m1);
    destroy(m2);
    sc.next_tx(f::admin());
    let m = sc.take_shared<Market<TBIG, DUSD>>();
    let amount: u64 = 1 << 32;
    let price: u64 = 1 << 33;
    let now_s = clock.timestamp_ms() / 1000;
    let r = f::reading_raw(&clock, feed, false, price, 1, now_s, false, price, 1, now_s, true, 0);
    let exact = (amount as u256) * (price as u256);
    assert_eq!(m.value_at(amount, price, 0), exact);
    assert!(exact > (std::u64::max_value!() as u256));
    let debt = std::u64::max_value!();
    let saturated = (debt as u256);
    assert!((debt as u256) * 10_000 > saturated * 7_500);
    assert!(!m.is_underwater(&r, amount, debt));
    ts::return_shared(m);
    f::finish(sc, clock);
}

fun pools(sc: &mut Scenario): (ID, ID) {
    sc.next_tx(f::admin());
    let m = sc.take_shared<Market<TSUI, DUSD>>();
    let (pool_c, pool_l) = (m.pool_c(), m.pool_l());
    ts::return_shared(m);
    (pool_c, pool_l)
}

#[test]
fun the_pool_ids_are_the_ones_given_at_creation_and_no_param_change_moves_them() {
    let (mut sc, mut clock) = f::begin(5_000, 7_500, 500);
    let (pool_c, pool_l) = pools(&mut sc);
    assert_eq!(pool_c, f::pool_c());
    assert_eq!(pool_l, f::pool_l());
    assert!(pool_c != pool_l);
    propose(&mut sc, &clock, 4_000, 8_000, 600, 60, 30);
    let (pool_c, pool_l) = pools(&mut sc);
    assert_eq!(pool_c, f::pool_c());
    assert_eq!(pool_l, f::pool_l());
    clock.increment_for_testing(market::timelock_ms());
    commit(&mut sc, &clock);
    let (ltv, _, _, _, _) = params(&mut sc);
    assert_eq!(ltv, 4_000);
    propose(&mut sc, &clock, 4_500, 8_000, 600, 60, 30);
    sc.next_tx(f::admin());
    let admin = sc.take_from_sender<MarketAdminCap>();
    let mut m = sc.take_shared<Market<TSUI, DUSD>>();
    market::cancel(&admin, &mut m);
    sc.return_to_sender(admin);
    ts::return_shared(m);
    let (pool_c, pool_l) = pools(&mut sc);
    assert_eq!(pool_c, f::pool_c());
    assert_eq!(pool_l, f::pool_l());
    f::finish(sc, clock);
}
