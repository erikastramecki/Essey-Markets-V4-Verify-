#[test_only]
/// Closeout batch 1, H1/H2/Q7: coins enter and leave a pool only in its denominations, fixed by the coin's decimals,
/// and the faucet grant is the pool's set value with no amount argument. Pools here keep `denoms_for` exactly.
module privacy_v3::b1_denom_tests;

use essey_v3_config::fee_config::{Self, FeeAdminCap, FeeConfig};
use privacy_v3::harness::{Self, enc, encs};
use privacy_v3::pool::{Self, FaucetCap, Pool, PoolAdminCap};
use std::unit_test::{assert_eq, destroy};
use sui::clock::Clock;
use sui::coin;
use sui::coin_registry::{Self, Currency};
use sui::test_scenario::{Self as ts, Scenario};

public struct TC has key { id: UID }

/// `hint` gives each `Currency<TC>` of one test its own registry, since a registry holds one currency per type.
fun currency(decimals: u8, hint: u64): Currency<TC> {
    let mut ctx = tx_context::new_from_hint(@0x0, hint, 0, 0, 0);
    let mut reg = coin_registry::create_coin_data_registry_for_testing(&mut ctx);
    let (init, cap) = coin_registry::new_currency<TC>(
        &mut reg, decimals, b"TC".to_string(), b"Test coin".to_string(), b"".to_string(), b"".to_string(), &mut ctx,
    );
    destroy(cap);
    destroy(reg);
    coin_registry::unwrap_for_testing(init)
}

/// A stubbed `Pool<TC>` made by `new_pool` from a `Currency<TC>` of `decimals`.
fun tc_pool(sc: &mut Scenario, decimals: u8): (Pool<TC>, FeeConfig<TC>, PoolAdminCap, FaucetCap) {
    sc.next_tx(harness::admin());
    let fee_cap = ts::take_from_address<FeeAdminCap>(sc, harness::admin());
    fee_config::create<TC>(&fee_cap, harness::zero_commit(), sc.ctx());
    ts::return_to_address(harness::admin(), fee_cap);
    sc.next_tx(harness::admin());
    let cfg = sc.take_shared<FeeConfig<TC>>();
    let admin = ts::take_from_address<PoolAdminCap>(sc, harness::admin());
    let c = currency(decimals, 7_001);
    pool::new_pool<TC>(&admin, &cfg, 0, &c, sc.ctx());
    destroy(c);
    ts::return_shared(cfg);
    ts::return_to_address(harness::admin(), admin);
    sc.next_tx(harness::admin());
    let mut pool = sc.take_shared<Pool<TC>>();
    pool::enable_stub_for_testing(&mut pool);
    (
        pool,
        sc.take_shared<FeeConfig<TC>>(),
        ts::take_from_address<PoolAdminCap>(sc, harness::admin()),
        ts::take_from_address<FaucetCap>(sc, harness::admin()),
    )
}

fun shut(pool: Pool<TC>, cfg: FeeConfig<TC>, admin: PoolAdminCap, faucet: FaucetCap) {
    ts::return_shared(pool);
    ts::return_shared(cfg);
    ts::return_to_address(harness::admin(), admin);
    ts::return_to_address(harness::admin(), faucet);
}

fun deposit(pool: &mut Pool<TC>, cfg: &FeeConfig<TC>, clock: &Clock, sc: &mut Scenario, value: u64, note: u256) {
    pool::deposit<TC>(
        pool, cfg, coin::mint_for_testing<TC>(value, sc.ctx()), vector[1], note, note + 1, 1, 2, 3,
        harness::zero_commit(), enc(), enc(), clock, sc.ctx(),
    );
}

fun withdraw(pool: &mut Pool<TC>, cfg: &FeeConfig<TC>, clock: &Clock, sc: &mut Scenario, amount: u64, n0: u256) {
    let root = pool.root();
    pool::withdraw<TC>(
        pool, cfg, vector[1], root, n0, n0 + 1, vector[4, 5, 6, 7], 1, 2, 3, harness::zero_commit(),
        amount, harness::fresh(), harness::relayer(), 0, encs(4), clock, sc.ctx(),
    );
}

fun grant(pool: &mut Pool<TC>, cfg: &FeeConfig<TC>, faucet: &FaucetCap, clock: &Clock) {
    pool::faucet_grant<TC>(
        pool, faucet, cfg, vector[1], 8, 9, 1, 2, 3, harness::zero_commit(), enc(), enc(), clock,
    );
}

/// The body runs on a fresh `Pool<TC>` of `$decimals`.
macro fun with_pool(
    $decimals: u8,
    $body: |&mut Pool<TC>, &FeeConfig<TC>, &PoolAdminCap, &FaucetCap, &mut Scenario, &Clock|,
) {
    let (mut sc, clock) = harness::start();
    let (mut pool, cfg, admin, faucet) = tc_pool(&mut sc, $decimals);
    $body(&mut pool, &cfg, &admin, &faucet, &mut sc, &clock);
    shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test]
fun denoms_for_6_and_9_are_the_published_sets() {
    assert_eq!(pool::denoms_for(6), vector[100_000, 1_000_000, 10_000_000, 100_000_000]);
    assert_eq!(pool::denoms_for(9), vector[10_000_000, 100_000_000, 1_000_000_000]);
}

#[test, expected_failure(abort_code = 41_024, location = privacy_v3::pool)]
fun denoms_for_any_other_decimals_aborts_41024() {
    pool::denoms_for(8);
}

#[test, expected_failure(abort_code = 41_024, location = privacy_v3::pool)]
fun new_pool_for_a_coin_of_8_decimals_aborts_41024() {
    with_pool!(8, |_pool, _cfg, _admin, _faucet, _sc, _clock| {});
}

#[test]
fun new_pool_takes_its_denominations_from_the_currency() {
    with_pool!(6, |pool, _cfg, _admin, _faucet, _sc, _clock| {
        assert_eq!(pool.denominations(), pool::denoms_for(6));
        assert_eq!(pool.version(), 3);
    });
}

#[test]
fun every_denomination_of_a_6_decimal_pool_deposits_and_withdraws() {
    with_pool!(6, |pool, cfg, _admin, _faucet, sc, clock| {
        let set = pool::denoms_for(6);
        let mut total = 0;
        set.do_ref!(|d| {
            deposit(pool, cfg, clock, sc, *d, (*d as u256) * 10);
            total = total + *d;
        });
        assert_eq!(pool.balance(), total);
        set.do_ref!(|d| withdraw(pool, cfg, clock, sc, *d, (*d as u256) * 10 + 5));
        assert_eq!(pool.balance(), 0);
    });
}

#[test]
fun every_denomination_of_a_9_decimal_pool_deposits_and_withdraws() {
    with_pool!(9, |pool, cfg, _admin, _faucet, sc, clock| {
        let set = pool::denoms_for(9);
        set.do_ref!(|d| deposit(pool, cfg, clock, sc, *d, (*d as u256) * 10));
        set.do_ref!(|d| withdraw(pool, cfg, clock, sc, *d, (*d as u256) * 10 + 5));
        assert_eq!(pool.balance(), 0);
    });
}

#[test, expected_failure(abort_code = 41_023, location = privacy_v3::pool)]
fun a_withdraw_one_unit_over_a_denomination_aborts_41023() {
    with_pool!(6, |pool, cfg, _admin, _faucet, sc, clock| {
        deposit(pool, cfg, clock, sc, 100_000_000, 10);
        withdraw(pool, cfg, clock, sc, 1_000_001, 20);
    });
}

#[test, expected_failure(abort_code = 41_023, location = privacy_v3::pool)]
fun a_withdraw_of_a_9_decimal_denomination_from_a_6_decimal_pool_aborts_41023() {
    with_pool!(6, |pool, cfg, _admin, _faucet, sc, clock| {
        deposit(pool, cfg, clock, sc, 100_000_000, 10);
        withdraw(pool, cfg, clock, sc, 1_000_000_000, 20);
    });
}

#[test, expected_failure(abort_code = 41_023, location = privacy_v3::pool)]
fun a_deposit_one_unit_under_a_denomination_aborts_41023() {
    with_pool!(9, |pool, cfg, _admin, _faucet, sc, clock| deposit(pool, cfg, clock, sc, 99_999_999, 10));
}

#[test]
fun faucet_grant_moves_exactly_the_set_grant_from_faucet_to_balance() {
    with_pool!(6, |pool, cfg, admin, faucet, sc, clock| {
        pool::fund_faucet(admin, pool, coin::mint_for_testing<TC>(25_000_000, sc.ctx()));
        pool::set_faucet_grant(admin, pool, 10_000_000);
        assert_eq!(pool.faucet_grant_value(), 10_000_000);
        grant(pool, cfg, faucet, clock);
        assert_eq!(pool.balance(), 10_000_000);
        assert_eq!(pool.faucet_balance(), 15_000_000);
        pool::set_faucet_grant(admin, pool, 2_000_000);
        grant(pool, cfg, faucet, clock);
        assert_eq!(pool.balance(), 12_000_000);
        assert_eq!(pool.faucet_balance(), 13_000_000);
    });
}

#[test, expected_failure(abort_code = 41_027, location = privacy_v3::pool)]
fun faucet_grant_with_no_grant_set_aborts_41027() {
    with_pool!(6, |pool, cfg, admin, faucet, sc, clock| {
        pool::fund_faucet(admin, pool, coin::mint_for_testing<TC>(25_000_000, sc.ctx()));
        grant(pool, cfg, faucet, clock);
    });
}

#[test, expected_failure(abort_code = 41_012, location = privacy_v3::pool)]
fun faucet_grant_larger_than_the_faucet_aborts_41012() {
    with_pool!(6, |pool, cfg, admin, faucet, sc, clock| {
        pool::fund_faucet(admin, pool, coin::mint_for_testing<TC>(9_999_999, sc.ctx()));
        pool::set_faucet_grant(admin, pool, 10_000_000);
        grant(pool, cfg, faucet, clock);
    });
}

#[test, expected_failure(abort_code = 41_011, location = privacy_v3::pool)]
fun a_zero_faucet_grant_aborts_41011() {
    with_pool!(6, |pool, _cfg, admin, _faucet, _sc, _clock| pool::set_faucet_grant(admin, pool, 0));
}

#[test, expected_failure(abort_code = 41_025, location = privacy_v3::pool)]
fun the_retired_new_aborts_41025() {
    with_pool!(6, |_pool, cfg, admin, _faucet, sc, _clock| pool::new<TC>(admin, cfg, 0, sc.ctx()));
}

#[test, expected_failure(abort_code = 41_025, location = privacy_v3::pool)]
fun the_retired_faucet_deposit_aborts_41025() {
    with_pool!(6, |pool, cfg, admin, faucet, sc, clock| {
        pool::fund_faucet(admin, pool, coin::mint_for_testing<TC>(25_000_000, sc.ctx()));
        pool::faucet_deposit<TC>(
            pool, faucet, cfg, 10_000_000, vector[1], 8, 9, 1, 2, 3, harness::zero_commit(), enc(), enc(), clock,
        );
    });
}

/// A version-2 pool takes the denominations of the `Currency` it is migrated with, not the ones it was made with.
#[test]
fun migrate_denoms_moves_a_version_2_pool_to_3_with_its_currency_denominations() {
    with_pool!(6, |pool, _cfg, admin, _faucet, _sc, _clock| {
        pool::to_v2_for_testing(pool);
        assert_eq!(pool.version(), 2);
        let c = currency(9, 7_002);
        pool::migrate_denoms(admin, pool, &c);
        destroy(c);
        assert_eq!(pool.version(), 3);
        assert_eq!(pool.denominations(), pool::denoms_for(9));
    });
}

#[test, expected_failure(abort_code = 41_020, location = privacy_v3::pool)]
fun migrate_denoms_on_a_version_3_pool_aborts_41020() {
    with_pool!(6, |pool, _cfg, admin, _faucet, _sc, _clock| {
        let c = currency(6, 7_002);
        pool::migrate_denoms(admin, pool, &c);
        destroy(c);
    });
}

#[test, expected_failure(abort_code = 41_026, location = privacy_v3::pool)]
fun an_unmigrated_pool_refuses_a_deposit_41026() {
    with_pool!(6, |pool, cfg, _admin, _faucet, sc, clock| {
        pool::to_v2_for_testing(pool);
        deposit(pool, cfg, clock, sc, 1_000_000, 10);
    });
}

#[test, expected_failure(abort_code = 41_026, location = privacy_v3::pool)]
fun an_unmigrated_pool_refuses_a_withdraw_41026() {
    with_pool!(6, |pool, cfg, _admin, _faucet, sc, clock| {
        deposit(pool, cfg, clock, sc, 1_000_000, 10);
        pool::to_v2_for_testing(pool);
        withdraw(pool, cfg, clock, sc, 1_000_000, 20);
    });
}
