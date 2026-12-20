#[test_only]
module essey_v4_pool::fee_at_create_tests;

use essey_v4_pool::harness;
use essey_v4_pool::pool;
use std::unit_test::assert_eq;
use sui::coin::Coin;
use sui::sui::SUI;
use sui::test_scenario as ts;

const FEE: u64 = 7;

public struct FeeW has drop {}

fun room_pay(created: u64, paid: u64) {
    let (mut sc, clock) = harness::start();
    harness::boot_fee(&mut sc, created);
    let (mut pool, cfg, admin, faucet) = harness::open_as(&mut sc, harness::relayer());
    pool::allow_room<SUI, FeeW>(&admin, &mut pool);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 1_000, 2, 3);
    assert_eq!(pool.relayer_fee(), created);
    pool::room_pay_relayer<SUI, FeeW>(&mut pool, FeeW {}, paid, sc.ctx());
    assert_eq!(pool.balance(), 1_000 - paid);
    harness::shut(pool, cfg, admin, faucet);
    sc.next_tx(harness::relayer());
    if (paid > 0) {
        let coin = ts::take_from_address<Coin<SUI>>(&sc, harness::relayer());
        assert_eq!(harness::burn(coin), paid);
    };
    assert!(!ts::has_most_recent_for_address<Coin<SUI>>(harness::relayer()));
    harness::end(sc, clock);
}

#[test]
fun a_pool_created_with_a_fee_pays_exactly_that_fee() { room_pay(FEE, FEE) }

#[test, expected_failure(abort_code = 41_015, location = essey_v4_pool::pool)]
fun a_lower_fee_than_created_aborts_41015() { room_pay(FEE, FEE - 1) }

#[test, expected_failure(abort_code = 41_015, location = essey_v4_pool::pool)]
fun a_higher_fee_than_created_aborts_41015() { room_pay(FEE, FEE + 1) }

#[test, expected_failure(abort_code = 41_015, location = essey_v4_pool::pool)]
fun fee_0_on_a_fee_pool_aborts_41015() { room_pay(FEE, 0) }

#[test]
fun a_pool_created_with_fee_0_pays_nothing() { room_pay(0, 0) }

#[test, expected_failure(abort_code = 41_015, location = essey_v4_pool::pool)]
fun a_fee_on_a_fee_0_pool_aborts_41015() { room_pay(0, 1) }

fun withdraw_with(created: u64, paid: u64) {
    let (mut sc, clock) = harness::start();
    harness::boot_fee(&mut sc, created);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 1_000, 2, 3);
    let root = pool.root();
    harness::withdraw(&mut pool, &cfg, &clock, sc.ctx(), root, 20, 21, 400, harness::fresh(), paid);
    assert_eq!(pool.balance(), 1_000 - 400 - paid);
    harness::shut(pool, cfg, admin, faucet);
    sc.next_tx(harness::relayer());
    let coin = ts::take_from_address<Coin<SUI>>(&sc, harness::relayer());
    assert_eq!(harness::burn(coin), paid);
    harness::end(sc, clock);
}

#[test]
fun the_created_fee_also_binds_withdraw() { withdraw_with(FEE, FEE) }

#[test, expected_failure(abort_code = 41_015, location = essey_v4_pool::pool)]
fun withdraw_with_fee_0_on_a_fee_pool_aborts_41015() { withdraw_with(FEE, 0) }

const MAX: u64 = 18_446_744_073_709_551_615;

#[test, expected_failure(abort_code = 41_012, location = essey_v4_pool::pool)]
fun a_max_fee_room_pay_aborts_41012() { room_pay(MAX, MAX) }

#[test, expected_failure(abort_code = 41_015, location = essey_v4_pool::pool)]
fun max_minus_1_on_a_max_pool_aborts_41015() { room_pay(MAX, MAX - 1) }

#[test, expected_failure(abort_code = 41_012, location = essey_v4_pool::pool)]
fun a_max_fee_withdraw_aborts_41012() { withdraw_with(MAX, MAX) }

fun transfer_with(created: u64, paid: u64) {
    let (mut sc, clock) = harness::start();
    harness::boot_fee(&mut sc, created);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 1_000, 2, 3);
    let root = pool.root();
    harness::transfer(&mut pool, &cfg, &clock, sc.ctx(), root, 10, 11, vector[4, 5, 6, 7], paid);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_012, location = essey_v4_pool::pool)]
fun a_max_fee_transfer_aborts_41012() { transfer_with(MAX, MAX) }

#[test, expected_failure(abort_code = 41_015, location = essey_v4_pool::pool)]
fun transfer_with_fee_0_on_a_max_pool_aborts_41015() { transfer_with(MAX, 0) }
