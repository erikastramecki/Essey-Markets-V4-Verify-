#[test_only]
module essey_v4_pool::z1_room_apply_tests;

use essey_v3_config::domains;
use essey_v3_config::fee_config::FeeConfig;
use essey_v4_pool::harness;
use essey_v4_pool::pool::{Self, FaucetCap, Pool, PoolAdminCap};
use std::unit_test::assert_eq;
use sui::clock::Clock;
use sui::event;
use sui::sui::SUI;
use sui::test_scenario::Scenario;

public struct LoanW has drop {}
public struct SaleW has drop {}
public struct Outsider has drop {}

const N_LOCK: u256 = 0x10c;

fun world(): (Scenario, Clock, Pool<SUI>, FeeConfig<SUI>, PoolAdminCap, FaucetCap) {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    pool::allow_room<SUI, SaleW>(&admin, &mut pool);
    (sc, clock, pool, cfg, admin, faucet)
}

fun settle(pool: &mut Pool<SUI>, n_lock: u256, n_dummy: u256) {
    let root = pool.root();
    pool::room_apply<SUI, LoanW>(pool, LoanW {}, root, vector[n_lock, n_dummy], vector[1, 2, 3, 4], harness::encs(4));
}

fun reclaim(pool: &mut Pool<SUI>, n_lock: u256, n_dummy: u256) {
    let root = pool.root();
    pool::room_apply<SUI, LoanW>(pool, LoanW {}, root, vector[n_lock, n_dummy], vector[5, 6, 7, 8], harness::encs(4));
}

fun finish(pool: &mut Pool<SUI>, n_lock: u256, n_dummy: u256) {
    let root = pool.root();
    pool::room_apply<SUI, SaleW>(pool, SaleW {}, root, vector[n_lock, n_dummy], vector[9, 10, 11, 12], harness::encs(4));
}

fun free(pool: &Pool<SUI>): u64 { pool::cap_leaves() - pool.next_index() - 2 * pool.reserved_pairs() }

#[test]
fun room_apply_spends_two_and_inserts_four_in_order() {
    let (sc, clock, mut pool, cfg, admin, faucet) = world();
    pool::room_reserve<SUI, LoanW>(&mut pool, LoanW {}, harness::room(), 3);
    settle(&mut pool, N_LOCK, 0xd1);
    assert!(pool.is_spent(N_LOCK) && pool.is_spent(0xd1));
    assert_eq!(pool.next_index(), 4);
    assert_eq!(pool.reserved_pairs(), 3);
    assert_eq!(pool.balance(), 0);
    let nulls = event::events_by_type<pool::NewNullifier>();
    assert_eq!(nulls.length(), 2);
    assert_eq!(pool::nullifier_of(&nulls[0]), N_LOCK);
    assert_eq!(pool::nullifier_of(&nulls[1]), 0xd1);
    let ev = event::events_by_type<pool::PoolCommitment<SUI>>();
    assert_eq!(ev.length(), 4);
    let mut i = 0;
    while (i < 4) {
        let (index, commitment, enc) = pool::commitment_parts(&ev[i]);
        assert_eq!(index, i);
        assert_eq!(commitment, (i as u256) + 1);
        assert_eq!(enc, harness::enc());
        i = i + 1;
    };
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_004, location = essey_v4_pool::pool)]
fun settle_first_then_reclaim_of_the_same_lock_aborts_41004() {
    let (sc, clock, mut pool, cfg, admin, faucet) = world();
    settle(&mut pool, N_LOCK, 0xd1);
    reclaim(&mut pool, N_LOCK, 0xd2);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_004, location = essey_v4_pool::pool)]
fun reclaim_first_then_settle_of_the_same_lock_aborts_41004() {
    let (sc, clock, mut pool, cfg, admin, faucet) = world();
    reclaim(&mut pool, N_LOCK, 0xd1);
    settle(&mut pool, N_LOCK, 0xd2);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_004, location = essey_v4_pool::pool)]
fun sale_finish_first_then_loan_reclaim_of_the_same_bid_lock_aborts_41004() {
    let (sc, clock, mut pool, cfg, admin, faucet) = world();
    finish(&mut pool, N_LOCK, 0xd1);
    reclaim(&mut pool, N_LOCK, 0xd2);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_004, location = essey_v4_pool::pool)]
fun loan_reclaim_first_then_sale_finish_of_the_same_bid_lock_aborts_41004() {
    let (sc, clock, mut pool, cfg, admin, faucet) = world();
    reclaim(&mut pool, N_LOCK, 0xd1);
    finish(&mut pool, N_LOCK, 0xd2);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test]
fun a_settle_and_a_reclaim_of_different_locks_both_land() {
    let (sc, clock, mut pool, cfg, admin, faucet) = world();
    settle(&mut pool, N_LOCK, 0xd1);
    reclaim(&mut pool, N_LOCK + 1, 0xd2);
    assert_eq!(pool.next_index(), 8);
    assert_eq!(event::events_by_type<pool::NewNullifier>().length(), 4);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_004, location = essey_v4_pool::pool)]
fun a_repeated_dummy_nullifier_aborts_41004() {
    let (sc, clock, mut pool, cfg, admin, faucet) = world();
    settle(&mut pool, N_LOCK, 0xd1);
    reclaim(&mut pool, N_LOCK + 1, 0xd1);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_022, location = essey_v4_pool::pool)]
fun three_nullifiers_abort_41022() {
    let (sc, clock, mut pool, cfg, admin, faucet) = world();
    let root = pool.root();
    pool::room_apply<SUI, LoanW>(&mut pool, LoanW {}, root, vector[1, 2, 3], vector[4, 5, 6, 7], harness::encs(4));
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_022, location = essey_v4_pool::pool)]
fun one_nullifier_aborts_41022() {
    let (sc, clock, mut pool, cfg, admin, faucet) = world();
    let root = pool.root();
    pool::room_apply<SUI, LoanW>(&mut pool, LoanW {}, root, vector[1], vector[4, 5, 6, 7], harness::encs(4));
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_010, location = essey_v4_pool::pool)]
fun two_leaves_abort_41010() {
    let (sc, clock, mut pool, cfg, admin, faucet) = world();
    let root = pool.root();
    pool::room_apply<SUI, LoanW>(&mut pool, LoanW {}, root, vector[1, 2], vector[4, 5], harness::encs(2));
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_010, location = essey_v4_pool::pool)]
fun six_leaves_abort_41010() {
    let (sc, clock, mut pool, cfg, admin, faucet) = world();
    let root = pool.root();
    pool::room_apply<SUI, LoanW>(
        &mut pool, LoanW {}, root, vector[1, 2], vector[4, 5, 6, 7, 8, 9], harness::encs(6),
    );
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_017, location = essey_v4_pool::pool)]
fun three_encs_for_four_leaves_abort_41017() {
    let (sc, clock, mut pool, cfg, admin, faucet) = world();
    let root = pool.root();
    pool::room_apply<SUI, LoanW>(&mut pool, LoanW {}, root, vector[1, 2], vector[4, 5, 6, 7], harness::encs(3));
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_014, location = essey_v4_pool::pool)]
fun a_leaf_outside_the_field_aborts_41014() {
    let (sc, clock, mut pool, cfg, admin, faucet) = world();
    let root = pool.root();
    pool::room_apply<SUI, LoanW>(
        &mut pool, LoanW {}, root, vector[1, 2], vector[4, 5, 6, domains::r()], harness::encs(4),
    );
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_014, location = essey_v4_pool::pool)]
fun a_nullifier_outside_the_field_aborts_41014() {
    let (sc, clock, mut pool, cfg, admin, faucet) = world();
    let root = pool.root();
    pool::room_apply<SUI, LoanW>(
        &mut pool, LoanW {}, root, vector[1, domains::r()], vector[4, 5, 6, 7], harness::encs(4),
    );
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_002, location = essey_v4_pool::pool)]
fun an_unknown_root_aborts_41002() {
    let (sc, clock, mut pool, cfg, admin, faucet) = world();
    pool::room_apply<SUI, LoanW>(&mut pool, LoanW {}, 0xbad, vector[1, 2], vector[4, 5, 6, 7], harness::encs(4));
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_003, location = essey_v4_pool::pool)]
fun the_same_nullifier_twice_aborts_41003() {
    let (sc, clock, mut pool, cfg, admin, faucet) = world();
    settle(&mut pool, N_LOCK, N_LOCK);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_008, location = essey_v4_pool::pool)]
fun an_outsider_cannot_room_apply_41008() {
    let (sc, clock, mut pool, cfg, admin, faucet) = world();
    let root = pool.root();
    pool::room_apply<SUI, Outsider>(&mut pool, Outsider {}, root, vector[1, 2], vector[4, 5, 6, 7], harness::encs(4));
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_008, location = essey_v4_pool::pool)]
fun a_denied_room_cannot_room_apply_41008() {
    let (sc, clock, mut pool, cfg, admin, faucet) = world();
    pool::deny_room<SUI, SaleW>(&admin, &mut pool);
    finish(&mut pool, N_LOCK, 0xd1);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_001, location = essey_v4_pool::pool)]
fun a_closed_pool_refuses_room_apply_41001() {
    let (sc, clock, mut pool, cfg, admin, faucet) = world();
    pool::set_mode(&admin, &mut pool, 2);
    settle(&mut pool, N_LOCK, 0xd1);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test]
fun room_apply_may_fill_the_heartbeat_reserve_to_the_last_leaf() {
    let (sc, clock, mut pool, cfg, admin, faucet) = world();
    pool::room_reserve<SUI, LoanW>(&mut pool, LoanW {}, harness::room(), 2);
    pool::set_next_index_for_testing(&mut pool, pool::cap_leaves() - 4 - 4);
    assert_eq!(free(&pool), 4);
    settle(&mut pool, N_LOCK, 0xd1);
    assert_eq!(free(&pool), 0);
    assert_eq!(pool.reserved_pairs(), 2);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_007, location = essey_v4_pool::pool)]
fun room_apply_never_eats_leaves_an_r1_room_holds_reserved_41007() {
    let (sc, clock, mut pool, cfg, admin, faucet) = world();
    pool::room_reserve<SUI, LoanW>(&mut pool, LoanW {}, harness::room(), 2);
    pool::set_next_index_for_testing(&mut pool, pool::cap_leaves() - 4 - 2);
    assert_eq!(free(&pool), 2);
    settle(&mut pool, N_LOCK, 0xd1);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

/// 2026-12-01 item 6: the 64-leaf reserve holds 16 Z1 heartbeats of 4 leaves each.
fun z1_heartbeats_at(n: u64) {
    let (sc, clock, mut pool, cfg, admin, faucet) = world();
    pool::set_next_index_for_testing(&mut pool, pool::cap_leaves() - pool::heartbeat_reserve());
    assert_eq!(free(&pool), 64);
    let mut i = 0;
    while (i < n) {
        settle(&mut pool, 0x5000 + (i as u256), 0x6000 + (i as u256));
        i = i + 1;
    };
    assert_eq!(free(&pool), 64 - 4 * n);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test]
fun sixteen_z1_heartbeats_fill_the_64_leaf_reserve_to_zero() { z1_heartbeats_at(16) }

#[test, expected_failure(abort_code = 41_007, location = essey_v4_pool::pool)]
fun a_seventeenth_z1_heartbeat_on_a_drained_reserve_aborts_41007() { z1_heartbeats_at(17) }

#[test, expected_failure(abort_code = 41_007, location = essey_v4_pool::pool)]
fun new_business_is_refused_once_a_z1_heartbeat_ate_into_the_reserve_41007() {
    let (sc, clock, mut pool, cfg, admin, faucet) = world();
    pool::set_next_index_for_testing(&mut pool, pool::cap_leaves() - pool::heartbeat_reserve() - 4);
    pool::assert_new_business_room(&pool, 2);
    settle(&mut pool, 0x5000, 0x6000);
    pool::assert_new_business_room(&pool, 2);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}
