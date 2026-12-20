#[test_only]
/// `deny_room` retires a room witness; `Pool.version` retires older pool code after `migrate`.
module essey_v4_pool::r1_pool_admin_tests;

use essey_v3_config::fee_config::FeeConfig;
use essey_v4_pool::dev_keys;
use essey_v4_pool::harness::{Self, enc};
use essey_v4_pool::pool::{Self, Pool, PoolAdminCap};
use essey_v4_pool::pool_vk::{Self, VerifyingKey};
use std::unit_test::assert_eq;
use sui::clock::Clock;
use sui::coin;
use sui::sui::SUI;
use sui::test_scenario::{Self as ts, Scenario};

public struct LoanW has drop {}
public struct SaleW has drop {}

/// `LoanW` allowed, one pair reserved for `harness::room()`, then denied. The body's room call must abort 41_008.
macro fun denied($body: |&mut Pool<SUI>, &mut Scenario|) {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    pool::room_reserve<SUI, LoanW>(&mut pool, LoanW {}, harness::room(), 1);
    pool::deny_room<SUI, LoanW>(&admin, &mut pool);
    $body(&mut pool, &mut sc);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

/// The pool set to `version` before the body runs.
macro fun at_version(
    $version: u16,
    $body: |&mut Pool<SUI>, &FeeConfig<SUI>, &PoolAdminCap, &mut Scenario, &Clock|,
) {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    pool::set_version_for_testing(&mut pool, $version);
    $body(&mut pool, &cfg, &admin, &mut sc, &clock);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_008, location = essey_v4_pool::pool)]
fun a_denied_room_cannot_lock_spend() {
    denied!(|pool, _sc| {
        let root = pool.root();
        pool::room_lock_spend<SUI, LoanW>(pool, LoanW {}, harness::room(), root, 1, 2, 3, 4, enc(), enc());
    })
}

#[test, expected_failure(abort_code = 41_008, location = essey_v4_pool::pool)]
fun a_denied_room_cannot_spend() {
    denied!(|pool, _sc| {
        let root = pool.root();
        pool::room_spend<SUI, LoanW>(pool, LoanW {}, root, 1, 2, vector[3, 4], harness::encs(2));
    })
}

#[test, expected_failure(abort_code = 41_008, location = essey_v4_pool::pool)]
fun a_denied_room_cannot_insert() {
    denied!(|pool, _sc| {
        pool::room_insert<SUI, LoanW>(pool, LoanW {}, harness::room(), vector[5, 6], harness::encs(2), 1);
    })
}

#[test, expected_failure(abort_code = 41_008, location = essey_v4_pool::pool)]
fun a_denied_room_cannot_heartbeat() {
    denied!(|pool, _sc| {
        pool::room_heartbeat<SUI, LoanW>(pool, LoanW {}, harness::room(), vector[5, 6], harness::encs(2));
    })
}

#[test, expected_failure(abort_code = 41_008, location = essey_v4_pool::pool)]
fun a_denied_room_cannot_reserve() {
    denied!(|pool, _sc| pool::room_reserve<SUI, LoanW>(pool, LoanW {}, harness::room(), 1))
}

#[test, expected_failure(abort_code = 41_008, location = essey_v4_pool::pool)]
fun a_denied_room_cannot_release() {
    denied!(|pool, _sc| pool::room_release<SUI, LoanW>(pool, LoanW {}, harness::room(), 1))
}

#[test, expected_failure(abort_code = 41_008, location = essey_v4_pool::pool)]
fun a_denied_room_cannot_pay_a_relayer() {
    denied!(|pool, sc| pool::room_pay_relayer<SUI, LoanW>(pool, LoanW {}, 0, sc.ctx()))
}

#[test]
fun deny_leaves_other_witnesses_and_allow_room_restores_the_denied_one() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    pool::allow_room<SUI, SaleW>(&admin, &mut pool);
    pool::room_reserve<SUI, LoanW>(&mut pool, LoanW {}, harness::room(), 1);
    pool::deny_room<SUI, LoanW>(&admin, &mut pool);
    pool::deny_room<SUI, LoanW>(&admin, &mut pool);
    assert!(!pool::room_allowed<SUI, LoanW>(&pool));
    assert!(pool::room_allowed<SUI, SaleW>(&pool));
    pool::room_reserve<SUI, SaleW>(&mut pool, SaleW {}, harness::room(), 1);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    pool::room_release<SUI, LoanW>(&mut pool, LoanW {}, harness::room(), 2);
    assert_eq!(pool.reserved_pairs(), 0);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test]
fun a_pool_below_this_code_still_takes_room_calls_from_it() {
    at_version!(1, |pool, _cfg, _admin, _sc, _clock| {
        pool::room_reserve<SUI, LoanW>(pool, LoanW {}, harness::room(), 1);
        pool::room_release<SUI, LoanW>(pool, LoanW {}, harness::room(), 1);
    });
}

#[test]
fun migrate_moves_an_older_pool_to_this_code_version() {
    at_version!(1, |pool, _cfg, admin, _sc, _clock| {
        pool::migrate(admin, pool);
        assert_eq!(pool.version(), 2);
    });
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun migrate_on_a_pool_at_this_code_version_aborts_41020() {
    at_version!(2, |pool, _cfg, admin, _sc, _clock| pool::migrate(admin, pool));
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun a_pool_migrated_past_this_code_refuses_room_calls() {
    at_version!(3, |pool, _cfg, _admin, _sc, _clock| pool::room_reserve<SUI, LoanW>(pool, LoanW {}, harness::room(), 1));
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun a_pool_migrated_past_this_code_refuses_a_deposit() {
    at_version!(3, |pool, cfg, _admin, sc, clock| harness::deposit(pool, cfg, clock, sc.ctx(), 10, 2, 3));
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun a_pool_migrated_past_this_code_refuses_allow_room() {
    at_version!(3, |pool, _cfg, admin, _sc, _clock| pool::allow_room<SUI, SaleW>(admin, pool));
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun a_pool_migrated_past_this_code_refuses_deny_room() {
    at_version!(3, |pool, _cfg, admin, _sc, _clock| pool::deny_room<SUI, LoanW>(admin, pool));
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun a_pool_migrated_past_this_code_refuses_set_mode() {
    at_version!(3, |pool, _cfg, admin, _sc, _clock| pool::set_mode(admin, pool, 2));
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun a_pool_migrated_past_this_code_refuses_fund_faucet() {
    at_version!(3, |pool, _cfg, admin, sc, _clock| pool::fund_faucet(admin, pool, coin::mint_for_testing<SUI>(1, sc.ctx())));
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun a_pool_migrated_past_this_code_refuses_set_edge_fee_cfg() {
    at_version!(3, |pool, cfg, admin, _sc, _clock| pool::set_edge_fee_cfg(admin, pool, cfg));
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun a_pool_migrated_past_this_code_refuses_pin_vk() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (pool, cfg, admin, faucet) = harness::open(&mut sc);
    let vk_id = pool::issue_vk(&admin, pool_vk::kind_dep(), dev_keys::vk_deposit(), sc.ctx());
    harness::shut(pool, cfg, admin, faucet);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    let vk = ts::take_shared_by_id<VerifyingKey>(&sc, vk_id);
    pool::set_version_for_testing(&mut pool, 3);
    pool::pin_vk(&admin, &mut pool, &vk);
    ts::return_shared(vk);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}
