#[test_only]
module essey_v4_pool::mode_tests;

use essey_v3_config::fee_config::FeeConfig;
use essey_v4_pool::harness::{Self, enc, encs};
use essey_v4_pool::pool::{Self, FaucetCap, Pool, PoolAdminCap};
use std::unit_test::assert_eq;
use sui::clock::Clock;
use sui::coin;
use sui::sui::SUI;
use sui::test_scenario::Scenario;

public struct LoanW has drop {}

const NOTE_VALUE: u64 = 1_000_000;
const LIVE: u8 = 0;
const EXIT_ONLY: u8 = 1;
const CLOSED: u8 = 2;

/// A stubbed pool with one note, `LoanW` allowed, two pairs reserved for `harness::room()` and a funded faucet grant,
/// all set up while LIVE; then `$mode`.
macro fun in_mode(
    $mode: u8,
    $body: |&mut Pool<SUI>, &FeeConfig<SUI>, &PoolAdminCap, &FaucetCap, &mut Scenario, &Clock|,
) {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), NOTE_VALUE, 11, 12);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    pool::room_reserve<SUI, LoanW>(&mut pool, LoanW {}, harness::room(), 2);
    pool::fund_faucet(&admin, &mut pool, coin::mint_for_testing<SUI>(500, sc.ctx()));
    pool::set_faucet_grant(&admin, &mut pool, 200);
    pool::set_mode(&admin, &mut pool, $mode);
    $body(&mut pool, &cfg, &admin, &faucet, &mut sc, &clock);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

/// The same world at LIVE, then moved past this code's version: every call below must abort 41_020.
macro fun past_version($body: |&mut Pool<SUI>, &FeeConfig<SUI>, &PoolAdminCap, &FaucetCap, &mut Scenario, &Clock|) {
    in_mode!(LIVE, |pool, cfg, admin, faucet, sc, clock| {
        pool::set_version_for_testing(pool, 3);
        $body(pool, cfg, admin, faucet, sc, clock)
    })
}

fun grant(pool: &mut Pool<SUI>, faucet: &FaucetCap, cfg: &FeeConfig<SUI>, clock: &Clock) {
    pool::faucet_grant<SUI>(pool, faucet, cfg, vector[1], 8, 9, 1, 2, 3, harness::zero_commit(), enc(), enc(), clock);
}

fun withdraw_note(pool: &mut Pool<SUI>, cfg: &FeeConfig<SUI>, clock: &Clock, sc: &mut Scenario) {
    let root = pool.root();
    harness::withdraw(pool, cfg, clock, sc.ctx(), root, 21, 22, NOTE_VALUE, harness::fresh(), 0);
}

fun apply(pool: &mut Pool<SUI>) {
    let root = pool.root();
    pool::room_apply<SUI, LoanW>(pool, LoanW {}, root, vector[31, 32], vector[33, 34, 35, 36], encs(4));
}

fun spend(pool: &mut Pool<SUI>) {
    let root = pool.root();
    pool::room_spend<SUI, LoanW>(pool, LoanW {}, root, 41, 42, vector[43, 44], encs(2));
}

fun lock_spend(pool: &mut Pool<SUI>) {
    let root = pool.root();
    pool::room_lock_spend<SUI, LoanW>(pool, LoanW {}, harness::room(), root, 51, 52, 53, 54, enc(), enc());
}

#[test, expected_failure(abort_code = 41_030, location = essey_v4_pool::pool)]
fun a_mode_past_closed_aborts_41030() {
    in_mode!(LIVE, |pool, _cfg, admin, _faucet, _sc, _clock| pool::set_mode(admin, pool, CLOSED + 1))
}

#[test]
fun exit_only_keeps_every_exit() {
    in_mode!(EXIT_ONLY, |pool, cfg, _admin, _faucet, sc, clock| {
        withdraw_note(pool, cfg, clock, sc);
        apply(pool);
        spend(pool);
        pool::room_insert<SUI, LoanW>(pool, LoanW {}, harness::room(), vector[61, 62], encs(2), 1);
        pool::room_heartbeat<SUI, LoanW>(pool, LoanW {}, harness::room(), vector[63, 64], encs(2));
        pool::room_release<SUI, LoanW>(pool, LoanW {}, harness::room(), 1);
        pool::room_pay_relayer<SUI, LoanW>(pool, LoanW {}, 0, sc.ctx());
        assert_eq!(pool.balance(), 0);
        assert_eq!(pool.reserved_pairs(), 0);
    })
}

#[test]
fun back_to_live_takes_new_business_again() {
    in_mode!(EXIT_ONLY, |pool, cfg, admin, faucet, sc, clock| {
        pool::set_mode(admin, pool, LIVE);
        grant(pool, faucet, cfg, clock);
        lock_spend(pool);
        assert_eq!(pool.balance(), NOTE_VALUE + 200);
    })
}

#[test, expected_failure(abort_code = 41_029, location = essey_v4_pool::pool)]
fun exit_only_refuses_a_deposit() {
    in_mode!(EXIT_ONLY, |pool, cfg, _admin, _faucet, sc, clock| {
        harness::deposit(pool, cfg, clock, sc.ctx(), NOTE_VALUE, 13, 14)
    })
}

#[test, expected_failure(abort_code = 41_029, location = essey_v4_pool::pool)]
fun exit_only_refuses_a_faucet_grant() {
    in_mode!(EXIT_ONLY, |pool, cfg, _admin, faucet, _sc, clock| grant(pool, faucet, cfg, clock))
}

#[test, expected_failure(abort_code = 41_029, location = essey_v4_pool::pool)]
fun exit_only_refuses_a_transfer() {
    in_mode!(EXIT_ONLY, |pool, cfg, _admin, _faucet, sc, clock| {
        let root = pool.root();
        harness::transfer(pool, cfg, clock, sc.ctx(), root, 21, 22, vector[4, 5, 6, 7], 0);
    })
}

#[test, expected_failure(abort_code = 41_029, location = essey_v4_pool::pool)]
fun exit_only_refuses_a_lock_spend() {
    in_mode!(EXIT_ONLY, |pool, _cfg, _admin, _faucet, _sc, _clock| lock_spend(pool))
}

#[test, expected_failure(abort_code = 41_029, location = essey_v4_pool::pool)]
fun exit_only_refuses_a_reserve() {
    in_mode!(EXIT_ONLY, |pool, _cfg, _admin, _faucet, _sc, _clock| {
        pool::room_reserve<SUI, LoanW>(pool, LoanW {}, harness::room(), 1)
    })
}

#[test]
fun exit_only_and_closed_leave_the_capacity_check_to_capacity() {
    in_mode!(EXIT_ONLY, |pool, _cfg, admin, _faucet, _sc, _clock| {
        pool::assert_new_business_room(pool, 2);
        pool::set_mode(admin, pool, CLOSED);
        pool::assert_new_business_room(pool, 2);
    })
}

#[test, expected_failure(abort_code = 41_001, location = essey_v4_pool::pool)]
fun closed_refuses_a_withdraw() {
    in_mode!(CLOSED, |pool, cfg, _admin, _faucet, sc, clock| withdraw_note(pool, cfg, clock, sc))
}

#[test, expected_failure(abort_code = 41_001, location = essey_v4_pool::pool)]
fun closed_refuses_room_apply() {
    in_mode!(CLOSED, |pool, _cfg, _admin, _faucet, _sc, _clock| apply(pool))
}

#[test, expected_failure(abort_code = 41_001, location = essey_v4_pool::pool)]
fun closed_refuses_room_spend() {
    in_mode!(CLOSED, |pool, _cfg, _admin, _faucet, _sc, _clock| spend(pool))
}

#[test, expected_failure(abort_code = 41_001, location = essey_v4_pool::pool)]
fun closed_refuses_room_insert() {
    in_mode!(CLOSED, |pool, _cfg, _admin, _faucet, _sc, _clock| {
        pool::room_insert<SUI, LoanW>(pool, LoanW {}, harness::room(), vector[61, 62], encs(2), 1)
    })
}

#[test, expected_failure(abort_code = 41_001, location = essey_v4_pool::pool)]
fun closed_refuses_a_heartbeat() {
    in_mode!(CLOSED, |pool, _cfg, _admin, _faucet, _sc, _clock| {
        pool::room_heartbeat<SUI, LoanW>(pool, LoanW {}, harness::room(), vector[63, 64], encs(2))
    })
}

#[test, expected_failure(abort_code = 41_001, location = essey_v4_pool::pool)]
fun closed_refuses_a_release() {
    in_mode!(CLOSED, |pool, _cfg, _admin, _faucet, _sc, _clock| {
        pool::room_release<SUI, LoanW>(pool, LoanW {}, harness::room(), 1)
    })
}

#[test, expected_failure(abort_code = 41_001, location = essey_v4_pool::pool)]
fun closed_refuses_a_relayer_payment() {
    in_mode!(CLOSED, |pool, _cfg, _admin, _faucet, sc, _clock| {
        pool::room_pay_relayer<SUI, LoanW>(pool, LoanW {}, 0, sc.ctx())
    })
}

#[test, expected_failure(abort_code = 41_001, location = essey_v4_pool::pool)]
fun closed_refuses_a_tree_roll() {
    in_mode!(CLOSED, |pool, _cfg, _admin, _faucet, _sc, _clock| pool::roll_tree(pool))
}

#[test, expected_failure(abort_code = 41_001, location = essey_v4_pool::pool)]
fun closed_refuses_a_deposit() {
    in_mode!(CLOSED, |pool, cfg, _admin, _faucet, sc, clock| {
        harness::deposit(pool, cfg, clock, sc.ctx(), NOTE_VALUE, 13, 14)
    })
}


#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun past_version_refuses_set_faucet_grant() {
    past_version!(|pool, _cfg, admin, _faucet, _sc, _clock| pool::set_faucet_grant(admin, pool, 1))
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun past_version_refuses_a_faucet_grant() {
    past_version!(|pool, cfg, _admin, faucet, _sc, clock| grant(pool, faucet, cfg, clock))
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun past_version_refuses_a_transfer() {
    past_version!(|pool, cfg, _admin, _faucet, sc, clock| {
        let root = pool.root();
        harness::transfer(pool, cfg, clock, sc.ctx(), root, 21, 22, vector[4, 5, 6, 7], 0);
    })
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun past_version_refuses_a_withdraw() {
    past_version!(|pool, cfg, _admin, _faucet, sc, clock| withdraw_note(pool, cfg, clock, sc))
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun past_version_refuses_a_lock_spend() {
    past_version!(|pool, _cfg, _admin, _faucet, _sc, _clock| lock_spend(pool))
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun past_version_refuses_room_spend() {
    past_version!(|pool, _cfg, _admin, _faucet, _sc, _clock| spend(pool))
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun past_version_refuses_room_apply() {
    past_version!(|pool, _cfg, _admin, _faucet, _sc, _clock| apply(pool))
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun past_version_refuses_room_insert() {
    past_version!(|pool, _cfg, _admin, _faucet, _sc, _clock| {
        pool::room_insert<SUI, LoanW>(pool, LoanW {}, harness::room(), vector[61, 62], encs(2), 1)
    })
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun past_version_refuses_a_heartbeat() {
    past_version!(|pool, _cfg, _admin, _faucet, _sc, _clock| {
        pool::room_heartbeat<SUI, LoanW>(pool, LoanW {}, harness::room(), vector[63, 64], encs(2))
    })
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun past_version_refuses_a_release() {
    past_version!(|pool, _cfg, _admin, _faucet, _sc, _clock| {
        pool::room_release<SUI, LoanW>(pool, LoanW {}, harness::room(), 1)
    })
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun past_version_refuses_a_relayer_payment() {
    past_version!(|pool, _cfg, _admin, _faucet, sc, _clock| {
        pool::room_pay_relayer<SUI, LoanW>(pool, LoanW {}, 0, sc.ctx())
    })
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun past_version_refuses_a_tree_roll() {
    past_version!(|pool, _cfg, _admin, _faucet, _sc, _clock| pool::roll_tree(pool))
}
