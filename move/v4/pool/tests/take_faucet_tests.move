#[test_only]
module essey_v4_pool::take_faucet_tests;

use essey_v3_config::fee_config::FeeConfig;
use essey_v4_pool::harness;
use essey_v4_pool::pool::{Self, Pool, PoolAdminCap};
use std::unit_test::assert_eq;
use sui::clock::Clock;
use sui::coin;
use sui::sui::SUI;
use sui::test_scenario::Scenario;

const RESERVE: u64 = 50_000;
const NOTE_VALUE: u64 = 1_000_000;
const LIVE: u8 = 0;
const EXIT_ONLY: u8 = 1;
const CLOSED: u8 = 2;

/// A stubbed pool holding one deposited note of `NOTE_VALUE` and a faucet reserve of `RESERVE`.
macro fun funded($body: |&mut Pool<SUI>, &FeeConfig<SUI>, &PoolAdminCap, &mut Scenario, &Clock|) {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), NOTE_VALUE, 11, 12);
    pool::fund_faucet(&admin, &mut pool, coin::mint_for_testing<SUI>(RESERVE, sc.ctx()));
    $body(&mut pool, &cfg, &admin, &mut sc, &clock);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test]
fun the_mode_names_are_the_ones_these_tests_use() {
    let (live, exit_only, closed) = pool::modes_for_testing();
    assert_eq!(live, LIVE);
    assert_eq!(exit_only, EXIT_ONLY);
    assert_eq!(closed, CLOSED);
}

#[test]
fun a_closed_pool_gives_up_its_faucet_reserve_and_keeps_its_note_balance() {
    funded!(|pool, _cfg, admin, sc, _clock| {
        pool::set_mode(admin, pool, CLOSED);
        assert_eq!(harness::burn(pool::take_faucet(admin, pool, sc.ctx())), RESERVE);
        assert_eq!(pool.faucet_balance(), 0);
        assert_eq!(pool.balance(), NOTE_VALUE);
    })
}

#[test]
fun the_note_still_withdraws_in_full_after_the_reserve_left() {
    funded!(|pool, cfg, admin, sc, clock| {
        pool::set_mode(admin, pool, CLOSED);
        harness::burn(pool::take_faucet(admin, pool, sc.ctx()));
        pool::set_mode(admin, pool, EXIT_ONLY);
        let root = pool.root();
        harness::withdraw(pool, cfg, clock, sc.ctx(), root, 21, 22, NOTE_VALUE, harness::fresh(), 0);
        assert_eq!(pool.balance(), 0);
    })
}

#[test, expected_failure(abort_code = 41_028, location = essey_v4_pool::pool)]
fun a_live_pool_refuses_the_take() {
    funded!(|pool, _cfg, admin, sc, _clock| { harness::burn(pool::take_faucet(admin, pool, sc.ctx())); })
}

#[test, expected_failure(abort_code = 41_028, location = essey_v4_pool::pool)]
fun an_exit_only_pool_refuses_the_take() {
    funded!(|pool, _cfg, admin, sc, _clock| {
        pool::set_mode(admin, pool, EXIT_ONLY);
        harness::burn(pool::take_faucet(admin, pool, sc.ctx()));
    })
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun a_pool_past_this_code_version_refuses_the_take() {
    funded!(|pool, _cfg, admin, sc, _clock| {
        pool::set_mode(admin, pool, CLOSED);
        pool::set_version_for_testing(pool, 3);
        harness::burn(pool::take_faucet(admin, pool, sc.ctx()));
    })
}
