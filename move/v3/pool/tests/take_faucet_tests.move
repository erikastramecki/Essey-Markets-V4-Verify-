#[test_only]
module privacy_v3::take_faucet_tests;

use essey_v3_config::fee_config::FeeConfig;
use privacy_v3::harness;
use privacy_v3::pool::{Self, Pool, PoolAdminCap};
use std::unit_test::assert_eq;
use sui::clock::Clock;
use sui::coin;
use sui::sui::SUI;
use sui::test_scenario::Scenario;

const RESERVE: u64 = 50_000;
const NOTE_VALUE: u64 = 1_000_000;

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
fun a_paused_pool_gives_up_its_faucet_reserve_and_keeps_its_note_balance() {
    funded!(|pool, _cfg, admin, sc, _clock| {
        pool::set_paused(admin, pool, true);
        let taken = pool::take_faucet(admin, pool, sc.ctx());
        assert_eq!(harness::burn(taken), RESERVE);
        assert_eq!(pool.faucet_balance(), 0);
        assert_eq!(pool.balance(), NOTE_VALUE);
    })
}

#[test]
fun the_note_still_withdraws_in_full_after_the_reserve_left() {
    funded!(|pool, cfg, admin, sc, clock| {
        pool::set_paused(admin, pool, true);
        harness::burn(pool::take_faucet(admin, pool, sc.ctx()));
        pool::set_paused(admin, pool, false);
        let root = pool.root();
        harness::withdraw(pool, cfg, clock, sc.ctx(), root, 21, 22, NOTE_VALUE, harness::fresh(), 0);
        assert_eq!(pool.balance(), 0);
    })
}

#[test]
fun a_second_take_returns_nothing() {
    funded!(|pool, _cfg, admin, sc, _clock| {
        pool::set_paused(admin, pool, true);
        harness::burn(pool::take_faucet(admin, pool, sc.ctx()));
        assert_eq!(harness::burn(pool::take_faucet(admin, pool, sc.ctx())), 0);
        assert_eq!(pool.balance(), NOTE_VALUE);
    })
}

#[test, expected_failure(abort_code = 41_028, location = privacy_v3::pool)]
fun a_live_pool_refuses_the_take() {
    funded!(|pool, _cfg, admin, sc, _clock| {
        harness::burn(pool::take_faucet(admin, pool, sc.ctx()));
    })
}

#[test, expected_failure(abort_code = 41_020, location = privacy_v3::pool)]
fun a_pool_past_this_code_version_refuses_the_take() {
    funded!(|pool, _cfg, admin, sc, _clock| {
        pool::set_paused(admin, pool, true);
        pool::set_version_for_testing(pool, 4);
        harness::burn(pool::take_faucet(admin, pool, sc.ctx()));
    })
}
