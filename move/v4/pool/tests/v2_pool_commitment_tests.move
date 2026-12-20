#[test_only]
/// Version 2: every leaf event names its pool and coin, and inserts need a pool migrated to exactly this code.
module essey_v4_pool::v2_pool_commitment_tests;

use essey_v3_config::fee_config::{Self, FeeAdminCap, FeeConfig};
use essey_v4_pool::harness::{Self, enc, encs};
use essey_v4_pool::pool::{Self, FaucetCap, NewCommitment, Pool, PoolAdminCap, PoolCommitment};
use std::unit_test::assert_eq;
use sui::clock::Clock;
use sui::coin;
use sui::event;
use sui::sui::SUI;
use sui::test_scenario::{Self as ts, Scenario};

public struct LoanW has drop {}
public struct OTHER has drop {}

const NOTE_VALUE: u64 = 1_000_000;
const CLOSED: u8 = 2;
const LIVE: u8 = 0;

/// A stubbed LIVE pool with one note, `LoanW` allowed, three pairs reserved for `harness::room()` and a funded
/// faucet grant, all at this code's version; then the pool is set to `$version`.
macro fun at_version(
    $version: u16,
    $body: |&mut Pool<SUI>, &FeeConfig<SUI>, &PoolAdminCap, &FaucetCap, &mut Scenario, &Clock|,
) {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), NOTE_VALUE, 11, 12);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    pool::room_reserve<SUI, LoanW>(&mut pool, LoanW {}, harness::room(), 3);
    pool::fund_faucet(&admin, &mut pool, coin::mint_for_testing<SUI>(500, sc.ctx()));
    pool::set_faucet_grant(&admin, &mut pool, 200);
    pool::set_version_for_testing(&mut pool, $version);
    $body(&mut pool, &cfg, &admin, &faucet, &mut sc, &clock);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

fun grant(pool: &mut Pool<SUI>, faucet: &FaucetCap, cfg: &FeeConfig<SUI>, clock: &Clock) {
    pool::faucet_grant<SUI>(pool, faucet, cfg, vector[1], 8, 9, 1, 2, 3, harness::zero_commit(), enc(), enc(), clock);
}

fun send(pool: &mut Pool<SUI>, cfg: &FeeConfig<SUI>, clock: &Clock, sc: &mut Scenario) {
    let root = pool.root();
    harness::transfer(pool, cfg, clock, sc.ctx(), root, 21, 22, vector[4, 5, 6, 7], 0);
}

fun withdraw_note(pool: &mut Pool<SUI>, cfg: &FeeConfig<SUI>, clock: &Clock, sc: &mut Scenario) {
    let root = pool.root();
    harness::withdraw(pool, cfg, clock, sc.ctx(), root, 23, 24, NOTE_VALUE, harness::fresh(), 0);
}

fun lock_spend(pool: &mut Pool<SUI>) {
    let root = pool.root();
    pool::room_lock_spend<SUI, LoanW>(pool, LoanW {}, harness::room(), root, 31, 32, 33, 34, enc(), enc());
}

fun spend(pool: &mut Pool<SUI>) {
    let root = pool.root();
    pool::room_spend<SUI, LoanW>(pool, LoanW {}, root, 41, 42, vector[43, 44], encs(2));
}

fun apply(pool: &mut Pool<SUI>) {
    let root = pool.root();
    pool::room_apply<SUI, LoanW>(pool, LoanW {}, root, vector[51, 52], vector[53, 54, 55, 56], encs(4));
}

fun insert(pool: &mut Pool<SUI>) {
    pool::room_insert<SUI, LoanW>(pool, LoanW {}, harness::room(), vector[61, 62], encs(2), 1);
}

fun heartbeat(pool: &mut Pool<SUI>) {
    pool::room_heartbeat<SUI, LoanW>(pool, LoanW {}, harness::room(), vector[63, 64], encs(2));
}

fun assert_all_from<T>(es: &vector<PoolCommitment<T>>, from: u64, pool: ID) {
    let mut i = from;
    while (i < es.length()) {
        assert_eq!(pool::commitment_pool(&es[i]), pool);
        i = i + 1;
    };
}

#[test]
fun every_insert_entry_point_tags_each_leaf_with_its_pool() {
    at_version!(2, |pool, cfg, _admin, faucet, sc, clock| {
        grant(pool, faucet, cfg, clock);
        send(pool, cfg, clock, sc);
        withdraw_note(pool, cfg, clock, sc);
        lock_spend(pool);
        spend(pool);
        apply(pool);
        insert(pool);
        heartbeat(pool);
        let es = event::events_by_type<PoolCommitment<SUI>>();
        assert_eq!(es.length(), 2 + 2 + 4 + 4 + 2 + 2 + 4 + 2 + 2);
        assert_eq!(es.length(), pool.next_index());
        assert_all_from(&es, 0, object::id(pool));
        let mut i = 0;
        while (i < es.length()) {
            let (index, _, _) = pool::commitment_parts(&es[i]);
            assert_eq!(index, i);
            i = i + 1;
        };
        assert_eq!(event::events_by_type<NewCommitment>().length(), 0);
    })
}

/// A loan action's shape: two pools in one transaction, of two coins and then of one coin.
#[test]
fun two_pools_in_one_transaction_each_tag_their_own_leaves() {
    let (mut sc, clock) = harness::start();
    let (commit, _) = harness::boot(&mut sc);
    let fee_cap = ts::take_from_address<FeeAdminCap>(&sc, harness::admin());
    fee_config::create<OTHER>(&fee_cap, commit, sc.ctx());
    ts::return_to_address(harness::admin(), fee_cap);
    let (pool_s, cfg_s, admin, faucet) = harness::open(&mut sc);
    pool::new_for_testing<SUI>(&admin, &cfg_s, 0, 9, sc.ctx());
    harness::shut(pool_s, cfg_s, admin, faucet);
    sc.next_tx(harness::admin());
    let cfg_o = sc.take_shared<FeeConfig<OTHER>>();
    let admin = ts::take_from_address<PoolAdminCap>(&sc, harness::admin());
    pool::new_for_testing<OTHER>(&admin, &cfg_o, 0, 9, sc.ctx());
    ts::return_to_address(harness::admin(), admin);
    ts::return_shared(cfg_o);

    sc.next_tx(harness::admin());
    let mut a = sc.take_shared<Pool<SUI>>();
    let mut b = sc.take_shared<Pool<SUI>>();
    let mut o = sc.take_shared<Pool<OTHER>>();
    let cfg_s = sc.take_shared<FeeConfig<SUI>>();
    let cfg_o = sc.take_shared<FeeConfig<OTHER>>();
    let admin = ts::take_from_address<PoolAdminCap>(&sc, harness::admin());
    pool::allow_room<SUI, LoanW>(&admin, &mut a);
    pool::allow_room<OTHER, LoanW>(&admin, &mut o);
    pool::allow_room<SUI, LoanW>(&admin, &mut b);
    harness::stub(&mut a);
    harness::stub(&mut b);
    pool::enable_stub_for_testing(&mut o);
    let (id_a, id_b, id_o) = (object::id(&a), object::id(&b), object::id(&o));
    assert!(id_a != id_b);

    harness::deposit(&mut a, &cfg_s, &clock, sc.ctx(), NOTE_VALUE, 1, 2);
    let (root_o, root_a) = (o.root(), a.root());
    pool::room_apply<OTHER, LoanW>(&mut o, LoanW {}, root_o, vector[71, 72], vector[3, 4, 5, 6], encs(4));
    pool::room_apply<SUI, LoanW>(&mut a, LoanW {}, root_a, vector[73, 74], vector[7, 8, 9, 10], encs(4));
    harness::deposit(&mut b, &cfg_s, &clock, sc.ctx(), NOTE_VALUE, 11, 12);

    let sui_es = event::events_by_type<PoolCommitment<SUI>>();
    let other_es = event::events_by_type<PoolCommitment<OTHER>>();
    assert_eq!(sui_es.length(), 2 + 4 + 2);
    assert_eq!(other_es.length(), 4);
    assert_all_from(&other_es, 0, id_o);
    assert_eq!(pool::commitment_pool(&sui_es[0]), id_a);
    assert_eq!(pool::commitment_pool(&sui_es[1]), id_a);
    assert_eq!(pool::commitment_pool(&sui_es[5]), id_a);
    assert_eq!(pool::commitment_pool(&sui_es[6]), id_b);
    assert_all_from(&sui_es, 6, id_b);
    let (index_o, leaf_o, _) = pool::commitment_parts(&other_es[3]);
    assert_eq!(index_o, 3);
    assert_eq!(leaf_o, 6);
    let (index_b, leaf_b, _) = pool::commitment_parts(&sui_es[6]);
    assert_eq!(index_b, 0);
    assert_eq!(leaf_b, 11);
    assert_eq!(event::events_by_type<NewCommitment>().length(), 0);

    ts::return_shared(a);
    ts::return_shared(b);
    ts::return_shared(o);
    ts::return_shared(cfg_s);
    ts::return_shared(cfg_o);
    ts::return_to_address(harness::admin(), admin);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun an_unmigrated_pool_refuses_a_deposit() {
    at_version!(1, |pool, cfg, _admin, _faucet, sc, clock| harness::deposit(pool, cfg, clock, sc.ctx(), NOTE_VALUE, 13, 14))
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun an_unmigrated_pool_refuses_a_faucet_grant() {
    at_version!(1, |pool, cfg, _admin, faucet, _sc, clock| grant(pool, faucet, cfg, clock))
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun an_unmigrated_pool_refuses_a_transfer() {
    at_version!(1, |pool, cfg, _admin, _faucet, sc, clock| send(pool, cfg, clock, sc))
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun an_unmigrated_pool_refuses_a_withdraw() {
    at_version!(1, |pool, cfg, _admin, _faucet, sc, clock| withdraw_note(pool, cfg, clock, sc))
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun an_unmigrated_pool_refuses_a_lock_spend() {
    at_version!(1, |pool, _cfg, _admin, _faucet, _sc, _clock| lock_spend(pool))
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun an_unmigrated_pool_refuses_room_spend() {
    at_version!(1, |pool, _cfg, _admin, _faucet, _sc, _clock| spend(pool))
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun an_unmigrated_pool_refuses_room_apply() {
    at_version!(1, |pool, _cfg, _admin, _faucet, _sc, _clock| apply(pool))
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun an_unmigrated_pool_refuses_room_insert() {
    at_version!(1, |pool, _cfg, _admin, _faucet, _sc, _clock| insert(pool))
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun an_unmigrated_pool_refuses_a_heartbeat() {
    at_version!(1, |pool, _cfg, _admin, _faucet, _sc, _clock| heartbeat(pool))
}

/// Steps 2, 3 and 8 of the upgrade order run through this code on a version-1 pool: close, take, reopen.
#[test]
fun an_unmigrated_pool_takes_every_call_that_inserts_nothing() {
    at_version!(1, |pool, _cfg, admin, _faucet, sc, _clock| {
        pool::set_mode(admin, pool, CLOSED);
        assert_eq!(harness::burn(pool::take_faucet(admin, pool, sc.ctx())), 500);
        pool::set_mode(admin, pool, LIVE);
        pool::fund_faucet(admin, pool, coin::mint_for_testing<SUI>(300, sc.ctx()));
        pool::set_faucet_grant(admin, pool, 100);
        pool::allow_room<SUI, OTHER>(admin, pool);
        pool::deny_room<SUI, OTHER>(admin, pool);
        pool::room_release<SUI, LoanW>(pool, LoanW {}, harness::room(), 1);
        pool::room_reserve<SUI, LoanW>(pool, LoanW {}, harness::room(), 1);
        pool::room_pay_relayer<SUI, LoanW>(pool, LoanW {}, 0, sc.ctx());
        assert_eq!(pool.version(), 1);
        assert_eq!(pool.faucet_balance(), 300);
        assert_eq!(pool.faucet_grant_value(), 100);
        assert_eq!(pool.reserved_pairs(), 3);
        assert_eq!(pool.next_index(), 2);
    })
}

#[test]
fun an_unmigrated_pool_still_rolls_its_tree() {
    at_version!(1, |pool, _cfg, _admin, _faucet, _sc, _clock| {
        pool::set_next_index_for_testing(pool, pool::cap_leaves() - 2);
        pool::roll_tree(pool);
        assert_eq!(pool.tree_no(), 1);
        assert_eq!(pool.version(), 1);
    })
}

#[test]
fun migrate_then_every_insert_runs_and_is_tagged() {
    at_version!(1, |pool, cfg, admin, faucet, sc, clock| {
        pool::migrate(admin, pool);
        assert_eq!(pool.version(), 2);
        harness::deposit(pool, cfg, clock, sc.ctx(), NOTE_VALUE, 13, 14);
        grant(pool, faucet, cfg, clock);
        send(pool, cfg, clock, sc);
        withdraw_note(pool, cfg, clock, sc);
        lock_spend(pool);
        spend(pool);
        apply(pool);
        insert(pool);
        heartbeat(pool);
        let es = event::events_by_type<PoolCommitment<SUI>>();
        assert_eq!(es.length(), pool.next_index());
        assert_all_from(&es, 0, object::id(pool));
    })
}
