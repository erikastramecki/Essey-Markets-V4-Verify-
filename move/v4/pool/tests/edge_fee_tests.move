#[test_only]
module essey_v4_pool::edge_fee_tests;

use essey_v3_config::fee_config::{Self, FeeAdminCap, FeeConfig};
use essey_v4_pool::harness;
use essey_v4_pool::pool::{Self, Pool, PoolAdminCap};
use std::unit_test::assert_eq;
use sui::sui::SUI;
use sui::test_scenario::{Self as ts, Scenario};

/// A second `FeeConfig<SUI>` with the harness commit, so only its id differs from the pinned one.
fun edge_cfg(sc: &mut Scenario): FeeConfig<SUI> {
    sc.next_tx(harness::admin());
    let cap = ts::take_from_address<FeeAdminCap>(sc, harness::admin());
    let id = fee_config::create<SUI>(&cap, harness::zero_commit(), sc.ctx());
    ts::return_to_address(harness::admin(), cap);
    sc.next_tx(harness::admin());
    sc.take_shared_by_id<FeeConfig<SUI>>(id)
}

fun set_edge(pool: &mut Pool<SUI>, admin: &PoolAdminCap, edge: &FeeConfig<SUI>) {
    pool::set_edge_fee_cfg(admin, pool, edge);
}

#[test]
fun with_no_edge_config_the_pool_takes_its_pinned_config() {
    let (mut sc, clock) = harness::start();
    let (_, pinned) = harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    assert_eq!(pool.edge_fee_cfg_id(), pinned);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 1_000, 2, 3);
    assert_eq!(pool.balance(), 1_000);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test]
fun an_edge_config_moves_deposit_and_withdraw_and_leaves_the_pinned_config_for_loans_and_sales() {
    let (mut sc, clock) = harness::start();
    let (_, pinned) = harness::boot(&mut sc);
    let edge = edge_cfg(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open_as(&mut sc, harness::relayer());
    harness::stub(&mut pool);
    set_edge(&mut pool, &admin, &edge);
    assert_eq!(pool.fee_cfg_id(), pinned);
    assert_eq!(pool.edge_fee_cfg_id(), object::id(&edge));
    harness::deposit(&mut pool, &edge, &clock, sc.ctx(), 1_000, 2, 3);
    let root = pool.root();
    harness::withdraw(&mut pool, &edge, &clock, sc.ctx(), root, 20, 21, 400, harness::fresh(), 0);
    assert_eq!(pool.balance(), 600);
    ts::return_shared(edge);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_016, location = essey_v4_pool::pool)]
fun a_deposit_with_the_pinned_config_after_an_edge_config_is_set_aborts_41016() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let edge = edge_cfg(&mut sc);
    let (mut pool, cfg, admin, _faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    set_edge(&mut pool, &admin, &edge);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 1_000, 2, 3);
    abort
}

#[test, expected_failure(abort_code = 41_016, location = essey_v4_pool::pool)]
fun a_withdraw_with_the_pinned_config_after_an_edge_config_is_set_aborts_41016() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let edge = edge_cfg(&mut sc);
    let (mut pool, cfg, admin, _faucet) = harness::open_as(&mut sc, harness::relayer());
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 1_000, 2, 3);
    set_edge(&mut pool, &admin, &edge);
    let root = pool.root();
    harness::withdraw(&mut pool, &cfg, &clock, sc.ctx(), root, 20, 21, 400, harness::fresh(), 0);
    abort
}

#[test, expected_failure(abort_code = 41_016, location = essey_v4_pool::pool)]
fun the_pinned_config_cannot_be_named_as_the_edge_config_41016() {
    let (mut sc, _clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, _faucet) = harness::open(&mut sc);
    set_edge(&mut pool, &admin, &cfg);
    abort
}

#[test]
fun a_second_edge_config_replaces_the_first() {
    let (mut sc, clock) = harness::start();
    let (_, pinned) = harness::boot(&mut sc);
    let first = edge_cfg(&mut sc);
    let second = edge_cfg(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    set_edge(&mut pool, &admin, &first);
    set_edge(&mut pool, &admin, &second);
    assert_eq!(pool.edge_fee_cfg_id(), object::id(&second));
    assert_eq!(pool.fee_cfg_id(), pinned);
    ts::return_shared(first);
    ts::return_shared(second);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}
