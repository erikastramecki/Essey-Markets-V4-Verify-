#[test_only]
module privacy_v3::withdraw_tests;

use privacy_v3::harness;
use std::unit_test::assert_eq;
use sui::coin::Coin;
use sui::sui::SUI;
use sui::test_scenario::{Self as ts};

#[test]
fun pool_withdraw_to_fresh() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open_as(&mut sc, harness::relayer());
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 1_000, 2, 3);
    let root = pool.root();
    harness::withdraw(&mut pool, &cfg, &clock, sc.ctx(), root, 20, 21, 400, harness::fresh(), 0);
    assert!(pool.is_spent(20));
    assert_eq!(pool.balance(), 600);
    harness::shut(pool, cfg, admin, faucet);
    sc.next_tx(harness::fresh());
    let coin = sc.take_from_sender<Coin<SUI>>();
    assert_eq!(harness::burn(coin), 400);
    assert!(!ts::has_most_recent_for_address<Coin<SUI>>(harness::relayer()));
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_002, location = privacy_v3::pool)]
fun pool_unknown_root_aborts_41002() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 1_000, 2, 3);
    harness::withdraw(&mut pool, &cfg, &clock, sc.ctx(), 99, 20, 21, 400, harness::fresh(), 0);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_012, location = privacy_v3::pool)]
fun pool_withdraw_over_balance_aborts_41012() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 1_000, 2, 3);
    let root = pool.root();
    harness::withdraw(&mut pool, &cfg, &clock, sc.ctx(), root, 20, 21, 1_001, harness::fresh(), 0);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test]
fun pool_root_history_ring_forgets_the_oldest() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    let root0 = pool.root();
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 10, 2, 3);
    let root1 = pool.root();
    let mut i = 1u64;
    while (i < 30) {
        harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 10, (i as u256) + 20, (i as u256) + 50);
        i = i + 1;
    };
    assert!(!pool.is_known_root(root0));
    assert!(pool.is_known_root(root1));
    assert!(pool.is_known_root(pool.root()));
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 10, 80, 81);
    assert!(!pool.is_known_root(root1));
    assert_eq!(pool.balance(), 310);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}
