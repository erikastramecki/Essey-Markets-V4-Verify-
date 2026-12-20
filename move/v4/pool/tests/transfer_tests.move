#[test_only]
module essey_v4_pool::transfer_tests;

use essey_v4_pool::harness;
use essey_v4_pool::pool;
use std::unit_test::assert_eq;
use sui::event;

#[test]
fun pool_transfer_ok() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 1_000, 2, 3);
    let root = pool.root();
    harness::transfer(&mut pool, &cfg, &clock, sc.ctx(), root, 10, 11, vector[4, 5, 6, 7], 0);
    assert!(pool.is_spent(10));
    assert!(pool.is_spent(11));
    assert_eq!(pool.balance(), 1_000);
    assert_eq!(pool.next_index(), 6);
    assert_eq!(event::events_by_type<pool::NewNullifier>().length(), 2);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_003, location = essey_v4_pool::pool)]
fun pool_dup_nullifier_aborts_41003() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 1_000, 2, 3);
    let root = pool.root();
    harness::transfer(&mut pool, &cfg, &clock, sc.ctx(), root, 10, 10, vector[4, 5, 6, 7], 0);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_004, location = essey_v4_pool::pool)]
fun pool_nullifier_double_spend_aborts_41004() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 1_000, 2, 3);
    let root = pool.root();
    harness::transfer(&mut pool, &cfg, &clock, sc.ctx(), root, 10, 11, vector[4, 5, 6, 7], 0);
    let root2 = pool.root();
    harness::transfer(&mut pool, &cfg, &clock, sc.ctx(), root2, 10, 12, vector[4, 5, 6, 7], 0);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_015, location = essey_v4_pool::pool)]
fun pool_relayer_fee_aborts_41015() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 1_000, 2, 3);
    let root = pool.root();
    harness::transfer(&mut pool, &cfg, &clock, sc.ctx(), root, 10, 11, vector[4, 5, 6, 7], 1);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_010, location = essey_v4_pool::pool)]
fun pool_js_shape_aborts_41010() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 1_000, 2, 3);
    let root = pool.root();
    harness::transfer(&mut pool, &cfg, &clock, sc.ctx(), root, 10, 11, vector[4, 5], 0);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}
