#[test_only]
module essey_v4_pool::solvency_tests;

use essey_v4_pool::harness::{Self, enc};
use essey_v4_pool::pool;
use std::unit_test::assert_eq;
use sui::coin;
use sui::sui::SUI;

/// FEE-CONS-01 at the pool boundary: balance delta equals public inflows minus public outflows.
/// Faucet coins sit in the faucet bucket until `faucet_grant` moves them into `balance`.
/// There is no insert fee (E-25).
#[test]
fun pool_balance_tracks_public_flows() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 1_000, 2, 3);
    pool::fund_faucet(&admin, &mut pool, coin::mint_for_testing<SUI>(500, sc.ctx()));
    pool::set_faucet_grant(&admin, &mut pool, 200);
    pool::faucet_grant<SUI>(
        &mut pool, &faucet, &cfg, vector[1], 8, 9, 1, 2, 3, harness::zero_commit(), enc(), enc(), &clock,
    );
    let root = pool.root();
    harness::withdraw(&mut pool, &cfg, &clock, sc.ctx(), root, 20, 21, 100, harness::fresh(), 0);
    let root = pool.root();
    harness::transfer(&mut pool, &cfg, &clock, sc.ctx(), root, 22, 23, vector[4, 5, 6, 7], 0);
    let inflow = 1_000 + 200;
    let outflow = 100;
    assert_eq!(pool.balance(), inflow - outflow);
    assert_eq!(pool.faucet_balance(), 300);
    assert_eq!(pool.relayer_fee(), 0);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}
