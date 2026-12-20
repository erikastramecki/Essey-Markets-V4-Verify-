#[test_only]
module essey_v4_pool::d15_fee_tests;

use essey_v3_config::domains;
use essey_v3_config::fee_config::{Self, FeeAdminCap, FeeConfigUpdated};
use essey_v4_pool::harness::{Self, enc, encs};
use essey_v4_pool::pool;
use std::unit_test::assert_eq;
use sui::bcs;
use sui::coin;
use sui::event;
use sui::poseidon::poseidon_bn254;
use sui::sui::SUI;
use sui::test_scenario::{Self as ts};

const DEPOSIT: u64 = 3_000_000_000_000_000;
const GRANT: u64 = 2_000;
const PAID: u64 = 1_000_000_000_000_000;
const COMMITMENT_BCS: u64 = 202;
const NULLIFIER_BCS: u64 = 32;

/// D §10.2 sentinels (B10): 37 bps, min 0, max 5% of DEPOSIT, committed at version 2.
fun sentinel_commit(): u256 {
    poseidon_bn254(&vector[domains::dom_fee(), 37, 0, (DEPOSIT / 20 as u256), 2, 3, 4, 5, 2])
}

fun repeat(n: u64, v: u64): vector<u64> {
    vector::tabulate!(n, |_| v)
}

/// Deposit, faucet grant, withdraw and transfer in one transaction, all under one fee commit.
/// Returns the BCS length of every PoolCommitment and NewNullifier, and the pool balance.
fun run(fee_on: bool): (vector<u64>, vector<u64>, u64) {
    let (mut sc, clock) = harness::start();
    let (zero, _) = harness::boot(&mut sc);
    let (mut pool, mut cfg, admin, faucet) = harness::open(&mut sc);
    let mut commit = zero;
    if (fee_on) {
        let cap = ts::take_from_address<FeeAdminCap>(&sc, harness::admin());
        commit = sentinel_commit();
        fee_config::update(&cap, &mut cfg, commit, 0, &clock);
        ts::return_to_address(harness::admin(), cap);
    };
    harness::stub(&mut pool);
    pool::fund_faucet(&admin, &mut pool, coin::mint_for_testing<SUI>(GRANT, sc.ctx()));
    harness::shut(pool, cfg, admin, faucet);

    let (mut pool, cfg, admin, faucet) = harness::open_as(&mut sc, harness::relayer());
    assert_eq!(pool::folded_fee_version(&cfg, commit, &clock), if (fee_on) 2 else 1);
    pool::allow_amount_for_testing(&mut pool, DEPOSIT);
    pool::deposit<SUI>(
        &mut pool, &cfg, coin::mint_for_testing<SUI>(DEPOSIT, sc.ctx()), vector[1], 2, 3, 1, 2, 3,
        commit, enc(), enc(), &clock, sc.ctx(),
    );
    pool::set_faucet_grant(&admin, &mut pool, GRANT);
    pool::faucet_grant<SUI>(
        &mut pool, &faucet, &cfg, vector[1], 8, 9, 1, 2, 3, commit, enc(), enc(), &clock,
    );
    let root = pool.root();
    pool::allow_amount_for_testing(&mut pool, PAID);
    pool::withdraw<SUI>(
        &mut pool, &cfg, vector[1], root, 20, 21, vector[4, 5, 6, 7], 1, 2, 3, commit,
        PAID, harness::fresh(), harness::relayer(), 0, encs(4), &clock, sc.ctx(),
    );
    let root = pool.root();
    pool::transfer<SUI>(
        &mut pool, &cfg, vector[1], root, 22, 23, vector[10, 11, 12, 13], 1, 2, 3, commit,
        harness::relayer(), 0, encs(4), &clock, sc.ctx(),
    );
    let commits = event::events_by_type<pool::PoolCommitment<SUI>>().map!(|e| bcs::to_bytes(&e).length());
    let nulls = event::events_by_type<pool::NewNullifier>().map!(|e| bcs::to_bytes(&e).length());
    assert_eq!(event::events_by_type<FeeConfigUpdated>().length(), 0);
    let balance = pool.balance();
    harness::shut(pool, cfg, admin, faucet);
    let effects = sc.next_tx(harness::admin());
    assert_eq!(effects.num_user_events(), commits.length() + nulls.length());
    harness::end(sc, clock);
    (commits, nulls, balance)
}

/// FEE-SHAPE-01 and the first half of FEE-CONS-01, at the fee-off commit and at a 37 bps commit.
/// Both tests assert the same constants, so the two configs have one event shape.
fun check(fee_on: bool) {
    let (commits, nulls, balance) = run(fee_on);
    assert_eq!(commits, repeat(2 + 2 + 4 + 4, COMMITMENT_BCS));
    assert_eq!(nulls, repeat(2 + 2, NULLIFIER_BCS));
    assert_eq!(balance, DEPOSIT + GRANT - PAID);
}

#[test]
fun fee_shape_01_events_and_balance_at_the_fee_off_commit() { check(false) }

#[test]
fun fee_shape_01_events_and_balance_at_the_37_bps_commit() { check(true) }
