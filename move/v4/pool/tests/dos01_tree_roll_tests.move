#[test_only]
/// DOS-01: a pool whose active tree is full for new business rolls to a fresh tree; older roots stay spendable.
module essey_v4_pool::dos01_tree_roll_tests;

use essey_v4_pool::harness::{Self, enc};
use essey_v4_pool::pool::{Self, Pool, PoolCommitment, TreeRolled};
use std::unit_test::assert_eq;
use sui::event;
use sui::sui::SUI;

public struct LoanW has drop {}

/// One pair reserved, so `cap - 34` leaves the active tree two leaves short for new business.
fun fill(pool: &mut Pool<SUI>) {
    pool::set_next_index_for_testing(pool, pool::cap_leaves() - 34);
}

fun last_indices(): (u64, u64) {
    let es = event::events_by_type<PoolCommitment<SUI>>();
    let n = es.length();
    let (a, _, _) = pool::commitment_parts(&es[n - 2]);
    let (b, _, _) = pool::commitment_parts(&es[n - 1]);
    (a, b)
}

macro fun locked($body: |&mut Pool<SUI>|) {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    let root = pool.root();
    pool::room_lock_spend<SUI, LoanW>(&mut pool, LoanW {}, harness::room(), root, 1, 2, 3, 4, enc(), enc());
    $body(&mut pool);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_021, location = essey_v4_pool::pool)]
fun a_tree_with_room_for_new_business_cannot_roll() {
    locked!(|pool| {
        pool::set_next_index_for_testing(pool, pool::cap_leaves() - (pool::heartbeat_reserve() + 4));
        pool::roll_tree(pool);
    })
}

#[test]
fun a_full_tree_rolls_and_its_roots_still_spend() {
    locked!(|pool| {
        let tree0_root = pool.root();
        fill(pool);
        pool::roll_tree(pool);
        assert_eq!(pool.tree_no(), 1);
        assert_eq!(pool.next_index(), 0);
        assert!(pool.root() != tree0_root);
        let rolled = event::events_by_type<TreeRolled>();
        assert_eq!(pool::rolled_tree(&rolled[rolled.length() - 1]), 1);
        pool::room_spend<SUI, LoanW>(pool, LoanW {}, tree0_root, 7, 8, vector[9, 10], harness::encs(2));
        let (a, b) = last_indices();
        assert_eq!(a, 1 << 32);
        assert_eq!(b, (1 << 32) + 1);
        assert_eq!(pool.next_index(), 2);
        assert!(pool.is_known_root(tree0_root));
        let root = pool.root();
        pool::room_lock_spend<SUI, LoanW>(pool, LoanW {}, harness::room(), root, 15, 16, 17, 18, enc(), enc());
        assert_eq!(pool.next_index(), 4);
    })
}

#[test]
fun a_second_roll_keeps_the_rolled_trees_roots() {
    locked!(|pool| {
        fill(pool);
        pool::roll_tree(pool);
        let root = pool.root();
        pool::room_spend<SUI, LoanW>(pool, LoanW {}, root, 7, 8, vector[9, 10], harness::encs(2));
        let tree1_root = pool.root();
        fill(pool);
        pool::roll_tree(pool);
        assert_eq!(pool.tree_no(), 2);
        assert!(pool.is_known_root(tree1_root));
        pool::room_spend<SUI, LoanW>(pool, LoanW {}, tree1_root, 11, 12, vector[13, 14], harness::encs(2));
        let (a, _) = last_indices();
        assert_eq!(a, 2 << 32);
    })
}

#[test]
fun a_tree_0_root_made_by_older_code_after_a_roll_still_spends() {
    locked!(|pool| {
        fill(pool);
        pool::roll_tree(pool);
        pool::insert_into_tree_0_for_testing(pool, 21, 22);
        let late = pool::tree_0_root_for_testing(pool);
        pool::room_spend<SUI, LoanW>(pool, LoanW {}, late, 7, 8, vector[9, 10], harness::encs(2));
    })
}

#[test, expected_failure(abort_code = 41_002, location = essey_v4_pool::pool)]
fun an_unknown_root_is_still_refused_after_two_rolls() {
    locked!(|pool| {
        fill(pool);
        pool::roll_tree(pool);
        fill(pool);
        pool::roll_tree(pool);
        pool::room_spend<SUI, LoanW>(pool, LoanW {}, 12345, 7, 8, vector[9, 10], harness::encs(2));
    })
}
