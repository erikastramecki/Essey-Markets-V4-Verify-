#[test_only]
module essey_v4_pool::heartbeat_reserve_tests;

use essey_v4_pool::harness;
use essey_v4_pool::pool::{Self, Pool};
use std::unit_test::assert_eq;
use sui::sui::SUI;

public struct LoanW has drop {}
public struct Outsider has drop {}

const OTHER_PAIRS: u64 = 4;

fun loan(): ID { harness::room() }

fun free(pool: &Pool<SUI>): u64 { pool::cap_leaves() - pool.next_index() - 2 * pool.reserved_pairs() }

/// The loan holds its one exit pair, another room holds 4, and `leaves` are free.
fun fill(pool: &mut Pool<SUI>, leaves: u64) {
    pool::room_reserve<SUI, LoanW>(pool, LoanW {}, loan(), 1);
    pool::room_reserve<SUI, LoanW>(pool, LoanW {}, object::id_from_address(@0xB0B), OTHER_PAIRS);
    pool::set_next_index_for_testing(pool, pool::cap_leaves() - 2 * (1 + OTHER_PAIRS) - leaves);
    assert_eq!(free(pool), leaves);
}

fun heartbeat(pool: &mut Pool<SUI>) {
    pool::room_heartbeat<SUI, LoanW>(pool, LoanW {}, loan(), vector[5, 6], harness::encs(2));
}

/// The five ways to insert the loan's pair and end holding one, from the public room calls.
fun order(pool: &mut Pool<SUI>, o: u8) {
    let room = loan();
    let pair = vector[5, 6];
    if (o == 0) {
        pool::room_insert<SUI, LoanW>(pool, LoanW {}, room, pair, harness::encs(2), 1);
        pool::room_reserve<SUI, LoanW>(pool, LoanW {}, room, 1);
    } else if (o == 1) {
        pool::room_release<SUI, LoanW>(pool, LoanW {}, room, 1);
        pool::room_insert<SUI, LoanW>(pool, LoanW {}, room, pair, harness::encs(2), 0);
        pool::room_reserve<SUI, LoanW>(pool, LoanW {}, room, 1);
    } else if (o == 2) {
        pool::room_release<SUI, LoanW>(pool, LoanW {}, room, 1);
        pool::room_reserve<SUI, LoanW>(pool, LoanW {}, room, 1);
        pool::room_insert<SUI, LoanW>(pool, LoanW {}, room, pair, harness::encs(2), 0);
    } else if (o == 3) {
        pool::room_insert<SUI, LoanW>(pool, LoanW {}, room, pair, harness::encs(2), 0);
    } else {
        pool::room_reserve<SUI, LoanW>(pool, LoanW {}, room, 1);
        pool::room_insert<SUI, LoanW>(pool, LoanW {}, room, pair, harness::encs(2), 1);
    };
}

fun order_at(leaves: u64, o: u8) {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    fill(&mut pool, leaves);
    let reserved = pool.reserved_pairs();
    order(&mut pool, o);
    assert_eq!(pool.room_reserved(loan()), 1);
    assert!(pool.reserved_pairs() == reserved && free(&pool) == leaves - 2);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

fun deposit_at(leaves: u64, with_heartbeat: bool) {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    fill(&mut pool, leaves);
    if (with_heartbeat) heartbeat(&mut pool);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 10, 2, 3);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

fun heartbeats_at(leaves: u64, n: u64) {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    fill(&mut pool, leaves);
    let reserved = pool.reserved_pairs();
    n.do!(|_| heartbeat(&mut pool));
    assert_eq!(pool.room_reserved(loan()), 1);
    assert_eq!(pool.reserved_pairs(), reserved);
    assert_eq!(free(&pool), leaves - 2 * n);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test]
fun the_reserve_is_64_leaves() { assert_eq!(pool::heartbeat_reserve(), 64) }

// (i) New business needs its pair plus the reserve; a heartbeat needs its pair only.

#[test]
fun a_deposit_with_the_reserve_and_one_pair_free_passes() { deposit_at(66, false) }

#[test, expected_failure(abort_code = 41_007, location = essey_v4_pool::pool)]
fun a_deposit_at_the_reserve_plus_one_free_aborts_41007() { deposit_at(65, false) }

#[test]
fun a_heartbeat_at_the_reserve_plus_one_free_passes_and_keeps_one_pair() { heartbeats_at(65, 1) }

#[test, expected_failure(abort_code = 41_007, location = essey_v4_pool::pool)]
fun a_deposit_after_a_heartbeat_ate_into_the_reserve_aborts_41007() { deposit_at(66, true) }

// (ii) Heartbeats drain the reserve, then abort.

#[test]
fun thirty_two_r1_heartbeats_drain_the_reserve_to_zero_and_the_loan_keeps_one_pair() { heartbeats_at(64, 32) }

#[test, expected_failure(abort_code = 41_007, location = essey_v4_pool::pool)]
fun the_thirty_third_r1_heartbeat_on_a_drained_reserve_aborts_41007() { heartbeats_at(64, 33) }

#[test]
fun the_exit_pair_still_leaves_after_the_reserve_is_drained() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    fill(&mut pool, 64);
    32u64.do!(|_| heartbeat(&mut pool));
    assert_eq!(free(&pool), 0);
    pool::room_insert<SUI, LoanW>(&mut pool, LoanW {}, loan(), vector[7, 8], harness::encs(2), 1);
    assert_eq!(pool.room_reserved(loan()), 0);
    assert_eq!(pool.reserved_pairs(), OTHER_PAIRS);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_009, location = essey_v4_pool::pool)]
fun a_heartbeat_for_a_room_with_no_pair_aborts_41009() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    pool::room_heartbeat<SUI, LoanW>(&mut pool, LoanW {}, loan(), vector[5, 6], harness::encs(2));
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

/// No pair held and no leaf free: the reservation check runs first.
#[test, expected_failure(abort_code = 41_009, location = essey_v4_pool::pool)]
fun a_heartbeat_for_a_room_with_no_pair_on_a_full_pool_aborts_41009() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    fill(&mut pool, 0);
    let room = object::id_from_address(@0xC0FFEE);
    pool::room_heartbeat<SUI, LoanW>(&mut pool, LoanW {}, room, vector[5, 6], harness::encs(2));
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test]
fun a_heartbeat_for_a_room_holding_three_pairs_leaves_it_holding_three() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    fill(&mut pool, 72);
    pool::room_reserve<SUI, LoanW>(&mut pool, LoanW {}, loan(), 2);
    let reserved = pool.reserved_pairs();
    heartbeat(&mut pool);
    assert_eq!(pool.room_reserved(loan()), 3);
    assert_eq!(pool.reserved_pairs(), reserved);
    assert_eq!(free(&pool), 66);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_008, location = essey_v4_pool::pool)]
fun a_heartbeat_under_a_witness_the_pool_did_not_allow_aborts_41008() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    fill(&mut pool, 40);
    pool::room_heartbeat<SUI, Outsider>(&mut pool, Outsider {}, loan(), vector[5, 6], harness::encs(2));
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_017, location = essey_v4_pool::pool)]
fun a_heartbeat_with_a_short_ciphertext_aborts_41017() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    fill(&mut pool, 40);
    pool::room_heartbeat<SUI, LoanW>(&mut pool, LoanW {}, loan(), vector[5, 6], vector[harness::enc(), b"x"]);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_010, location = essey_v4_pool::pool)]
fun a_heartbeat_of_two_pairs_aborts_41010() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    fill(&mut pool, 40);
    pool::room_heartbeat<SUI, LoanW>(&mut pool, LoanW {}, loan(), vector[5, 6, 7, 8], harness::encs(4));
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

// (iii) The five orders of the public room calls: each passes with the reserve and one pair free;
// the three that reserve from free leaves (new business) abort 41_007 one leaf under it. One scenario per test: a reused pool id keeps its table.

#[test]
fun order_insert_from_the_reservation_then_reserve_passes_with_the_reserve_and_one_pair_free() { order_at(66, 0) }

#[test]
fun order_release_insert_reserve_passes_with_the_reserve_and_one_pair_free() { order_at(66, 1) }

#[test]
fun order_release_reserve_insert_passes_with_the_reserve_and_one_pair_free() { order_at(66, 2) }

#[test]
fun order_insert_from_free_keeping_the_reservation_passes_with_the_reserve_and_one_pair_free() { order_at(66, 3) }

#[test]
fun order_reserve_then_insert_from_the_reservation_passes_with_the_reserve_and_one_pair_free() { order_at(66, 4) }

#[test, expected_failure(abort_code = 41_007, location = essey_v4_pool::pool)]
fun order_insert_from_the_reservation_then_reserve_aborts_41007_under_the_reserve() { order_at(65, 0) }

#[test, expected_failure(abort_code = 41_007, location = essey_v4_pool::pool)]
fun order_release_insert_reserve_aborts_41007_under_the_reserve() { order_at(65, 1) }

/// Orders 2 and 3 end in a settlement insert from free leaves (`room_insert`, not new business), so
/// they need only their own pair: they pass under the reserve and abort below 2 free.
#[test]
fun order_release_reserve_insert_passes_under_the_reserve_as_a_settlement() { order_at(65, 2) }

#[test, expected_failure(abort_code = 41_007, location = essey_v4_pool::pool)]
fun order_release_reserve_insert_aborts_41007_below_its_own_pair() { order_at(1, 2) }

#[test]
fun order_insert_from_free_keeping_the_reservation_passes_under_the_reserve_as_a_settlement() { order_at(65, 3) }

#[test, expected_failure(abort_code = 41_007, location = essey_v4_pool::pool)]
fun order_insert_from_free_keeping_the_reservation_aborts_41007_below_its_own_pair() { order_at(1, 3) }

#[test, expected_failure(abort_code = 41_007, location = essey_v4_pool::pool)]
fun order_reserve_then_insert_from_the_reservation_aborts_41007_under_the_reserve() { order_at(65, 4) }

// 0061:10 holds only new business to the reserve: a user's exit needs just its own leaves.

fun spend_at(leaves: u64, kind: u8) {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 100, 2, 3);
    fill(&mut pool, leaves);
    let root = pool.root();
    if (kind == 0) {
        harness::withdraw(&mut pool, &cfg, &clock, sc.ctx(), root, 20, 21, 10, harness::fresh(), 0);
    } else if (kind == 1) {
        harness::transfer(&mut pool, &cfg, &clock, sc.ctx(), root, 20, 21, vector[4, 5, 6, 7], 0);
    } else if (kind == 2) {
        harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 10, 8, 9);
    } else if (kind == 4) {
        pool::fund_faucet(&admin, &mut pool, sui::coin::mint_for_testing<SUI>(50, sc.ctx()));
        pool::set_faucet_grant(&admin, &mut pool, 20);
        pool::faucet_grant<SUI>(
            &mut pool, &faucet, &cfg, vector[1], 8, 9, 1, 2, 3, harness::zero_commit(), harness::enc(),
            harness::enc(), &clock,
        );
    } else if (kind == 5) {
        pool::room_spend<SUI, LoanW>(&mut pool, LoanW {}, root, 20, 21, vector[8, 9, 10, 11], harness::encs(4));
    } else {
        pool::room_lock_spend<SUI, LoanW>(&mut pool, LoanW {}, loan(), root, 20, 21, 8, 9, harness::enc(), harness::enc());
    };
    assert_eq!(free(&pool), leaves - 4);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test]
fun a_withdraw_with_only_its_own_four_leaves_free_passes() { spend_at(4, 0) }

// 0070:11 (0078-1): a transfer is new business, held to the reserve; a withdraw stays an exit.

#[test, expected_failure(abort_code = 41_007, location = essey_v4_pool::pool)]
fun a_transfer_where_a_withdraw_still_passes_aborts_41007() { spend_at(4, 1) }

#[test, expected_failure(abort_code = 41_007, location = essey_v4_pool::pool)]
fun a_transfer_one_leaf_into_the_reserve_aborts_41007() { spend_at(67, 1) }

#[test]
fun a_transfer_with_the_reserve_and_its_four_leaves_free_passes() { spend_at(68, 1) }

#[test]
fun a_withdraw_one_leaf_into_the_reserve_passes_as_an_exit() { spend_at(67, 0) }

#[test, expected_failure(abort_code = 41_007, location = essey_v4_pool::pool)]
fun a_withdraw_without_its_own_four_leaves_free_aborts_41007() { spend_at(2, 0) }

#[test, expected_failure(abort_code = 41_007, location = essey_v4_pool::pool)]
fun a_deposit_where_a_withdraw_still_passes_aborts_41007() { spend_at(4, 2) }

#[test, expected_failure(abort_code = 41_007, location = essey_v4_pool::pool)]
fun a_loan_open_lock_where_a_withdraw_still_passes_aborts_41007() { spend_at(4, 3) }

#[test]
fun a_loan_open_lock_with_the_reserve_and_its_four_leaves_free_passes() { spend_at(68, 3) }

#[test, expected_failure(abort_code = 41_007, location = essey_v4_pool::pool)]
fun a_faucet_grant_where_a_withdraw_still_passes_aborts_41007() { spend_at(4, 4) }

/// A repay's four leaves (lender note, change, fee, pad): a settlement, not new business.
#[test]
fun a_room_spend_with_only_its_own_four_leaves_free_passes() { spend_at(4, 5) }

#[test, expected_failure(abort_code = 41_007, location = essey_v4_pool::pool)]
fun a_room_spend_without_its_own_four_leaves_free_aborts_41007() { spend_at(3, 5) }

#[test]
fun an_exit_through_the_reserved_pair_needs_no_free_leaf() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    fill(&mut pool, 0);
    pool::room_insert<SUI, LoanW>(&mut pool, LoanW {}, loan(), vector[7, 8], harness::encs(2), 1);
    assert_eq!(free(&pool), 0);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

/// A settlement insert beyond the reservation (B13-P3b's two-pair modes) is not new business.
#[test]
fun a_settlement_insert_of_two_pairs_from_one_reserved_needs_only_its_extra_pair() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    fill(&mut pool, 2);
    pool::room_insert<SUI, LoanW>(&mut pool, LoanW {}, loan(), vector[5, 6, 7, 8], harness::encs(4), 1);
    assert_eq!(free(&pool), 0);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

/// `request.move:68` opens a request with a zero-pair reservation: still new business.
#[test, expected_failure(abort_code = 41_007, location = essey_v4_pool::pool)]
fun a_zero_pair_reservation_inside_the_reserve_aborts_41007() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    fill(&mut pool, 31);
    pool::room_reserve<SUI, LoanW>(&mut pool, LoanW {}, object::id_from_address(@0xC0FFEE), 0);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_007, location = essey_v4_pool::pool)]
fun a_reservation_for_new_business_inside_the_reserve_aborts_41007() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    fill(&mut pool, 33);
    pool::room_reserve<SUI, LoanW>(&mut pool, LoanW {}, object::id_from_address(@0xC0FFEE), 1);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}
