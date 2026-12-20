#[test_only]
module essey_v4_pool::c9_room_conformance_tests;

use essey_v3_config::keys;
use essey_v4_pool::harness::{Self, enc};
use essey_v4_pool::pool::{Self, Pool};
use std::unit_test::assert_eq;
use sui::coin::Coin;
use sui::event;
use sui::sui::SUI;
use sui::test_scenario as ts;

public struct SaleW has drop {}

const FEE: u64 = 7;

fun other_room(): ID { keys::id_of_key(43) }

fun lock(pool: &mut Pool<SUI>, room: ID, n0: u256) {
    let root = pool.root();
    pool::room_lock_spend<SUI, SaleW>(
        pool, SaleW {}, room, root, n0, n0 + 1, n0 + 2, n0 + 3, enc(), enc(),
    );
}

fun insert_reserved_pair(pool: &mut Pool<SUI>, room: ID, left: u256) {
    pool::room_insert<SUI, SaleW>(
        pool, SaleW {}, room, vector[left, left + 1], harness::encs(2), 1,
    );
}

/// C 5 `lock_spend`: change and fee go in as ONE pair, and the lock itself is not a tree leaf.
#[test]
fun c9_lock_spend_inserts_change_then_fee_as_one_pair() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, SaleW>(&admin, &mut pool);
    let root = pool.root();
    pool::room_lock_spend<SUI, SaleW>(
        &mut pool, SaleW {}, harness::room(), root, 11, 12, 13, 14, enc(), enc(),
    );
    let ev = event::events_by_type<pool::PoolCommitment<SUI>>();
    assert_eq!(ev.length(), 2);
    let (i0, change, _) = pool::commitment_parts(&ev[0]);
    let (i1, fee_note, _) = pool::commitment_parts(&ev[1]);
    assert_eq!(i0, 0);
    assert_eq!(change, 13);
    assert_eq!(i1, 1);
    assert_eq!(fee_note, 14);
    assert_eq!(pool.next_index(), 2);
    let spent = event::events_by_type<pool::NewNullifier>();
    assert_eq!(spent.length(), 2);
    assert_eq!(pool::nullifier_of(&spent[0]), 11);
    assert_eq!(pool::nullifier_of(&spent[1]), 12);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

/// C 5 `room_rewrite`: commitments enter the tree with no public balance movement.
#[test]
fun c9_insert_moves_no_balance() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, SaleW>(&admin, &mut pool);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 1_000, 2, 3);
    pool::room_reserve<SUI, SaleW>(&mut pool, SaleW {}, harness::room(), 1);
    insert_reserved_pair(&mut pool, harness::room(), 5);
    assert_eq!(pool.balance(), 1_000);
    assert_eq!(pool.next_index(), 4);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

/// C 5 `room_rewrite`: "zero-leaf allowed for padding".
#[test]
fun c9_insert_accepts_a_zero_leaf_as_padding() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, SaleW>(&admin, &mut pool);
    let room = harness::room();
    pool::room_reserve<SUI, SaleW>(&mut pool, SaleW {}, room, 1);
    pool::room_insert<SUI, SaleW>(&mut pool, SaleW {}, room, vector[5, 0], harness::encs(2), 1);
    let ev = event::events_by_type<pool::PoolCommitment<SUI>>();
    let (index, padding, _) = pool::commitment_parts(&ev[1]);
    assert_eq!(index, 1);
    assert_eq!(padding, 0);
    assert_eq!(pool.room_reserved(room), 0);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

/// C 5 `room_rewrite`: it consumes reservations "held by R", so not more than R holds.
#[test, expected_failure(abort_code = 41_009, location = essey_v4_pool::pool)]
fun c9_insert_beyond_the_rooms_reservation_aborts_41009() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, SaleW>(&admin, &mut pool);
    let room = harness::room();
    pool::room_reserve<SUI, SaleW>(&mut pool, SaleW {}, room, 1);
    pool::room_insert<SUI, SaleW>(
        &mut pool, SaleW {}, room, vector[5, 6, 7, 8], harness::encs(4), 2,
    );
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

/// C 5 `room_rewrite`: one room cannot consume a pair another room reserved.
#[test, expected_failure(abort_code = 41_009, location = essey_v4_pool::pool)]
fun c9_insert_cannot_consume_another_rooms_reservation() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, SaleW>(&admin, &mut pool);
    pool::room_reserve<SUI, SaleW>(&mut pool, SaleW {}, harness::room(), 1);
    insert_reserved_pair(&mut pool, other_room(), 5);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

/// What a reservation is for: the reserved pair still fits when the tree has no other room left.
#[test]
fun c9_reserved_pair_inserts_into_an_otherwise_full_tree() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, SaleW>(&admin, &mut pool);
    pool::set_next_index_for_testing(&mut pool, pool::cap_leaves() - 2 - pool::heartbeat_reserve());
    pool::room_reserve<SUI, SaleW>(&mut pool, SaleW {}, harness::room(), 1);
    insert_reserved_pair(&mut pool, harness::room(), 5);
    assert_eq!(pool.next_index(), pool::cap_leaves() - pool::heartbeat_reserve());
    assert_eq!(pool.reserved_pairs(), 0);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

/// C 5 `room_release`: the released pair goes back to the pool, so another caller can use it.
#[test]
fun c9_release_returns_the_pair_to_the_pool() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, SaleW>(&admin, &mut pool);
    pool::set_next_index_for_testing(&mut pool, pool::cap_leaves() - 2 - pool::heartbeat_reserve());
    pool::room_reserve<SUI, SaleW>(&mut pool, SaleW {}, harness::room(), 1);
    pool::room_release<SUI, SaleW>(&mut pool, SaleW {}, harness::room(), 1);
    assert_eq!(pool.reserved_pairs(), 0);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 10, 2, 3);
    assert_eq!(pool.next_index(), pool::cap_leaves() - pool::heartbeat_reserve());
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

/// C 5 reservation rule (MM-12): n bids hold n+1 pairs; settlement uses 1 and n reclaims use n.
#[test]
fun c9_three_bids_reserve_four_pairs_and_settle_plus_reclaims_use_them() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, SaleW>(&admin, &mut pool);
    let room = harness::room();
    lock(&mut pool, room, 10);
    pool::room_reserve<SUI, SaleW>(&mut pool, SaleW {}, room, 1);
    assert_eq!(pool.room_reserved(room), 2);
    lock(&mut pool, room, 20);
    lock(&mut pool, room, 30);
    assert_eq!(pool.room_reserved(room), 4);
    assert_eq!(pool.reserved_pairs(), 4);
    insert_reserved_pair(&mut pool, room, 40);
    assert_eq!(pool.room_reserved(room), 3);
    insert_reserved_pair(&mut pool, room, 50);
    insert_reserved_pair(&mut pool, room, 60);
    insert_reserved_pair(&mut pool, room, 70);
    assert_eq!(pool.room_reserved(room), 0);
    assert_eq!(pool.reserved_pairs(), 0);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

/// C 5: "On expire or cancel the extra pair is released"; the n reclaim pairs stay reserved.
#[test]
fun c9_expire_releases_only_the_extra_pair() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, SaleW>(&admin, &mut pool);
    let room = harness::room();
    lock(&mut pool, room, 10);
    pool::room_reserve<SUI, SaleW>(&mut pool, SaleW {}, room, 1);
    lock(&mut pool, room, 20);
    pool::room_reserve<SUI, SaleW>(&mut pool, SaleW {}, other_room(), 1);
    pool::room_release<SUI, SaleW>(&mut pool, SaleW {}, room, 1);
    assert_eq!(pool.room_reserved(room), 2);
    assert_eq!(pool.room_reserved(other_room()), 1);
    assert_eq!(pool.reserved_pairs(), 3);
    insert_reserved_pair(&mut pool, room, 40);
    insert_reserved_pair(&mut pool, room, 50);
    assert_eq!(pool.room_reserved(room), 0);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

/// C 5 `room_pay`: the uniform relayer fee leaves `pool.balance`. The merged payee is the sender.
#[test]
fun c9_pay_relayer_pays_the_pool_fee_out_of_balance() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open_as(&mut sc, harness::relayer());
    pool::allow_room<SUI, SaleW>(&admin, &mut pool);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 1_000, 2, 3);
    pool::set_relayer_fee_for_testing(&mut pool, FEE);
    assert_eq!(pool.relayer_fee(), FEE);
    pool::room_pay_relayer<SUI, SaleW>(&mut pool, SaleW {}, FEE, sc.ctx());
    assert_eq!(pool.balance(), 1_000 - FEE);
    harness::shut(pool, cfg, admin, faucet);
    sc.next_tx(harness::relayer());
    let paid = ts::take_from_address<Coin<SUI>>(&sc, harness::relayer());
    assert_eq!(harness::burn(paid), FEE);
    harness::end(sc, clock);
}

/// C 5 `room_pay`: the fee comes from `pool.balance`, so a pool holding less refuses it.
#[test, expected_failure(abort_code = 41_012, location = essey_v4_pool::pool)]
fun c9_pay_relayer_beyond_balance_aborts_41012() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, SaleW>(&admin, &mut pool);
    pool::set_relayer_fee_for_testing(&mut pool, FEE);
    pool::room_pay_relayer<SUI, SaleW>(&mut pool, SaleW {}, FEE, sc.ctx());
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}
