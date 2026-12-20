#[test_only]
module essey_v4_pool::c9_solvency_tests;

use essey_v3_config::fee_config::FeeConfig;
use essey_v3_config::keys;
use essey_v4_pool::harness::{Self, enc};
use essey_v4_pool::pool::{Self, Pool};
use std::unit_test::assert_eq;
use sui::clock::Clock;
use sui::sui::SUI;

public struct SaleW has drop {}

/// Test-only openings (C 11.2 T-SOLV): the values the pool never sees. A SKELETON: the room
/// calls below stand in for `essey_v3_sale`, which is not on main; C13 runs it over the real room.
public struct Book has drop {
    tree: u64,
    locks: u64,
    residual: u64,
    leaf: u256,
    seed: u64,
}

fun fresh(book: &mut Book): u256 {
    book.leaf = book.leaf + 1;
    book.leaf
}

fun roll(book: &mut Book, lo: u64, hi: u64): u64 {
    let next = (book.seed as u128) * 6_364_136_223_846_793_005 + 1_442_695_040_888_963_407;
    book.seed = (next % (1u128 << 64)) as u64;
    lo + (book.seed >> 33) % (hi - lo + 1)
}

fun solvent(pool: &Pool<SUI>, book: &Book) {
    assert_eq!(book.tree + book.locks + book.residual, pool.balance());
}

fun fund(
    pool: &mut Pool<SUI>,
    cfg: &FeeConfig<SUI>,
    clock: &Clock,
    book: &mut Book,
    value: u64,
    ctx: &mut TxContext,
) {
    let (note, fee_note) = (fresh(book), fresh(book));
    harness::deposit(pool, cfg, clock, ctx, value, note, fee_note);
    book.tree = book.tree + value;
    solvent(pool, book);
}

/// C 5 with E-25: tree notes worth `bid + fee + change` become a room-local lock, a change note
/// and a zero fee note (E-21 lock base 0); the relayer fee is the only public outflow.
fun lock_bid(pool: &mut Pool<SUI>, room: ID, book: &mut Book, bid: u64, first: bool, ctx: &mut TxContext) {
    let root = pool.root();
    let (n0, n1, change, fee_note) = (fresh(book), fresh(book), fresh(book), fresh(book));
    pool::room_lock_spend<SUI, SaleW>(pool, SaleW {}, room, root, n0, n1, change, fee_note, enc(), enc());
    if (first) pool::room_reserve<SUI, SaleW>(pool, SaleW {}, room, 1);
    let fee = pool.relayer_fee();
    pool::room_pay_relayer<SUI, SaleW>(pool, SaleW {}, fee, ctx);
    book.tree = book.tree - bid - fee;
    book.locks = book.locks + bid;
    solvent(pool, book);
}

fun insert_reserved_pair(pool: &mut Pool<SUI>, room: ID, book: &mut Book) {
    let leaves = vector[fresh(book), fresh(book)];
    pool::room_insert<SUI, SaleW>(pool, SaleW {}, room, leaves, harness::encs(2), 1);
}

/// C 4.4: `residual = amount_w - price`, held on the room; `(sellerOut, feeOut)` carry `price`.
fun settle(pool: &mut Pool<SUI>, room: ID, book: &mut Book, bid: u64, price: u64) {
    insert_reserved_pair(pool, room, book);
    book.locks = book.locks - bid;
    book.tree = book.tree + price;
    book.residual = book.residual + bid - price;
    solvent(pool, book);
}

fun reclaim_lock(pool: &mut Pool<SUI>, room: ID, book: &mut Book, bid: u64) {
    insert_reserved_pair(pool, room, book);
    book.locks = book.locks - bid;
    book.tree = book.tree + bid;
    solvent(pool, book);
}

fun reclaim_residual(pool: &mut Pool<SUI>, room: ID, book: &mut Book) {
    insert_reserved_pair(pool, room, book);
    book.tree = book.tree + book.residual;
    book.residual = 0;
    solvent(pool, book);
}

/// One room of `n` bids. Outcome `n` is expire (no winner); any other value is the winner's seq.
fun run_room(
    pool: &mut Pool<SUI>,
    cfg: &FeeConfig<SUI>,
    clock: &Clock,
    book: &mut Book,
    n: u64,
    ctx: &mut TxContext,
) {
    let room = keys::id_of_key(n as u256);
    let mut bids = vector[];
    let mut i = 0;
    while (i < n) {
        bids.push_back(roll(book, 1, 1_000));
        i = i + 1;
    };
    let spare = roll(book, 0, 50);
    let value = bids.fold!(spare, |sum, bid| sum + bid + pool.relayer_fee());
    fund(pool, cfg, clock, book, value, ctx);
    i = 0;
    while (i < n) {
        lock_bid(pool, room, book, bids[i], i == 0, ctx);
        i = i + 1;
    };
    assert_eq!(pool.room_reserved(room), n + 1);
    let outcome = roll(book, 0, n);
    if (outcome == n) {
        pool::room_release<SUI, SaleW>(pool, SaleW {}, room, 1);
    } else {
        let price = roll(book, 1, bids[outcome]);
        settle(pool, room, book, bids[outcome], price);
    };
    i = 0;
    while (i < n) {
        if (i == outcome) reclaim_residual(pool, room, book)
        else reclaim_lock(pool, room, book, bids[i]);
        i = i + 1;
    };
    assert_eq!(pool.room_reserved(room), 0);
    assert_eq!(book.locks, 0);
    assert_eq!(book.residual, 0);
}

fun run_rooms(seed: u64, relayer_fee: u64, from: u64, to: u64) {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, SaleW>(&admin, &mut pool);
    harness::stub(&mut pool);
    pool::set_relayer_fee_for_testing(&mut pool, relayer_fee);
    let mut book = Book { tree: 0, locks: 0, residual: 0, leaf: 1_000, seed };
    let mut n = from;
    while (n <= to) {
        run_room(&mut pool, &cfg, &clock, &mut book, n, sc.ctx());
        n = n + 1;
    };
    assert_eq!(book.tree, pool.balance());
    assert_eq!(pool.reserved_pairs(), 0);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

/// 1 to 16 bids per room (C 11.2), split in three: one test's instruction budget ends near 100 bids.
#[test]
fun c9_t_solv_skeleton_rooms_of_1_to_9_bids() { run_rooms(9, 0, 1, 9) }

#[test]
fun c9_t_solv_skeleton_rooms_of_10_to_13_bids() { run_rooms(10, 0, 10, 13) }

#[test]
fun c9_t_solv_skeleton_rooms_of_14_to_16_bids() { run_rooms(14, 0, 14, 16) }

#[test]
fun c9_t_solv_skeleton_relayer_fee_rooms_of_1_to_9_bids() { run_rooms(2_026, 3, 1, 9) }

#[test]
fun c9_t_solv_skeleton_relayer_fee_rooms_of_10_to_13_bids() { run_rooms(2_027, 3, 10, 13) }

#[test]
fun c9_t_solv_skeleton_relayer_fee_rooms_of_14_to_16_bids() { run_rooms(2_028, 3, 14, 16) }
