#[test_only]
module essey_v4_pool::a08_solvency_tests;

use essey_v3_config::fee_config::FeeConfig;
use essey_v3_config::keys;
use essey_v4_pool::harness::{Self, enc, encs};
use essey_v4_pool::pool::{Self, Pool};
use std::unit_test::assert_eq;
use sui::clock::Clock;
use sui::coin::{Self, Coin};
use sui::sui::SUI;
use sui::test_scenario::{Self as ts, Scenario};

const FEE: u64 = 7;

public struct RoomW has drop {}

public struct Ledger has copy, drop {
    deposits: u64,
    funded: u64,
    grants: u64,
    withdrawn: u64,
    relayer_fees: u64,
}

fun holds(pool: &Pool<SUI>, l: &Ledger) {
    assert_eq!(pool.balance(), l.deposits + l.grants - l.withdrawn - l.relayer_fees);
    assert_eq!(pool.faucet_balance(), l.funded - l.grants);
}

fun received(sc: &Scenario, who: address): u64 {
    let ids = ts::ids_for_address<Coin<SUI>>(who);
    let mut sum = 0;
    let mut i = 0;
    while (i < ids.length()) {
        sum = sum + harness::burn(ts::take_from_address_by_id<Coin<SUI>>(sc, who, ids[i]));
        i = i + 1;
    };
    sum
}

fun deposit(pool: &mut Pool<SUI>, cfg: &FeeConfig<SUI>, clock: &Clock, sc: &mut Scenario, l: &mut Ledger, value: u64) {
    harness::deposit(pool, cfg, clock, sc.ctx(), value, 2, 3);
    l.deposits = l.deposits + value;
    holds(pool, l);
}

fun withdraw(
    pool: &mut Pool<SUI>,
    cfg: &FeeConfig<SUI>,
    clock: &Clock,
    sc: &mut Scenario,
    l: &mut Ledger,
    n0: u256,
    amount: u64,
    fee: u64,
) {
    let root = pool.root();
    harness::withdraw(pool, cfg, clock, sc.ctx(), root, n0, n0 + 1, amount, harness::fresh(), fee);
    l.withdrawn = l.withdrawn + amount;
    l.relayer_fees = l.relayer_fees + fee;
    holds(pool, l);
}

fun transfer(
    pool: &mut Pool<SUI>,
    cfg: &FeeConfig<SUI>,
    clock: &Clock,
    sc: &mut Scenario,
    l: &mut Ledger,
    n0: u256,
    fee: u64,
) {
    let root = pool.root();
    harness::transfer(pool, cfg, clock, sc.ctx(), root, n0, n0 + 1, vector[4, 5, 6, 7], fee);
    l.relayer_fees = l.relayer_fees + fee;
    holds(pool, l);
}

/// Pins: after every public entry, `balance == deposits + faucet grants - withdrawals - relayer
/// fees paid` and `faucet == funded - grants`; every coin that left went to the bound payee.
#[test]
fun a08_balance_is_deposits_minus_withdrawals_minus_relayer_fees() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    let mut l = Ledger { deposits: 0, funded: 0, grants: 0, withdrawn: 0, relayer_fees: 0 };
    holds(&pool, &l);

    deposit(&mut pool, &cfg, &clock, &mut sc, &mut l, 1_000);
    pool::fund_faucet(&admin, &mut pool, coin::mint_for_testing<SUI>(500, sc.ctx()));
    l.funded = 500;
    holds(&pool, &l);
    pool::set_faucet_grant(&admin, &mut pool, 200);
    pool::faucet_grant<SUI>(
        &mut pool, &faucet, &cfg, vector[1], 8, 9, 1, 2, 3, harness::zero_commit(), enc(), enc(), &clock,
    );
    l.grants = 200;
    holds(&pool, &l);
    withdraw(&mut pool, &cfg, &clock, &mut sc, &mut l, 20, 100, 0);
    transfer(&mut pool, &cfg, &clock, &mut sc, &mut l, 30, 0);

    pool::set_relayer_fee_for_testing(&mut pool, FEE);
    withdraw(&mut pool, &cfg, &clock, &mut sc, &mut l, 40, 300, FEE);
    transfer(&mut pool, &cfg, &clock, &mut sc, &mut l, 50, FEE);

    pool::allow_room<SUI, RoomW>(&admin, &mut pool);
    let room = harness::room();
    let root = pool.root();
    pool::room_lock_spend<SUI, RoomW>(&mut pool, RoomW {}, room, root, 60, 61, 3, 4, enc(), enc());
    pool::room_insert<SUI, RoomW>(&mut pool, RoomW {}, room, vector[5, 6], encs(2), 1);
    pool::room_spend<SUI, RoomW>(&mut pool, RoomW {}, root, 62, 63, vector[9, 10], encs(2));
    pool::room_reserve<SUI, RoomW>(&mut pool, RoomW {}, room, 2);
    pool::room_release<SUI, RoomW>(&mut pool, RoomW {}, room, 2);
    holds(&pool, &l);
    pool::room_pay_relayer<SUI, RoomW>(&mut pool, RoomW {}, FEE, sc.ctx());
    l.relayer_fees = l.relayer_fees + FEE;
    holds(&pool, &l);

    deposit(&mut pool, &cfg, &clock, &mut sc, &mut l, 50);
    let rest = pool.balance() - FEE;
    withdraw(&mut pool, &cfg, &clock, &mut sc, &mut l, 70, rest, FEE);
    assert_eq!(pool.balance(), 0);
    assert_eq!(l.withdrawn, 1_222);
    assert_eq!(l.relayer_fees, 4 * FEE);
    let faucet_left = pool.faucet_balance();
    harness::shut(pool, cfg, admin, faucet);

    sc.next_tx(harness::admin());
    let to_fresh = received(&sc, harness::fresh());
    let to_relayer = received(&sc, harness::relayer());
    let to_room_sender = received(&sc, harness::admin());
    assert_eq!(to_fresh, l.withdrawn);
    assert_eq!(to_relayer, 3 * FEE);
    assert_eq!(to_room_sender, FEE);
    assert_eq!(l.deposits + l.funded, faucet_left + to_fresh + to_relayer + to_room_sender);
    harness::end(sc, clock);
}

/// Pins: a relayer fee the balance cannot cover aborts 41_012 in the pool, on `transfer`.
#[test, expected_failure(abort_code = 41_012, location = essey_v4_pool::pool)]
fun a08_transfer_relayer_fee_above_balance_aborts_41012() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    pool::set_relayer_fee_for_testing(&mut pool, FEE);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), FEE - 1, 2, 3);
    let root = pool.root();
    harness::transfer(&mut pool, &cfg, &clock, sc.ctx(), root, 10, 11, vector[4, 5, 6, 7], FEE);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

/// Pins: the same guard on the room path, `room_pay_relayer`.
#[test, expected_failure(abort_code = 41_012, location = essey_v4_pool::pool)]
fun a08_room_relayer_fee_above_balance_aborts_41012() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    pool::set_relayer_fee_for_testing(&mut pool, FEE);
    pool::allow_room<SUI, RoomW>(&admin, &mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), FEE - 1, 2, 3);
    pool::room_pay_relayer<SUI, RoomW>(&mut pool, RoomW {}, FEE, sc.ctx());
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

/// Pins: `reserved_pairs` is the sum of the per-room reservations after every room call.
#[test]
fun a08_reserved_pairs_is_the_sum_over_rooms() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, RoomW>(&admin, &mut pool);
    let a = harness::room();
    let b = keys::id_of_key(43);
    let root = pool.root();
    pool::room_reserve<SUI, RoomW>(&mut pool, RoomW {}, a, 3);
    assert_eq!(pool.reserved_pairs(), pool.room_reserved(a) + pool.room_reserved(b));
    pool::room_lock_spend<SUI, RoomW>(&mut pool, RoomW {}, b, root, 1, 2, 3, 4, enc(), enc());
    assert_eq!(pool.reserved_pairs(), pool.room_reserved(a) + pool.room_reserved(b));
    pool::room_insert<SUI, RoomW>(&mut pool, RoomW {}, a, vector[5, 6, 7, 8], encs(4), 2);
    assert_eq!(pool.reserved_pairs(), pool.room_reserved(a) + pool.room_reserved(b));
    pool::room_release<SUI, RoomW>(&mut pool, RoomW {}, b, 1);
    assert_eq!(pool.reserved_pairs(), pool.room_reserved(a) + pool.room_reserved(b));
    assert_eq!(pool.room_reserved(a), 1);
    assert_eq!(pool.room_reserved(b), 0);
    assert_eq!(pool.reserved_pairs(), 1);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}
