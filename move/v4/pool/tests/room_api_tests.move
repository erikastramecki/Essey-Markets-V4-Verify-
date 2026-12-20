#[test_only]
module essey_v4_pool::room_api_tests;

use essey_v4_pool::harness::{Self, enc};
use essey_v4_pool::pool::{Self, Pool};
use std::unit_test::assert_eq;
use sui::sui::SUI;

public struct LoanW has drop {}
public struct SaleW has drop {}
/// A type this package did not `allow_room`. Only this module can pack it, and it is not on the list.
public struct Outsider has drop {}

#[test, expected_failure(abort_code = 41_008, location = essey_v4_pool::pool)]
fun pool_room_not_allowed_aborts_41008() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::room_reserve<SUI, SaleW>(&mut pool, SaleW {}, harness::room(), 1);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_009, location = essey_v4_pool::pool)]
fun pool_reservation_underflow_aborts_41009() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    pool::room_reserve<SUI, LoanW>(&mut pool, LoanW {}, harness::room(), 1);
    pool::room_release<SUI, LoanW>(&mut pool, LoanW {}, harness::room(), 2);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_009, location = essey_v4_pool::pool)]
fun a_room_insert_drawing_more_pairs_than_it_inserts_aborts_41009() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    pool::room_reserve<SUI, LoanW>(&mut pool, LoanW {}, harness::room(), 2);
    pool::room_insert<SUI, LoanW>(&mut pool, LoanW {}, harness::room(), vector[5, 6], harness::encs(2), 2);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test]
fun pool_room_lock_insert_spend_and_release() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    assert!(pool::room_allowed<SUI, LoanW>(&pool));
    assert!(!pool::room_allowed<SUI, SaleW>(&pool));
    let room = harness::room();
    let root = pool.root();
    pool::room_lock_spend<SUI, LoanW>(&mut pool, LoanW {}, room, root, 1, 2, 3, 4, enc(), enc());
    assert!(pool.is_spent(1) && pool.is_spent(2));
    assert_eq!(pool.reserved_pairs(), 1);
    assert_eq!(pool.room_reserved(room), 1);
    assert_eq!(pool.next_index(), 2);
    assert_eq!(pool.balance(), 0);
    let root2 = pool.root();
    pool::room_insert<SUI, LoanW>(&mut pool, LoanW {}, room, vector[5, 6], harness::encs(2), 1);
    assert_eq!(pool.reserved_pairs(), 0);
    assert_eq!(pool.next_index(), 4);
    pool::room_spend<SUI, LoanW>(&mut pool, LoanW {}, root2, 7, 8, vector[9, 10], harness::encs(2));
    assert!(pool.is_spent(7));
    assert_eq!(pool.next_index(), 6);
    pool::room_reserve<SUI, LoanW>(&mut pool, LoanW {}, room, 3);
    pool::room_release<SUI, LoanW>(&mut pool, LoanW {}, room, 1);
    assert_eq!(pool.room_reserved(room), 2);
    pool::room_pay_relayer<SUI, LoanW>(&mut pool, LoanW {}, 0, sc.ctx());
    assert_eq!(pool.balance(), 0);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_010, location = essey_v4_pool::pool)]
fun pool_leaves_odd_aborts_41010() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    let root = pool.root();
    pool::room_spend<SUI, LoanW>(&mut pool, LoanW {}, root, 1, 2, vector[3], harness::encs(1));
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_004, location = essey_v4_pool::pool)]
fun pool_room_double_spend_aborts_41004() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    let root = pool.root();
    pool::room_lock_spend<SUI, LoanW>(&mut pool, LoanW {}, harness::room(), root, 1, 2, 3, 4, enc(), enc());
    let root_again = pool.root();
    pool::room_spend<SUI, LoanW>(&mut pool, LoanW {}, root_again, 1, 5, vector[6, 7], harness::encs(2));
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_007, location = essey_v4_pool::pool)]
fun pool_capacity_reserved_aborts_41007() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    pool::set_next_index_for_testing(&mut pool, pool::cap_leaves() - 2);
    pool::room_reserve<SUI, LoanW>(&mut pool, LoanW {}, harness::room(), 1);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 10, 2, 3);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_008, location = essey_v4_pool::pool)]
fun pool_outsider_cannot_room_insert() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    pool::room_reserve<SUI, LoanW>(&mut pool, LoanW {}, harness::room(), 1);
    pool::room_insert<SUI, Outsider>(
        &mut pool, Outsider {}, harness::room(), vector[5, 6], harness::encs(2), 1,
    );
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_008, location = essey_v4_pool::pool)]
fun pool_outsider_cannot_pay_relayer() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    pool::room_pay_relayer<SUI, Outsider>(&mut pool, Outsider {}, 0, sc.ctx());
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_015, location = essey_v4_pool::pool)]
fun pool_room_relayer_fee_aborts_41015() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, LoanW>(&admin, &mut pool);
    pool::room_pay_relayer<SUI, LoanW>(&mut pool, LoanW {}, 1, sc.ctx());
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}
