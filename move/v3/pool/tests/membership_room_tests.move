#[test_only]
module privacy_v3::membership_room_tests;

use privacy_v3::harness;
use privacy_v3::pool::{Self, Pool};
use sui::sui::SUI;

/// A witness this package did not allow. Membership does not add a bypass.
public struct NoteW has drop {}

#[test, expected_failure(abort_code = 41_008, location = privacy_v3::pool)]
fun an_unlisted_witness_cannot_room_insert() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::room_insert<SUI, NoteW>(
        &mut pool, NoteW {}, harness::room(), vector[5, 6], harness::encs(2), 0,
    );
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_008, location = privacy_v3::pool)]
fun an_unlisted_witness_cannot_room_pay_relayer() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::room_pay_relayer<SUI, NoteW>(&mut pool, NoteW {}, 0, sc.ctx());
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test]
fun an_allow_listed_witness_can_insert_and_pay_the_relayer() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::allow_room<SUI, NoteW>(&admin, &mut pool);
    assert!(pool::room_allowed<SUI, NoteW>(&pool));
    let room = harness::room();
    pool::room_reserve<SUI, NoteW>(&mut pool, NoteW {}, room, 1);
    pool::room_insert<SUI, NoteW>(&mut pool, NoteW {}, room, vector[5, 6], harness::encs(2), 1);
    pool::room_pay_relayer<SUI, NoteW>(&mut pool, NoteW {}, 0, sc.ctx());
    assert!(pool.balance() == 0);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}
