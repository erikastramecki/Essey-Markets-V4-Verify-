#[test_only]
/// B09 forge and end-to-end cases. Proofs in `b09_fixtures` are fresh, from the TEST-ONLY key.
/// The keeper PassKey here holds its own issuer key, unlike `membership_tests`.
module privacy_v3::b09_membership_tests;

use essey_v3_config::keys;
use privacy_v3::b09_fixtures as b9;
use privacy_v3::membership::{Self, Membership, PassAdminCap, PassKey};
use privacy_v3::membership_fixtures as fx;
use sui::clock::{Self, Clock};
use sui::test_scenario::{Self as ts, Scenario};

const NOW: u64 = 1793000000000;
const STRANGER: address = @0xBEEF;
const MEMBER_KEY: bool = false;
const KEEPER_KEY: bool = true;

public struct World {
    sc: Scenario,
    cap: PassAdminCap,
    member: PassKey,
    keeper: PassKey,
    clock: Clock,
}

fun open(sender: address): World {
    let mut sc = ts::begin(fx::sender_address());
    membership::init_for_testing(sc.ctx());
    sc.next_tx(fx::sender_address());
    let mut cap = ts::take_from_address<PassAdminCap>(&sc, fx::sender_address());
    let mut member = sc.take_shared<PassKey>();
    let keeper_id = membership::new_pass_key(&cap, membership::role_keeper(), sc.ctx());
    sc.next_tx(sender);
    let mut keeper = ts::take_shared_by_id<PassKey>(&sc, keeper_id);
    membership::rotate(&mut cap, &mut member, fx::ax(), fx::ay());
    membership::rotate(&mut cap, &mut keeper, b9::keeper_ax(), b9::keeper_ay());
    let mut clock = clock::create_for_testing(sc.ctx());
    clock.set_for_testing(NOW);
    World { sc, cap, member, keeper, clock }
}

fun close(w: World) {
    let World { sc, cap, member, keeper, clock } = w;
    clock.destroy_for_testing();
    ts::return_shared(member);
    ts::return_shared(keeper);
    ts::return_to_address(fx::sender_address(), cap);
    sc.end();
}

fun present(
    w: &mut World,
    keeper_key: bool,
    tag: u256,
    expiry: u64,
    proof: vector<u8>,
    room: ID,
    domain: u8,
): Membership {
    let key = if (keeper_key) &w.keeper else &w.member;
    membership::from_proof(
        key, tag, expiry, proof, room, option::none(), 0, domain, &w.clock, w.sc.ctx(),
    )
}

fun room_a(): ID { keys::id_of_key(fx::loan_key()) }

fun room_b(): ID { keys::id_of_key(b9::room_b_key()) }

fun registry(): ID { object::id_from_address(fx::keeper_room()) }

fun registry_b(): ID { object::id_from_address(@0x2222) }

#[test]
fun a_fresh_member_proof_runs_from_proof_to_consume_in_room_b() {
    let mut w = open(fx::sender_address());
    let m = present(&mut w, MEMBER_KEY, b9::room_b_tag(), b9::room_b_expiry(), b9::room_b_proof(), room_b(), 1);
    assert!(m.credential_domain() == 1 && m.credential_role() == membership::role_member());
    let (tag, room) = membership::consume(m);
    assert!(tag == b9::room_b_tag() && room == room_b() && tag != fx::sender_tag());
    close(w);
}

#[test]
fun a_fresh_keeper_proof_runs_from_proof_to_consume_for_keeper() {
    let mut w = open(fx::sender_address());
    let m = present(&mut w, KEEPER_KEY, b9::keeper2_tag(), b9::keeper2_expiry(), b9::keeper2_proof(), registry(), 3);
    assert!(m.credential_domain() == 3 && m.credential_role() == membership::role_keeper());
    assert!(membership::consume_for_keeper(m, registry()) == b9::keeper2_tag());
    close(w);
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_room_b_pass_is_refused_for_room_a() {
    let mut w = open(fx::sender_address());
    present(&mut w, MEMBER_KEY, b9::room_b_tag(), b9::room_b_expiry(), b9::room_b_proof(), room_a(), 1)
        .drop_for_testing();
    abort 0
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_room_a_pass_is_refused_for_room_b() {
    let mut w = open(fx::sender_address());
    present(&mut w, MEMBER_KEY, fx::sender_tag(), fx::sender_expiry(), fx::sender_proof(), room_b(), 1)
        .drop_for_testing();
    abort 0
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_keeper_pass_is_refused_for_another_registry() {
    let mut w = open(fx::sender_address());
    present(&mut w, KEEPER_KEY, b9::keeper2_tag(), b9::keeper2_expiry(), b9::keeper2_proof(), registry_b(), 3)
        .drop_for_testing();
    abort 0
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_copied_keeper_proof_from_another_sender_is_refused() {
    let mut w = open(STRANGER);
    present(&mut w, KEEPER_KEY, b9::keeper2_tag(), b9::keeper2_expiry(), b9::keeper2_proof(), registry(), 3)
        .drop_for_testing();
    abort 0
}

#[test, expected_failure(abort_code = 41_108, location = privacy_v3::membership)]
fun a_keeper_issuer_pass_is_refused_as_keeper_by_the_member_key() {
    let mut w = open(fx::sender_address());
    present(&mut w, MEMBER_KEY, b9::keeper2_tag(), b9::keeper2_expiry(), b9::keeper2_proof(), registry(), 3)
        .drop_for_testing();
    abort 0
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_member_issuer_pass_is_refused_as_keeper_by_a_keeper_key_with_its_own_issuer() {
    let mut w = open(fx::sender_address());
    present(&mut w, KEEPER_KEY, fx::keeper_tag(), fx::keeper_expiry(), fx::keeper_proof(), registry(), 3)
        .drop_for_testing();
    abort 0
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_keeper_issuer_pass_is_refused_as_member_by_the_member_key() {
    let mut w = open(fx::sender_address());
    present(
        &mut w, MEMBER_KEY, b9::keeper2_as_member_tag(), b9::keeper2_as_member_expiry(),
        b9::keeper2_as_member_proof(), room_a(), 1,
    ).drop_for_testing();
    abort 0
}

#[test, expected_failure(abort_code = 41_108, location = privacy_v3::membership)]
fun a_sender_domain_pass_under_the_keeper_key_is_refused_by_consume() {
    let mut w = open(fx::sender_address());
    let m = present(
        &mut w, KEEPER_KEY, b9::keeper2_as_member_tag(), b9::keeper2_as_member_expiry(),
        b9::keeper2_as_member_proof(), room_a(), 1,
    );
    assert!(m.credential_domain() == 1 && m.credential_role() == membership::role_keeper());
    membership::consume(m);
    abort 0
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_pass_signed_for_epoch_1_is_refused_before_the_bump() {
    let mut w = open(fx::sender_address());
    assert!(w.member.epoch() == 0 && fx::epoch1_epoch() == 1);
    present(&mut w, MEMBER_KEY, fx::epoch1_tag(), fx::epoch1_expiry(), fx::epoch1_proof(), room_a(), 1)
        .drop_for_testing();
    abort 0
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_claimed_later_expiry_is_refused() {
    let mut w = open(fx::sender_address());
    present(&mut w, MEMBER_KEY, fx::sender_tag(), fx::sender_expiry() + 1, fx::sender_proof(), room_a(), 1)
        .drop_for_testing();
    abort 0
}

/// `membership` keeps no replay state: the tag is all a consumer has to refuse a replay with.
#[test]
fun a_replayed_and_a_re_proved_pass_carry_the_same_tag() {
    let mut w = open(fx::sender_address());
    assert!(b9::sender_again_proof() != fx::sender_proof());
    let first = present(&mut w, MEMBER_KEY, fx::sender_tag(), fx::sender_expiry(), fx::sender_proof(), room_a(), 1);
    let replay = present(&mut w, MEMBER_KEY, fx::sender_tag(), fx::sender_expiry(), fx::sender_proof(), room_a(), 1);
    let again = present(
        &mut w, MEMBER_KEY, b9::sender_again_tag(), b9::sender_again_expiry(), b9::sender_again_proof(),
        room_a(), 1,
    );
    let (t0, _) = membership::consume(first);
    let (t1, _) = membership::consume(replay);
    let (t2, _) = membership::consume(again);
    assert!(t0 == t1 && t1 == t2);
    close(w);
}
