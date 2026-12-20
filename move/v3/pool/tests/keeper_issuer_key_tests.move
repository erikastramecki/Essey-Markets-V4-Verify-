#[test_only]
module privacy_v3::keeper_issuer_key_tests;

use essey_v3_config::domains;
use privacy_v3::b09_fixtures as b9;
use privacy_v3::membership::{Self, PassAdminCap, PassKey};
use privacy_v3::membership_fixtures as fx;
use sui::test_scenario::{Self as ts, Scenario};

const ADMIN: address = @0xA;

public struct World {
    sc: Scenario,
    cap: PassAdminCap,
    member: PassKey,
    keeper: PassKey,
}

fun open(): World {
    let mut sc = ts::begin(ADMIN);
    membership::init_for_testing(sc.ctx());
    sc.next_tx(ADMIN);
    let cap = ts::take_from_address<PassAdminCap>(&sc, ADMIN);
    let member = sc.take_shared<PassKey>();
    let keeper = another_key(&mut sc, &cap, membership::role_keeper());
    World { sc, cap, member, keeper }
}

fun another_key(sc: &mut Scenario, cap: &PassAdminCap, role: u8): PassKey {
    let id = membership::new_pass_key(cap, role, sc.ctx());
    sc.next_tx(ADMIN);
    ts::take_shared_by_id<PassKey>(sc, id)
}

fun second_member(w: &mut World): PassKey {
    another_key(&mut w.sc, &w.cap, membership::role_member())
}

fun negated_ax(): u256 { domains::r() - fx::ax() }

fun close(w: World) {
    let World { sc, cap, member, keeper } = w;
    ts::return_shared(member);
    ts::return_shared(keeper);
    ts::return_to_address(ADMIN, cap);
    sc.end();
}

#[test, expected_failure(abort_code = 41_109, location = privacy_v3::membership)]
fun a_keeper_key_cannot_take_the_issuer_key_of_the_member_key() {
    let mut w = open();
    membership::rotate(&mut w.cap, &mut w.member, fx::ax(), fx::ay());
    membership::rotate(&mut w.cap, &mut w.keeper, fx::ax(), fx::ay());
    abort 0
}

#[test, expected_failure(abort_code = 41_109, location = privacy_v3::membership)]
fun a_member_key_cannot_take_the_issuer_key_of_a_keeper_key() {
    let mut w = open();
    membership::rotate(&mut w.cap, &mut w.keeper, fx::ax(), fx::ay());
    membership::rotate(&mut w.cap, &mut w.member, fx::ax(), fx::ay());
    abort 0
}

#[test, expected_failure(abort_code = 41_109, location = privacy_v3::membership)]
fun a_keeper_key_cannot_take_the_issuer_key_of_a_second_member_key() {
    let mut w = open();
    let mut second = second_member(&mut w);
    membership::rotate(&mut w.cap, &mut w.member, b9::keeper_ax(), b9::keeper_ay());
    membership::rotate(&mut w.cap, &mut second, fx::ax(), fx::ay());
    membership::rotate(&mut w.cap, &mut w.keeper, fx::ax(), fx::ay());
    abort 0
}

/// Passes signed under a retired member key are still in circulation until they expire.
#[test, expected_failure(abort_code = 41_109, location = privacy_v3::membership)]
fun a_keeper_key_cannot_take_an_issuer_key_the_member_key_rotated_away_from() {
    let mut w = open();
    membership::rotate(&mut w.cap, &mut w.member, fx::ax(), fx::ay());
    membership::rotate(&mut w.cap, &mut w.member, b9::keeper_ax(), b9::keeper_ay());
    membership::rotate(&mut w.cap, &mut w.keeper, fx::ax(), fx::ay());
    abort 0
}

#[test]
fun keys_of_one_role_share_and_return_to_an_issuer_key() {
    let mut w = open();
    let mut second = second_member(&mut w);
    membership::rotate(&mut w.cap, &mut w.member, fx::ax(), fx::ay());
    membership::rotate(&mut w.cap, &mut second, fx::ax(), fx::ay());
    membership::rotate(&mut w.cap, &mut w.keeper, b9::keeper_ax(), b9::keeper_ay());
    membership::rotate(&mut w.cap, &mut w.keeper, b9::keeper_ax(), b9::keeper_ay());
    let (ax, ay) = second.issuer();
    let (kx, ky) = w.keeper.issuer();
    assert!(ax == fx::ax() && ay == fx::ay() && kx == b9::keeper_ax() && ky == b9::keeper_ay());
    assert!(w.keeper.version() == 2);
    ts::return_shared(second);
    close(w);
}

#[test, expected_failure(abort_code = 41_109, location = privacy_v3::membership)]
fun a_keeper_key_cannot_take_the_negation_of_the_member_key() {
    let mut w = open();
    membership::rotate(&mut w.cap, &mut w.member, fx::ax(), fx::ay());
    membership::rotate(&mut w.cap, &mut w.keeper, negated_ax(), fx::ay());
    abort 0
}

#[test, expected_failure(abort_code = 41_109, location = privacy_v3::membership)]
fun a_member_key_cannot_take_the_negation_of_a_keeper_key() {
    let mut w = open();
    membership::rotate(&mut w.cap, &mut w.keeper, fx::ax(), fx::ay());
    membership::rotate(&mut w.cap, &mut w.member, negated_ax(), fx::ay());
    abort 0
}

#[test, expected_failure(abort_code = 41_109, location = privacy_v3::membership)]
fun a_keeper_key_cannot_take_a_member_key_claimed_by_its_negation() {
    let mut w = open();
    membership::rotate(&mut w.cap, &mut w.member, negated_ax(), fx::ay());
    membership::rotate(&mut w.cap, &mut w.keeper, fx::ax(), fx::ay());
    abort 0
}

#[test]
fun keys_of_one_role_hold_an_issuer_key_and_its_negation() {
    let mut w = open();
    let mut second = second_member(&mut w);
    membership::rotate(&mut w.cap, &mut w.member, fx::ax(), fx::ay());
    membership::rotate(&mut w.cap, &mut second, negated_ax(), fx::ay());
    let (ax, ay) = w.member.issuer();
    let (nx, ny) = second.issuer();
    assert!(ax == fx::ax() && ay == fx::ay() && nx == negated_ax() && ny == fx::ay());
    ts::return_shared(second);
    close(w);
}
