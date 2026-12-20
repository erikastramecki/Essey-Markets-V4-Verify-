#[test_only]
module privacy_v3::membership_tests;

use essey_v3_config::domains;
use essey_v3_config::keys::{Self, KeyAdminCap, KeyRegistry};
use privacy_v3::b09_fixtures as b9;
use privacy_v3::halves::split;
use privacy_v3::membership::{Self, PassAdminCap, PassKey};
use privacy_v3::membership_fixtures as fx;
use std::unit_test::destroy;
use std::vector;
use sui::clock::{Self, Clock};
use sui::poseidon::poseidon_bn254;
use sui::test_scenario::{Self as ts, Scenario};

/// Allow-listed witness this module can pack. `keys::register_loan` takes it after `allow`.
public struct LoanW has drop {}

public struct Held has key { id: UID }

const NOW: u64 = 1793000000000;
const STRANGER: address = @0xBEEF;

macro fun opened($sender: address, $body: |&mut Scenario, &mut PassKey, &mut PassAdminCap, &Clock|) {
    let mut sc = ts::begin($sender);
    membership::init_for_testing(sc.ctx());
    sc.next_tx($sender);
    let mut key = sc.take_shared<PassKey>();
    let mut cap = ts::take_from_address<PassAdminCap>(&sc, $sender);
    membership::rotate(&mut cap, &mut key, fx::ax(), fx::ay());
    let mut c = clock::create_for_testing(sc.ctx());
    c.set_for_testing(NOW);
    $body(&mut sc, &mut key, &mut cap, &c);
    c.destroy_for_testing();
    ts::return_to_address($sender, cap);
    ts::return_shared(key);
    sc.end();
}

/// Same setup. After the body, resources are put back and the transaction aborts 0.
/// A real refusal aborts inside the body first, with that code.
macro fun opened_fail($sender: address, $body: |&mut Scenario, &mut PassKey, &mut PassAdminCap, &Clock|) {
    let mut sc = ts::begin($sender);
    membership::init_for_testing(sc.ctx());
    sc.next_tx($sender);
    let mut key = sc.take_shared<PassKey>();
    let mut cap = ts::take_from_address<PassAdminCap>(&sc, $sender);
    membership::rotate(&mut cap, &mut key, fx::ax(), fx::ay());
    let mut c = clock::create_for_testing(sc.ctx());
    c.set_for_testing(NOW);
    $body(&mut sc, &mut key, &mut cap, &c);
    c.destroy_for_testing();
    ts::return_to_address($sender, cap);
    ts::return_shared(key);
    sc.end();
    abort 0
}

fun loan_room(): ID { keys::id_of_key(fx::loan_key()) }

fun keeper_room(): ID { object::id_from_address(fx::keeper_room()) }

fun lanes_are_seven(vk: &vector<u8>) {
    let mut n = 0u64;
    let mut i = 0u64;
    while (i < 8) {
        let byte = *vector::borrow(vk, 224 + i);
        n = n | ((byte as u64) << ((8 * i) as u8));
        i = i + 1;
    };
    assert!(n == 8, 0);
}

#[test]
fun kind_30_and_seven_public_inputs_and_the_vk_hash() {
    assert!(membership::kind() == 30);
    assert!(fx::public_inputs() == 7);
    assert!(membership::vk_bytes() == fx::vk());
    assert!(sui::hash::blake2b256(&membership::vk_bytes()) == fx::vk_hash());
    lanes_are_seven(&membership::vk_bytes());
    assert!(membership::domain_sender() == 1);
    assert!(membership::domain_spend() == 2);
    assert!(membership::domain_keeper() == 3);
    assert!(membership::role_member() == 0);
    assert!(membership::role_keeper() == 1);
}

#[test]
fun native_poseidon_matches_the_circuit_on_the_tag_and_every_domain_ctx() {
    let room = loan_room();
    let (room_lo, room_hi) = split(&room.to_bytes());
    let (sender_lo, sender_hi) = split(&fx::sender_address().to_bytes());
    let tag = poseidon_bn254(&vector[fx::null_secret(), room_lo, room_hi, 0]);
    assert!(tag == fx::sender_tag());
    assert!(tag == fx::epoch1_tag());
    assert!(tag == fx::spend_tag());
    let sender_ctx = poseidon_bn254(&vector[1, room_lo, room_hi, sender_lo, sender_hi]);
    assert!(sender_ctx == fx::sender_ctx());
    let (n0_lo, n0_hi) = split(&sui::address::from_u256(fx::n0()).to_bytes());
    let spend_ctx = poseidon_bn254(&vector[2, room_lo, room_hi, n0_lo, n0_hi]);
    assert!(spend_ctx == fx::spend_ctx());
    let keeper = keeper_room();
    let (k_lo, k_hi) = split(&keeper.to_bytes());
    let keeper_ctx = poseidon_bn254(&vector[3, k_lo, k_hi, sender_lo, sender_hi]);
    assert!(keeper_ctx == fx::keeper_ctx());
}

#[test]
fun init_shares_a_member_key_and_a_second_key_can_be_a_keeper() {
    let mut sc = ts::begin(fx::sender_address());
    membership::init_for_testing(sc.ctx());
    sc.next_tx(fx::sender_address());
    let mut member = sc.take_shared<PassKey>();
    assert!(member.pass_role() == 0 && member.epoch() == 0);
    let cap = ts::take_from_address<PassAdminCap>(&sc, fx::sender_address());
    let keeper_id = membership::new_pass_key(&cap, membership::role_keeper(), sc.ctx());
    sc.next_tx(fx::sender_address());
    let keeper = ts::take_shared_by_id<PassKey>(&sc, keeper_id);
    assert!(keeper.pass_role() == 1);
    ts::return_shared(keeper);
    ts::return_shared(member);
    ts::return_to_address(fx::sender_address(), cap);
    sc.end();
}

#[test, expected_failure(abort_code = 41_103, location = privacy_v3::membership)]
fun a_pass_key_role_other_than_member_or_keeper_is_refused() {
    let mut sc = ts::begin(fx::sender_address());
    membership::init_for_testing(sc.ctx());
    sc.next_tx(fx::sender_address());
    let cap = ts::take_from_address<PassAdminCap>(&sc, fx::sender_address());
    membership::new_pass_key(&cap, 2, sc.ctx());
    abort 0
}

#[test]
fun a_member_sender_proof_is_bound_to_the_loan_key_id() {
    opened!(fx::sender_address(), |sc, key, _cap, c| {
        let m = membership::from_proof(
            key, fx::sender_tag(), fx::sender_expiry(), fx::sender_proof(), loan_room(),
            option::none(), 0, membership::domain_sender(), c, sc.ctx(),
        );
        assert!(m.credential_domain() == 1 && m.credential_role() == 0);
        let (tag, room) = membership::consume(m);
        assert!(tag == fx::sender_tag() && room == loan_room());
    });
}

#[test]
fun the_loan_key_registry_id_is_the_pass_room() {
    let sender = fx::sender_address();
    let mut sc = ts::begin(sender);
    keys::init_for_testing(sc.ctx());
    membership::init_for_testing(sc.ctx());
    sc.next_tx(sender);
    let mut reg = sc.take_shared<KeyRegistry>();
    let key_cap = ts::take_from_address<KeyAdminCap>(&sc, sender);
    keys::allow<LoanW>(&key_cap, &mut reg);
    let held = Held { id: object::new(sc.ctx()) };
    keys::register_loan(&mut reg, fx::loan_key(), &held.id, LoanW {});
    destroy(held);
    assert!(keys::contains(&reg, fx::loan_key()));
    let mut key = sc.take_shared<PassKey>();
    let mut cap = ts::take_from_address<PassAdminCap>(&sc, fx::sender_address());
    membership::rotate(&mut cap, &mut key, fx::ax(), fx::ay());
    let mut c = clock::create_for_testing(sc.ctx());
    c.set_for_testing(NOW);
    let room = keys::id_of_key(fx::loan_key());
    let m = membership::from_proof(
        &key, fx::sender_tag(), fx::sender_expiry(), fx::sender_proof(), room,
        option::none(), 0, 1, &c, sc.ctx(),
    );
    let (_, got) = membership::consume(m);
    assert!(got == room);
    c.destroy_for_testing();
    ts::return_shared(reg);
    ts::return_shared(key);
    ts::return_to_address(sender, cap);
    ts::return_to_address(sender, key_cap);
    sc.end();
}

#[test]
fun a_member_spend_proof_verifies_for_its_n0_from_any_sender() {
    opened!(STRANGER, |sc, key, _cap, c| {
        let m = membership::from_proof(
            key, fx::spend_tag(), fx::spend_expiry(), fx::spend_proof(), loan_room(),
            option::some(fx::n0()), 0, membership::domain_spend(), c, sc.ctx(),
        );
        assert!(m.credential_domain() == 2 && m.credential_role() == 0);
        let (tag, room) = membership::consume_for_spend(m, fx::n0());
        assert!(tag == fx::spend_tag() && room == loan_room());
    });
}

#[test]
fun a_deposit_nonce_is_a_different_tag_and_cannot_be_consumed_as_a_bid() {
    opened!(fx::sender_address(), |sc, key, _cap, c| {
        let m = membership::from_proof(
            key, fx::deposit_tag(), fx::deposit_expiry(), fx::deposit_proof(), loan_room(),
            option::none(), fx::deposit_nonce(), 1, c, sc.ctx(),
        );
        let (tag, _) = membership::consume_for_deposit(m);
        assert!(tag == fx::deposit_tag() && tag != fx::sender_tag());
    });
}

#[test, expected_failure(abort_code = 41_107, location = privacy_v3::membership)]
fun a_deposit_nonce_is_refused_by_consume() {
    opened_fail!(fx::sender_address(), |sc, key, _cap, c| {
        let m = membership::from_proof(
            key, fx::deposit_tag(), fx::deposit_expiry(), fx::deposit_proof(), loan_room(),
            option::none(), fx::deposit_nonce(), 1, c, sc.ctx(),
        );
        membership::consume(m);
    })
}

#[test]
fun a_keeper_proof_returns_the_tag_for_its_registry() {
    let sender = fx::sender_address();
    let mut sc = ts::begin(sender);
    membership::init_for_testing(sc.ctx());
    sc.next_tx(sender);
    let mut cap = ts::take_from_address<PassAdminCap>(&sc, sender);
    let mut member = sc.take_shared<PassKey>();
    let keeper_id = membership::new_pass_key(&cap, 1, sc.ctx());
    sc.next_tx(sender);
    let mut keeper = ts::take_shared_by_id<PassKey>(&sc, keeper_id);
    membership::rotate(&mut cap, &mut member, fx::ax(), fx::ay());
    membership::rotate(&mut cap, &mut keeper, b9::keeper_ax(), b9::keeper_ay());
    let mut c = clock::create_for_testing(sc.ctx());
    c.set_for_testing(NOW);
    let m = membership::from_proof(
        &keeper, b9::keeper2_tag(), b9::keeper2_expiry(), b9::keeper2_proof(), keeper_room(),
        option::none(), 0, 3, &c, sc.ctx(),
    );
    assert!(m.credential_domain() == 3 && m.credential_role() == 1);
    let tag = membership::consume_for_keeper(m, keeper_room());
    assert!(tag == b9::keeper2_tag());
    c.destroy_for_testing();
    ts::return_shared(keeper);
    ts::return_shared(member);
    ts::return_to_address(sender, cap);
    sc.end();
}

#[test, expected_failure(abort_code = 41_108, location = privacy_v3::membership)]
fun a_member_pass_is_refused_as_keeper() {
    opened_fail!(fx::sender_address(), |sc, key, _cap, c| {
        assert!(key.pass_role() == 0);
        membership::drop_for_testing(membership::from_proof(
            key, fx::keeper_tag(), fx::keeper_expiry(), fx::keeper_proof(), keeper_room(),
            option::none(), 0, 3, c, sc.ctx(),
        ));
    })
}

#[test, expected_failure(abort_code = 41_108, location = privacy_v3::membership)]
fun a_keeper_pass_is_refused_by_consume() {
    let sender = fx::sender_address();
    let mut sc = ts::begin(sender);
    membership::init_for_testing(sc.ctx());
    sc.next_tx(sender);
    let mut cap = ts::take_from_address<PassAdminCap>(&sc, sender);
    let member = sc.take_shared<PassKey>();
    let keeper_id = membership::new_pass_key(&cap, 1, sc.ctx());
    sc.next_tx(sender);
    let mut keeper = ts::take_shared_by_id<PassKey>(&sc, keeper_id);
    membership::rotate(&mut cap, &mut keeper, fx::ax(), fx::ay());
    let mut c = clock::create_for_testing(sc.ctx());
    c.set_for_testing(NOW);
    let m = membership::from_proof(
        &keeper, fx::sender_tag(), fx::sender_expiry(), fx::sender_proof(), loan_room(),
        option::none(), 0, 1, &c, sc.ctx(),
    );
    membership::consume(m);
    c.destroy_for_testing();
    ts::return_shared(keeper);
    ts::return_shared(member);
    ts::return_to_address(sender, cap);
    sc.end();
    abort 0
}

#[test, expected_failure(abort_code = 41_108, location = privacy_v3::membership)]
fun a_keeper_pass_is_refused_by_consume_for_spend() {
    let m = membership::mint_for_testing(1, loan_room(), 2, 1, option::some(fx::n0()), 0);
    membership::consume_for_spend(m, fx::n0());
    abort 0
}

fun member_spend_pass(nonce: u256): membership::Membership {
    membership::mint_for_testing(
        1, loan_room(), membership::domain_spend(), membership::role_member(), option::some(fx::n0()), nonce,
    )
}

#[test]
fun a_member_spend_pass_with_nonce_0_is_consumed_by_consume_for_spend() {
    let (tag, room) = membership::consume_for_spend(member_spend_pass(0), fx::n0());
    assert!(tag == 1 && room == loan_room());
}

#[test, expected_failure(abort_code = 41_107, location = privacy_v3::membership)]
fun a_member_spend_pass_with_nonce_1_is_refused_by_consume_for_spend() {
    membership::consume_for_spend(member_spend_pass(1), fx::n0());
    abort 0
}

#[test, expected_failure(abort_code = 41_107, location = privacy_v3::membership)]
fun a_member_spend_pass_with_nonce_2_is_refused_by_consume_for_spend() {
    membership::consume_for_spend(member_spend_pass(2), fx::n0());
    abort 0
}

#[test, expected_failure(abort_code = 41_107, location = privacy_v3::membership)]
fun a_member_spend_pass_with_u64_max_nonce_is_refused_by_consume_for_spend() {
    membership::consume_for_spend(member_spend_pass(18_446_744_073_709_551_615), fx::n0());
    abort 0
}

#[test, expected_failure(abort_code = 41_108, location = privacy_v3::membership)]
fun a_keeper_pass_is_refused_by_consume_for_deposit() {
    let m = membership::mint_for_testing(1, loan_room(), 1, 1, option::none(), 1);
    membership::consume_for_deposit(m);
    abort 0
}

#[test, expected_failure(abort_code = 41_108, location = privacy_v3::membership)]
fun a_member_credential_is_refused_by_consume_for_keeper() {
    let m = membership::mint_for_testing(1, keeper_room(), 3, 0, option::none(), 0);
    membership::consume_for_keeper(m, keeper_room());
    abort 0
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun consume_for_keeper_refuses_a_sender_domain() {
    let m = membership::mint_for_testing(1, keeper_room(), 1, 1, option::none(), 0);
    membership::consume_for_keeper(m, keeper_room());
    abort 0
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun consume_for_keeper_refuses_a_different_registry() {
    let sender = fx::sender_address();
    let mut sc = ts::begin(sender);
    membership::init_for_testing(sc.ctx());
    sc.next_tx(sender);
    let mut cap = ts::take_from_address<PassAdminCap>(&sc, sender);
    let member = sc.take_shared<PassKey>();
    let keeper_id = membership::new_pass_key(&cap, 1, sc.ctx());
    sc.next_tx(sender);
    let mut keeper = ts::take_shared_by_id<PassKey>(&sc, keeper_id);
    membership::rotate(&mut cap, &mut keeper, fx::ax(), fx::ay());
    let mut c = clock::create_for_testing(sc.ctx());
    c.set_for_testing(NOW);
    let m = membership::from_proof(
        &keeper, fx::keeper_tag(), fx::keeper_expiry(), fx::keeper_proof(), keeper_room(),
        option::none(), 0, 3, &c, sc.ctx(),
    );
    membership::consume_for_keeper(m, loan_room());
    c.destroy_for_testing();
    ts::return_shared(keeper);
    ts::return_shared(member);
    ts::return_to_address(sender, cap);
    sc.end();
    abort 0
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun domain_zero_is_refused() {
    opened_fail!(fx::sender_address(), |sc, key, _cap, c| {
        membership::drop_for_testing(membership::from_proof(
            key, fx::sender_tag(), fx::sender_expiry(), fx::sender_proof(), loan_room(),
            option::none(), 0, 0, c, sc.ctx(),
        ));
    })
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun domain_four_is_refused() {
    opened_fail!(fx::sender_address(), |sc, key, _cap, c| {
        membership::drop_for_testing(membership::from_proof(
            key, fx::sender_tag(), fx::sender_expiry(), fx::sender_proof(), loan_room(),
            option::none(), 0, 4, c, sc.ctx(),
        ));
    })
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_sender_proof_is_refused_as_a_keeper_proof() {
    let sender = fx::sender_address();
    let mut sc = ts::begin(sender);
    membership::init_for_testing(sc.ctx());
    sc.next_tx(sender);
    let mut cap = ts::take_from_address<PassAdminCap>(&sc, sender);
    let member = sc.take_shared<PassKey>();
    let keeper_id = membership::new_pass_key(&cap, 1, sc.ctx());
    sc.next_tx(sender);
    let mut keeper = ts::take_shared_by_id<PassKey>(&sc, keeper_id);
    membership::rotate(&mut cap, &mut keeper, fx::ax(), fx::ay());
    let mut c = clock::create_for_testing(sc.ctx());
    c.set_for_testing(NOW);
    membership::drop_for_testing(membership::from_proof(
        &keeper, fx::sender_tag(), fx::sender_expiry(), fx::sender_proof(), keeper_room(),
        option::none(), 0, 3, &c, sc.ctx(),
    ));
    c.destroy_for_testing();
    ts::return_shared(keeper);
    ts::return_shared(member);
    ts::return_to_address(sender, cap);
    sc.end();
    abort 0
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_keeper_proof_is_refused_as_a_sender_proof() {
    let sender = fx::sender_address();
    let mut sc = ts::begin(sender);
    membership::init_for_testing(sc.ctx());
    sc.next_tx(sender);
    let mut cap = ts::take_from_address<PassAdminCap>(&sc, sender);
    let member = sc.take_shared<PassKey>();
    let keeper_id = membership::new_pass_key(&cap, 1, sc.ctx());
    sc.next_tx(sender);
    let mut keeper = ts::take_shared_by_id<PassKey>(&sc, keeper_id);
    membership::rotate(&mut cap, &mut keeper, fx::ax(), fx::ay());
    let mut c = clock::create_for_testing(sc.ctx());
    c.set_for_testing(NOW);
    membership::drop_for_testing(membership::from_proof(
        &keeper, fx::keeper_tag(), fx::keeper_expiry(), fx::keeper_proof(), loan_room(),
        option::none(), 0, 1, &c, sc.ctx(),
    ));
    c.destroy_for_testing();
    ts::return_shared(keeper);
    ts::return_shared(member);
    ts::return_to_address(sender, cap);
    sc.end();
    abort 0
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun a_spend_domain_without_n0_is_refused() {
    opened_fail!(STRANGER, |sc, key, _cap, c| {
        membership::drop_for_testing(membership::from_proof(
            key, fx::spend_tag(), fx::spend_expiry(), fx::spend_proof(), loan_room(),
            option::none(), 0, 2, c, sc.ctx(),
        ));
    })
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun a_sender_domain_with_n0_is_refused() {
    opened_fail!(fx::sender_address(), |sc, key, _cap, c| {
        membership::drop_for_testing(membership::from_proof(
            key, fx::sender_tag(), fx::sender_expiry(), fx::sender_proof(), loan_room(),
            option::some(fx::n0()), 0, 1, c, sc.ctx(),
        ));
    })
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_spend_proof_is_refused_in_sender_mode_when_the_sender_bytes_equal_n0() {
    let sender = sui::address::from_u256(fx::n0());
    opened_fail!(sender, |sc, key, _cap, c| {
        membership::drop_for_testing(membership::from_proof(
            key, fx::spend_tag(), fx::spend_expiry(), fx::spend_proof(), loan_room(),
            option::none(), 0, 1, c, sc.ctx(),
        ));
    })
}

#[test]
fun a_sender_proof_whose_bind_is_n0_verifies_for_that_address() {
    let sender = sui::address::from_u256(fx::n0());
    opened!(sender, |sc, key, _cap, c| {
        let m = membership::from_proof(
            key, fx::sender_n0_tag(), fx::sender_n0_expiry(), fx::sender_n0_proof(), loan_room(),
            option::none(), 0, 1, c, sc.ctx(),
        );
        membership::consume(m);
    });
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun that_sender_proof_is_refused_as_a_spend_of_the_same_bytes() {
    let sender = sui::address::from_u256(fx::n0());
    opened_fail!(sender, |sc, key, _cap, c| {
        membership::drop_for_testing(membership::from_proof(
            key, fx::sender_n0_tag(), fx::sender_n0_expiry(), fx::sender_n0_proof(), loan_room(),
            option::some(fx::n0()), 0, 2, c, sc.ctx(),
        ));
    })
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun another_sender_is_not_a_member_for_this_proof() {
    opened_fail!(STRANGER, |sc, key, _cap, c| {
        membership::drop_for_testing(membership::from_proof(
            key, fx::sender_tag(), fx::sender_expiry(), fx::sender_proof(), loan_room(),
            option::none(), 0, 1, c, sc.ctx(),
        ));
    })
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_proof_under_another_issuer_is_refused() {
    opened_fail!(fx::sender_address(), |sc, key, cap, c| {
        membership::rotate(cap, key, domains::r() - fx::ax(), fx::ay());
        membership::drop_for_testing(membership::from_proof(
            key, fx::sender_tag(), fx::sender_expiry(), fx::sender_proof(), loan_room(),
            option::none(), 0, 1, c, sc.ctx(),
        ));
    })
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_claimed_tag_is_refused() {
    opened_fail!(fx::sender_address(), |sc, key, _cap, c| {
        membership::drop_for_testing(membership::from_proof(
            key, fx::sender_tag() + 1, fx::sender_expiry(), fx::sender_proof(), loan_room(),
            option::none(), 0, 1, c, sc.ctx(),
        ));
    })
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun an_unrotated_key_refuses_every_proof() {
    let sender = fx::sender_address();
    let mut sc = ts::begin(sender);
    membership::init_for_testing(sc.ctx());
    sc.next_tx(sender);
    let key = sc.take_shared<PassKey>();
    let (ax, ay) = key.issuer();
    assert!(ax == 0 && ay == 0);
    let mut c = clock::create_for_testing(sc.ctx());
    c.set_for_testing(NOW);
    membership::drop_for_testing(membership::from_proof(
        &key, fx::sender_tag(), fx::sender_expiry(), fx::sender_proof(), loan_room(),
        option::none(), 0, 1, &c, sc.ctx(),
    ));
    abort 0
}

#[test, expected_failure(abort_code = 41_102, location = privacy_v3::membership)]
fun an_expired_pass_is_refused() {
    let sender = fx::sender_address();
    let mut sc = ts::begin(sender);
    membership::init_for_testing(sc.ctx());
    sc.next_tx(sender);
    let mut key = sc.take_shared<PassKey>();
    let mut cap = ts::take_from_address<PassAdminCap>(&sc, sender);
    membership::rotate(&mut cap, &mut key, fx::ax(), fx::ay());
    let mut c = clock::create_for_testing(sc.ctx());
    c.set_for_testing(fx::sender_expiry());
    membership::drop_for_testing(membership::from_proof(
        &key, fx::sender_tag(), fx::sender_expiry(), fx::sender_proof(), loan_room(),
        option::none(), 0, 1, &c, sc.ctx(),
    ));
    abort 0
}

#[test]
fun a_pass_one_millisecond_before_expiry_verifies() {
    let sender = fx::sender_address();
    let mut sc = ts::begin(sender);
    membership::init_for_testing(sc.ctx());
    sc.next_tx(sender);
    let mut key = sc.take_shared<PassKey>();
    let mut cap = ts::take_from_address<PassAdminCap>(&sc, sender);
    membership::rotate(&mut cap, &mut key, fx::ax(), fx::ay());
    let mut c = clock::create_for_testing(sc.ctx());
    c.set_for_testing(fx::sender_expiry() - 1);
    let m = membership::from_proof(
        &key, fx::sender_tag(), fx::sender_expiry(), fx::sender_proof(), loan_room(),
        option::none(), 0, 1, &c, sc.ctx(),
    );
    membership::consume(m);
    c.destroy_for_testing();
    ts::return_shared(key);
    ts::return_to_address(sender, cap);
    sc.end();
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun bump_epoch_revokes_a_pass_signed_under_the_old_epoch() {
    let sender = fx::sender_address();
    let mut sc = ts::begin(sender);
    membership::init_for_testing(sc.ctx());
    sc.next_tx(sender);
    let mut key = sc.take_shared<PassKey>();
    let mut cap = ts::take_from_address<PassAdminCap>(&sc, sender);
    membership::rotate(&mut cap, &mut key, fx::ax(), fx::ay());
    membership::bump_epoch(&cap, &mut key);
    assert!(key.epoch() == 1);
    let mut c = clock::create_for_testing(sc.ctx());
    c.set_for_testing(NOW);
    membership::drop_for_testing(membership::from_proof(
        &key, fx::sender_tag(), fx::sender_expiry(), fx::sender_proof(), loan_room(),
        option::none(), 0, 1, &c, sc.ctx(),
    ));
    abort 0
}

#[test]
fun the_same_commitment_keeps_its_tag_after_the_epoch_bump() {
    let sender = fx::sender_address();
    let mut sc = ts::begin(sender);
    membership::init_for_testing(sc.ctx());
    sc.next_tx(sender);
    let mut key = sc.take_shared<PassKey>();
    let mut cap = ts::take_from_address<PassAdminCap>(&sc, sender);
    membership::rotate(&mut cap, &mut key, fx::ax(), fx::ay());
    let mut c = clock::create_for_testing(sc.ctx());
    c.set_for_testing(NOW);
    let m0 = membership::from_proof(
        &key, fx::sender_tag(), fx::sender_expiry(), fx::sender_proof(), loan_room(),
        option::none(), 0, 1, &c, sc.ctx(),
    );
    let (tag0, _) = membership::consume(m0);
    membership::bump_epoch(&cap, &mut key);
    let m1 = membership::from_proof(
        &key, fx::epoch1_tag(), fx::epoch1_expiry(), fx::epoch1_proof(), loan_room(),
        option::none(), 0, 1, &c, sc.ctx(),
    );
    let (tag1, _) = membership::consume(m1);
    assert!(tag0 == tag1);
    c.destroy_for_testing();
    ts::return_shared(key);
    ts::return_to_address(sender, cap);
    sc.end();
}

#[test, expected_failure(abort_code = 41_104, location = privacy_v3::membership)]
fun a_non_canonical_tag_is_refused() {
    opened_fail!(fx::sender_address(), |sc, key, _cap, c| {
        membership::drop_for_testing(membership::from_proof(
            key, domains::r(), fx::sender_expiry(), fx::sender_proof(), loan_room(),
            option::none(), 0, 1, c, sc.ctx(),
        ));
    })
}

#[test, expected_failure(abort_code = 41_106, location = privacy_v3::membership)]
fun a_non_canonical_n0_is_refused() {
    opened_fail!(STRANGER, |sc, key, _cap, c| {
        membership::drop_for_testing(membership::from_proof(
            key, fx::spend_tag(), fx::spend_expiry(), fx::spend_proof(), loan_room(),
            option::some(fx::n0() + domains::r()), 0, 2, c, sc.ctx(),
        ));
    })
}

#[test, expected_failure(abort_code = 41_103, location = privacy_v3::membership)]
fun rotating_to_the_neutral_point_is_refused() {
    let mut sc = ts::begin(@0xA);
    membership::init_for_testing(sc.ctx());
    sc.next_tx(@0xA);
    let mut key = sc.take_shared<PassKey>();
    let mut cap = ts::take_from_address<PassAdminCap>(&sc, @0xA);
    membership::rotate(&mut cap, &mut key, 0, 1);
    abort 0
}

#[test, expected_failure(abort_code = 41_103, location = privacy_v3::membership)]
fun rotating_above_the_field_is_refused() {
    let mut sc = ts::begin(@0xA);
    membership::init_for_testing(sc.ctx());
    sc.next_tx(@0xA);
    let mut key = sc.take_shared<PassKey>();
    let mut cap = ts::take_from_address<PassAdminCap>(&sc, @0xA);
    membership::rotate(&mut cap, &mut key, domains::r(), 1);
    abort 0
}

#[test]
fun the_neutral_point_is_on_the_curve_and_the_origin_is_not() {
    assert!(membership::on_curve_for_testing(0, 1));
    assert!(!membership::on_curve_for_testing(0, 0));
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun a_spend_credential_is_refused_by_consume() {
    let m = membership::mint_for_testing(1, loan_room(), 2, 0, option::some(1), 0);
    membership::consume(m);
    abort 0
}
