#[test_only]
/// Proofs come from the TEST-ONLY setup ("ESSEY V4 TESTNET TEST-ONLY — NOT A CEREMONY"), made at `NOW` for
/// `PROOF_ROOM`, domain SENDER, issuer epoch 3: Alice at the far and the near horizon, Bob at the far one.
module essey_v4_membership::membership_tests;

use essey_v4_membership::membership::{Self, Membership, PassAdminCap, PassKey};
use sui::bcs;
use sui::clock::{Self, Clock};
use sui::hash::blake2b256;
use sui::test_scenario::{Self as ts, Scenario};

const ADMIN: address = @0xAD;
const ROOM: address = @0xA11CE;
const NOW: u64 = 1_796_256_123_456;
const R: u256 = 21888242871839275222246405745257275088548364400416034343698204186575808495617;
const BASE8_X: u256 = 5299619240641551281634865583518297030282874472190772894086521144482721001553;
const BASE8_Y: u256 = 16950150798460657717958625567821834550301663161624707787222815936182638968203;

const PROOF_ROOM: address = @0x1111111111111111111111111111111111111111111111111111111111111111;
const ALICE: address = @0xa1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1;
const BOB: address = @0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0;
const ISSUER_AX: u256 = 4044393282578688582896187440332443375392492214705434598936990660961068722040;
const ISSUER_AY: u256 = 4862644268749425810567793658630502670008545397818408317392674122665460786971;
const ISSUER_EPOCH: u64 = 3;
const ALICE_TAG: u256 = 7273050667856443520046357805071157321757404360842462795007213549511005745358;
const BOB_TAG: u256 = 11863831161791255724364663639199503090317841797517732468298614780569657652735;
const ALICE_FAR: vector<u8> =
    x"4d8dbaf44a7f596528f2fab4e0034115294aed798d8485186e8487e2fde852004662f736ef83b0fe2ec6e38d7b6c5f0a4961fa05e06319fd1d262b5e32809b11267cae3551f63b95262f70e820d44f4323ea0a6d5c3e7c3362d14f61f80558869247115f19dd1af1bf98f50278dfdddae254a56cc33d5555bf633626d2d1ca1f";
const ALICE_NEAR: vector<u8> =
    x"e195ffcdbd500aad39d87c357b52dcbb04d6a7aac6aec44cafe701c1cbd9ee18d297451f271c5c5cd006de7e277afe3a054e505e95a82c4d7bda03d0f67081108b7e2b2418f510497a251704118b70e992636793a76397dbcf07fb080bcc8786c4d8d73fac89fab456a979c40efda735590b929740613378823256b0cc79fca5";
const BOB_FAR: vector<u8> =
    x"60bc6a240067cd2c6689d8a9f66e3af38bac7b26073bafbb6e42e4d798afeea5da523e87ac202838e0898a09d036f6ee0a9ea6e38dc455c7e0325cebc749b02394fd816e286d43e85b24c18d1c42951c10f892c78dfb2efd50464b5a1cb3eb9610641f68b605a817a99f987cc150703abc0318d2612cee8d1e2b685f3a880c24";

public struct World {
    sc: Scenario,
    cap: PassAdminCap,
    key: PassKey,
    clock: Clock,
}

fun open(): World {
    let mut sc = ts::begin(ADMIN);
    membership::init_for_testing(sc.ctx());
    sc.next_tx(ADMIN);
    let cap = ts::take_from_address<PassAdminCap>(&sc, ADMIN);
    let key = sc.take_shared<PassKey>();
    let mut clock = clock::create_for_testing(sc.ctx());
    clock.set_for_testing(NOW);
    World { sc, cap, key, clock }
}

fun close(w: World) {
    let World { sc, cap, key, clock } = w;
    clock.destroy_for_testing();
    ts::return_shared(key);
    ts::return_to_address(ADMIN, cap);
    sc.end();
}

fun keyed(): World {
    let mut w = open();
    membership::rotate(&mut w.cap, &mut w.key, ISSUER_AX, ISSUER_AY);
    ISSUER_EPOCH.do!(|_| membership::bump_epoch(&w.cap, &mut w.key));
    w
}

fun admit(w: &mut World, sender: address, tag: u256, proof: vector<u8>): Membership {
    w.sc.next_tx(sender);
    let room = object::id_from_address(PROOF_ROOM);
    membership::from_proof(&w.key, tag, proof, room, option::none(), 0, membership::domain_sender(), &w.clock, w.sc.ctx())
}

fun admits(sender: address, tag: u256, proof: vector<u8>) {
    let mut w = keyed();
    let (got_tag, room) = membership::consume(admit(&mut w, sender, tag, proof));
    assert!(got_tag == tag && room == object::id_from_address(PROOF_ROOM));
    close(w);
}

/// `ALICE_FAR` is a real proof, so a refusal here is the verifier's, not the point decoder's.
fun present(w: &mut World, tag: u256, n0: Option<u256>, nonce: u256, domain: u8) {
    let room = object::id_from_address(ROOM);
    let m = membership::from_proof(&w.key, tag, ALICE_FAR, room, n0, nonce, domain, &w.clock, w.sc.ctx());
    membership::drop_for_testing(m);
}

fun present_seal(w: &World, tag: u256, nonce: u256) {
    let seal = membership::seal_listing(object::id_from_address(ROOM), ADMIN);
    let m = membership::from_proof_seal(&w.key, tag, ALICE_FAR, seal, nonce, &w.clock);
    membership::drop_for_testing(m);
}

#[test]
fun vk_is_the_test_only_key() {
    assert!(membership::setup_test_only());
    assert!(blake2b256(&membership::vk_bytes()) == x"78a7b65e464aee5fb1a72d5482d80a94d4bf4ef45943f143982725d55257f932");
}

#[test]
fun alice_far_horizon_proof_admits() {
    admits(ALICE, ALICE_TAG, ALICE_FAR);
}

#[test]
fun alice_near_horizon_proof_admits() {
    admits(ALICE, ALICE_TAG, ALICE_NEAR);
}

#[test]
fun bob_proof_admits() {
    admits(BOB, BOB_TAG, BOB_FAR);
}

#[test, expected_failure(abort_code = 41_101, location = essey_v4_membership::membership)]
fun alice_proof_sent_by_bob_is_refused() {
    let mut w = keyed();
    membership::drop_for_testing(admit(&mut w, BOB, ALICE_TAG, ALICE_FAR));
    close(w);
}

#[test, expected_failure(abort_code = 41_101, location = essey_v4_membership::membership)]
fun alice_proof_with_tag_plus_one_is_refused() {
    let mut w = keyed();
    membership::drop_for_testing(admit(&mut w, ALICE, ALICE_TAG + 1, ALICE_FAR));
    close(w);
}

#[test, expected_failure(abort_code = 41_101, location = essey_v4_membership::membership)]
fun alice_proof_after_bump_epoch_is_refused() {
    let mut w = keyed();
    membership::bump_epoch(&w.cap, &mut w.key);
    membership::drop_for_testing(admit(&mut w, ALICE, ALICE_TAG, ALICE_FAR));
    close(w);
}

#[test, expected_failure(abort_code = 41_101, location = essey_v4_membership::membership)]
fun alice_proof_at_its_horizon_is_refused() {
    let mut w = keyed();
    w.clock.set_for_testing(1_796_263_200_000);
    membership::drop_for_testing(admit(&mut w, ALICE, ALICE_TAG, ALICE_FAR));
    close(w);
}

#[test]
fun horizons_are_the_end_of_this_hour_and_the_next() {
    let (near, far) = membership::horizons_for_testing(NOW);
    assert!(near == 1_796_259_600_000 && far == 1_796_263_200_000);
}

#[test]
fun a_clock_on_the_step_gets_the_next_step_never_itself() {
    let (near, far) = membership::horizons_for_testing(1_796_256_000_000);
    assert!(near == 1_796_259_600_000 && far == 1_796_263_200_000);
}

#[test]
fun the_last_millisecond_of_a_step_still_ends_at_that_step() {
    let (near, far) = membership::horizons_for_testing(1_796_255_999_999);
    assert!(near == 1_796_256_000_000 && far == 1_796_259_600_000);
}

#[test]
fun lanes_are_seven_little_endian_words_in_circuit_order() {
    let mut want = bcs::to_bytes(&11u256);
    want.append(bcs::to_bytes(&12u256));
    want.append(x"80566a39a2010000000000000000000000000000000000000000000000000000");
    want.append(bcs::to_bytes(&14u256));
    want.append(bcs::to_bytes(&15u256));
    want.append(bcs::to_bytes(&16u256));
    want.append(bcs::to_bytes(&17u256));
    assert!(want.length() == 224);
    assert!(membership::lanes_for_testing(11, 12, 1_796_259_600_000, 14, 15, 16, 17) == want);
}

#[test]
fun ctx_carries_the_v4_tag() {
    let room = object::id_from_address(ROOM);
    let bind = sui::address::to_bytes(@0xB0B);
    assert!(
        membership::context_for_testing(1, room, bind) ==
        10820200580822096488902431415534423903710046506338764355048095690788235220584,
    );
    assert!(
        membership::context_for_testing(2, room, bind) ==
        7629709992272453475215331826673744076297065241201753484754117167352558733746,
    );
}

#[test, expected_failure(abort_code = 41_104, location = essey_v4_membership::membership)]
fun tag_at_r_is_refused() {
    let mut w = open();
    present(&mut w, R, option::none(), 0, membership::domain_sender());
    close(w);
}

#[test, expected_failure(abort_code = 41_107, location = essey_v4_membership::membership)]
fun nonce_at_r_is_refused() {
    let mut w = open();
    present(&mut w, 1, option::none(), R, membership::domain_sender());
    close(w);
}

#[test, expected_failure(abort_code = 41_105, location = essey_v4_membership::membership)]
fun seal_domain_is_no_from_proof_domain() {
    let mut w = open();
    present(&mut w, 1, option::none(), 0, 4);
    close(w);
}

#[test, expected_failure(abort_code = 41_105, location = essey_v4_membership::membership)]
fun spend_without_n0_is_refused() {
    let mut w = open();
    present(&mut w, 1, option::none(), 0, membership::domain_spend());
    close(w);
}

#[test, expected_failure(abort_code = 41_106, location = essey_v4_membership::membership)]
fun spend_n0_at_r_is_refused() {
    let mut w = open();
    present(&mut w, 1, option::some(R), 0, membership::domain_spend());
    close(w);
}

#[test, expected_failure(abort_code = 41_105, location = essey_v4_membership::membership)]
fun sender_with_n0_is_refused() {
    let mut w = open();
    present(&mut w, 1, option::some(5), 0, membership::domain_sender());
    close(w);
}

#[test, expected_failure(abort_code = 41_108, location = essey_v4_membership::membership)]
fun keeper_domain_on_a_member_key_is_refused() {
    let mut w = open();
    present(&mut w, 1, option::none(), 0, membership::domain_keeper());
    close(w);
}

#[test, expected_failure(abort_code = 41_101, location = essey_v4_membership::membership)]
fun a_proof_for_another_statement_is_refused() {
    let mut w = open();
    present(&mut w, 1, option::none(), 0, membership::domain_sender());
    close(w);
}

#[test, expected_failure(abort_code = 41_101, location = essey_v4_membership::membership)]
fun a_proof_for_another_statement_is_refused_for_spend() {
    let mut w = open();
    present(&mut w, 1, option::some(5), 0, membership::domain_spend());
    close(w);
}

#[test, expected_failure(abort_code = 41_104, location = essey_v4_membership::membership)]
fun seal_tag_at_r_is_refused() {
    let w = open();
    present_seal(&w, R, 1);
    close(w);
}

#[test, expected_failure(abort_code = 41_107, location = essey_v4_membership::membership)]
fun seal_nonce_at_r_is_refused() {
    let w = open();
    present_seal(&w, 1, R);
    close(w);
}

#[test, expected_failure(abort_code = 41_101, location = essey_v4_membership::membership)]
fun a_proof_for_another_statement_is_refused_for_seal() {
    let w = open();
    present_seal(&w, 1, 1);
    close(w);
}

#[test, expected_failure(abort_code = 41_103, location = essey_v4_membership::membership)]
fun a_point_off_the_curve_is_no_issuer_key() {
    let mut w = open();
    membership::rotate(&mut w.cap, &mut w.key, 1, 1);
    close(w);
}

#[test, expected_failure(abort_code = 41_103, location = essey_v4_membership::membership)]
fun the_identity_is_no_issuer_key() {
    let mut w = open();
    membership::rotate(&mut w.cap, &mut w.key, 0, 1);
    close(w);
}

#[test, expected_failure(abort_code = 41_109, location = essey_v4_membership::membership)]
fun a_member_issuer_key_negated_is_no_keeper_key() {
    let mut w = open();
    membership::rotate(&mut w.cap, &mut w.key, BASE8_X, BASE8_Y);
    let keeper_id = membership::new_pass_key(&w.cap, membership::role_keeper(), w.sc.ctx());
    w.sc.next_tx(ADMIN);
    let mut keeper = ts::take_shared_by_id<PassKey>(&w.sc, keeper_id);
    membership::rotate(&mut w.cap, &mut keeper, R - BASE8_X, BASE8_Y);
    ts::return_shared(keeper);
    close(w);
}

const NEW_ADMIN: address = @0xB055;

public struct Vault has key { id: UID, cap: PassAdminCap }

#[test]
fun a_new_key_is_at_this_code_version_and_admits() {
    let mut w = keyed();
    assert!(membership::code_version(&w.key) == 1);
    membership::drop_for_testing(admit(&mut w, ALICE, ALICE_TAG, ALICE_FAR));
    let keeper_id = membership::new_pass_key(&w.cap, membership::role_keeper(), w.sc.ctx());
    w.sc.next_tx(ADMIN);
    let keeper = ts::take_shared_by_id<PassKey>(&w.sc, keeper_id);
    assert!(membership::code_version(&keeper) == 1);
    ts::return_shared(keeper);
    close(w);
}

#[test, expected_failure(abort_code = 41_112, location = essey_v4_membership::membership)]
fun a_key_migrated_past_this_code_refuses_from_proof() {
    let mut w = keyed();
    membership::set_code_version_for_testing(&mut w.key, 2);
    membership::drop_for_testing(admit(&mut w, ALICE, ALICE_TAG, ALICE_FAR));
    close(w);
}

#[test, expected_failure(abort_code = 41_112, location = essey_v4_membership::membership)]
fun a_key_migrated_past_this_code_refuses_from_proof_seal() {
    let mut w = keyed();
    membership::set_code_version_for_testing(&mut w.key, 2);
    present_seal(&w, ALICE_TAG, 1);
    close(w);
}

#[test, expected_failure(abort_code = 41_112, location = essey_v4_membership::membership)]
fun a_key_migrated_past_this_code_refuses_rotate() {
    let mut w = open();
    membership::set_code_version_for_testing(&mut w.key, 2);
    membership::rotate(&mut w.cap, &mut w.key, ISSUER_AX, ISSUER_AY);
    close(w);
}

#[test, expected_failure(abort_code = 41_112, location = essey_v4_membership::membership)]
fun a_key_migrated_past_this_code_refuses_bump_epoch() {
    let mut w = open();
    membership::set_code_version_for_testing(&mut w.key, 2);
    membership::bump_epoch(&w.cap, &mut w.key);
    close(w);
}

#[test]
fun migrate_moves_an_older_key_to_this_code_version() {
    let mut w = keyed();
    membership::set_code_version_for_testing(&mut w.key, 0);
    membership::migrate(&w.cap, &mut w.key);
    assert!(membership::code_version(&w.key) == 1);
    membership::drop_for_testing(admit(&mut w, ALICE, ALICE_TAG, ALICE_FAR));
    membership::bump_epoch(&w.cap, &mut w.key);
    close(w);
}

#[test, expected_failure(abort_code = 41_112, location = essey_v4_membership::membership)]
fun migrate_on_a_key_at_this_code_version_aborts() {
    let mut w = open();
    membership::migrate(&w.cap, &mut w.key);
    close(w);
}

/// `store` lets the cap move by `public_transfer`; its issuer claims are dynamic fields of its UID and go with it.
#[test, expected_failure(abort_code = 41_109, location = essey_v4_membership::membership)]
fun a_publicly_transferred_cap_keeps_its_issuer_claims() {
    let World { mut sc, cap, mut key, clock } = open();
    let mut cap = cap;
    membership::rotate(&mut cap, &mut key, BASE8_X, BASE8_Y);
    transfer::public_transfer(cap, NEW_ADMIN);
    sc.next_tx(NEW_ADMIN);
    let mut cap = ts::take_from_address<PassAdminCap>(&sc, NEW_ADMIN);
    let keeper_id = membership::new_pass_key(&cap, membership::role_keeper(), sc.ctx());
    sc.next_tx(NEW_ADMIN);
    let mut keeper = ts::take_shared_by_id<PassKey>(&sc, keeper_id);
    membership::rotate(&mut cap, &mut keeper, BASE8_X, BASE8_Y);
    ts::return_shared(keeper);
    close(World { sc, cap, key, clock });
}

#[test]
fun a_cap_wrapped_in_another_object_still_signs_admin_calls() {
    let World { mut sc, cap, mut key, clock } = open();
    transfer::transfer(Vault { id: object::new(sc.ctx()), cap }, NEW_ADMIN);
    sc.next_tx(NEW_ADMIN);
    let Vault { id, mut cap } = ts::take_from_address<Vault>(&sc, NEW_ADMIN);
    id.delete();
    membership::rotate(&mut cap, &mut key, ISSUER_AX, ISSUER_AY);
    membership::bump_epoch(&cap, &mut key);
    assert!(membership::code_version(&key) == 1);
    close(World { sc, cap, key, clock });
}

#[test, expected_failure(abort_code = 41_112, location = essey_v4_membership::membership)]
fun a_key_at_an_older_code_version_refuses_admit_until_migrated() {
    let mut w = keyed();
    membership::set_code_version_for_testing(&mut w.key, 0);
    membership::drop_for_testing(admit(&mut w, ALICE, ALICE_TAG, ALICE_FAR));
    close(w);
}

#[test, expected_failure(abort_code = 41_112, location = essey_v4_membership::membership)]
fun a_key_at_an_older_code_version_refuses_bump_epoch_until_migrated() {
    let mut w = open();
    membership::set_code_version_for_testing(&mut w.key, 0);
    membership::bump_epoch(&w.cap, &mut w.key);
    close(w);
}
