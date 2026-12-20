#[test_only]
module privacy_v3::z1_funds_read_tests;

use privacy_v3::funds_read_fixtures as fx;
use privacy_v3::funds_read_vk;
use privacy_v3::membership::{Self, SealContext};
use std::unit_test::assert_eq;
use sui::bcs;

const BIG_NONCE: u256 = 1606938044258990275541962092341162602522202993782792835301383;

fun seal_of(viewer: address): SealContext {
    membership::seal_listing(object::id_from_address(fx::kit_room()), viewer)
}

fun build(root: u256, fee_commit: u256, viewer: address, nonce: u256): vector<u8> {
    let (lo, hi) = membership::funds_bind(&seal_of(viewer), nonce);
    let mut out = bcs::to_bytes(&root);
    out.append(bcs::to_bytes(&fee_commit));
    out.append(bcs::to_bytes(&lo));
    out.append(bcs::to_bytes(&hi));
    out
}

#[test]
fun the_funds_bind_matches_the_ref_vector_of_lane_c4() {
    let (lo, hi) = membership::funds_bind(&seal_of(@0xb0b), 7);
    assert_eq!(lo, 309132937467283599498013464971034762823);
    assert_eq!(hi, 116761405091337678761949364595234079449);
}

#[test]
fun the_funds_bind_moves_with_the_nonce_and_the_viewer() {
    let (lo, hi) = membership::funds_bind(&seal_of(@0xb0b), 8);
    assert_eq!(lo, 291480163817298745397749230299455042170);
    assert_eq!(hi, 281866061938231990177742533746855632932);
    let room = object::id_from_address(@0xabababababababababababababababababababababababababababababababab);
    let viewer = @0x0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c;
    let (lo, hi) = membership::funds_bind(&membership::seal_listing(room, viewer), 5);
    assert_eq!(lo, 268555316624067959712679515137205783256);
    assert_eq!(hi, 172672802060717264308087218518778683694);
    let (lo, hi) = membership::funds_bind(&membership::seal_listing(room, viewer), BIG_NONCE);
    assert_eq!(lo, 188906539977930382189909936533157324963);
    assert_eq!(hi, 160563596730171392377416246449213526941);
    let other = @0x0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d;
    let (lo, hi) = membership::funds_bind(&membership::seal_listing(room, other), 5);
    assert_eq!(lo, 125842751436956972076945379348987030031);
    assert_eq!(hi, 335923132533122395604678408987227323364);
}

#[test]
fun the_key_is_kind_31_and_its_hash_is_pinned() {
    assert_eq!(funds_read_vk::kind(), 31);
    assert_eq!(sui::hash::blake2b256(&funds_read_vk::vk()), funds_read_vk::vk_hash());
}

#[test]
fun p3_the_main_proof_verifies() {
    assert!(funds_read_vk::verify(fx::main_publics(), fx::main_proof()));
}

#[test]
fun p4_the_move_build_equals_the_fixture_publics() {
    assert_eq!(build(fx::main_root(), fx::main_fee_commit(), fx::kit_viewer(), fx::nonce()), fx::main_publics());
}

#[test]
fun p5_swapped_halves_fail() {
    let (lo, hi) = membership::funds_bind(&seal_of(fx::kit_viewer()), fx::nonce());
    let mut pubs = bcs::to_bytes(&fx::main_root());
    pubs.append(bcs::to_bytes(&fx::main_fee_commit()));
    pubs.append(bcs::to_bytes(&hi));
    pubs.append(bcs::to_bytes(&lo));
    assert!(!funds_read_vk::verify(pubs, fx::main_proof()));
}

#[test]
fun p6_each_other_proof_fails_against_main() {
    let main = build(fx::main_root(), fx::main_fee_commit(), fx::kit_viewer(), fx::nonce());
    assert!(!funds_read_vk::verify(main, fx::other_nonce_proof()));
    assert!(!funds_read_vk::verify(main, fx::other_viewer_proof()));
    assert!(!funds_read_vk::verify(main, fx::other_cfg_proof()));
    let own = build(fx::main_root(), fx::main_fee_commit(), fx::kit_viewer(), fx::nonce() + 1);
    assert!(funds_read_vk::verify(own, fx::other_nonce_proof()));
    let own = build(fx::main_root(), fx::main_fee_commit(), fx::other_viewer(), fx::nonce());
    assert!(funds_read_vk::verify(own, fx::other_viewer_proof()));
    let own = build(fx::main_root(), fx::other_cfg_fee_commit(), fx::kit_viewer(), fx::nonce());
    assert!(funds_read_vk::verify(own, fx::other_cfg_proof()));
}
