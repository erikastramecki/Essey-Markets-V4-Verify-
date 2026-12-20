#[test_only]
module essey_v4_pool::z1_funds_read_tests;

use essey_v4_pool::funds_read_fixtures as fx;
use essey_v4_pool::funds_read_vk;
use std::unit_test::assert_eq;

#[test]
fun the_key_is_kind_31_and_its_hash_is_pinned() {
    assert_eq!(funds_read_vk::kind(), 31);
    assert_eq!(sui::hash::blake2b256(&funds_read_vk::vk()), funds_read_vk::vk_hash());
}

#[test]
fun p3_the_main_proof_verifies() {
    assert!(funds_read_vk::verify(fx::main_publics(), fx::main_proof()));
}

/// Publics are four 32-byte lanes: root, fee_commit, bind_lo, bind_hi.
#[test]
fun p5_swapped_halves_fail() {
    let main = fx::main_publics();
    let mut pubs = vector::tabulate!(64, |i| main[i]);
    pubs.append(vector::tabulate!(32, |i| main[96 + i]));
    pubs.append(vector::tabulate!(32, |i| main[64 + i]));
    assert!(!funds_read_vk::verify(pubs, fx::main_proof()));
}

#[test]
fun p6_each_other_proof_fails_against_main() {
    let main = fx::main_publics();
    assert!(!funds_read_vk::verify(main, fx::other_nonce_proof()));
    assert!(!funds_read_vk::verify(main, fx::other_viewer_proof()));
    assert!(!funds_read_vk::verify(main, fx::other_cfg_proof()));
    assert!(funds_read_vk::verify(fx::other_nonce_publics(), fx::other_nonce_proof()));
    assert!(funds_read_vk::verify(fx::other_viewer_publics(), fx::other_viewer_proof()));
    assert!(funds_read_vk::verify(fx::other_cfg_publics(), fx::other_cfg_proof()));
}
