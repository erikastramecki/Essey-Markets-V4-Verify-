/// `rows` against the values lane C3's `circuits/v3/sale_settle/ref.mjs` computed (`sale_fixtures`).
#[test_only]
module essey_v3_sale::rows_tests;

use essey_v3_config::domains;
use essey_v3_sale::rows;
use essey_v3_sale::sale_fixtures as fx;
use essey_v3_sale::sale_vk;
use std::unit_test::assert_eq;
use sui::hash::blake2b256;
use sui::poseidon::poseidon_bn254;

fun settle_out(o: vector<u256>): u256 {
    rows::fold_settle_out(o[0], o[1], o[2], o[3], o[4], o[5], o[6], o[7])
}

fun settle_ctx(enc_hash: u256): u256 {
    rows::fold_settle_ctx(fx::posted_commit(), fx::seller_commit(), fx::fee_commit(), fx::sale_key(), enc_hash)
}

fun encs(seed: u8): vector<vector<u8>> {
    vector[0x11u8, 0x22, 0x33, 0x44].map!(|b| vector::tabulate!(128, |_| b ^ seed))
}

#[test]
fun settle_digests_match_the_reference() {
    let want = fx::winner_publics();
    assert_eq!(settle_ctx(fx::enc_hash()), want[3]);
    assert_eq!(settle_out(fx::winner_outs()), want[4]);
    assert_eq!(settle_out(fx::second_bid_outs()), fx::second_bid_publics()[4]);
}

/// The circuit's VERSION is 4 (`sale_settle.circom` VERSION()); 3 is R1's.
#[test]
fun settle_ctx_leads_with_version_4() {
    let want = poseidon_bn254(&vector[
        4, fx::posted_commit(), fx::seller_commit(), fx::fee_commit(), fx::sale_key(), fx::no_relayer_field(), 0,
        fx::enc_hash(),
    ]);
    assert_eq!(settle_ctx(fx::enc_hash()), want);
}

/// A proof made for relayer 0xe1a7 has another hCtx, which `fold_settle_ctx` never builds.
#[test]
fun settle_ctx_carries_relayer_zero_and_fee_zero_as_constants() {
    assert_eq!(domains::addr_field(@0x0), fx::no_relayer_field());
    let e1a7 = poseidon_bn254(&vector[
        4, fx::posted_commit(), fx::seller_commit(), fx::fee_commit(), fx::sale_key(), fx::relayer_field(), 0,
        fx::enc_hash(),
    ]);
    assert_eq!(e1a7, fx::relayer_e1a7_publics()[3]);
    assert!(settle_ctx(fx::enc_hash()) != e1a7);
}

#[test]
fun settle_ctx_folds_the_ciphertext_hash_last() {
    assert_eq!(settle_ctx(fx::other_enc_hash()), fx::winner_other_encs_publics()[3]);
    assert!(settle_ctx(fx::other_enc_hash()) != settle_ctx(fx::enc_hash()));
}

/// The digest of the four ciphertexts is at least r (the generator checks), so `% r` is exercised.
#[test]
fun enc_hash_is_keccak256_of_the_bcs_bytes_mod_r_and_matches_the_reference() {
    let digest = sui::hash::keccak256(&sui::bcs::to_bytes(&encs(0)));
    let raw = sui::address::from_bytes(digest).to_u256();
    assert!(raw >= domains::r());
    assert_eq!(rows::enc_hash(&encs(0)), raw % domains::r());
    assert_eq!(rows::enc_hash(&encs(0)), fx::enc_hash());
    assert_eq!(rows::enc_hash(&encs(0x44)), fx::other_enc_hash());
}

#[test]
fun public_inputs_are_32_bytes_little_endian_in_order() {
    let b = rows::public_inputs_bytes(vector[1, 0x0203]);
    assert_eq!(b.length(), 64);
    assert_eq!(b[0], 1);
    assert_eq!(b[32], 3);
    assert_eq!(b[33], 2);
}

/// Kind 3 (Reclaim) left this package for the loan package's one `reclaim` entry (Z1 ruling Q2).
#[test]
fun vk_hashes_are_blake2b256_of_the_keys() {
    assert_eq!(blake2b256(&sale_vk::sale_settle_vk()), sale_vk::sale_settle_vk_hash());
    assert_eq!(sale_vk::kind_sale_settle(), 2);
    assert_eq!(blake2b256(&sale_vk::item_claim_vk()), sale_vk::item_claim_vk_hash());
    assert_eq!(sale_vk::kind_item_claim(), 4);
}
