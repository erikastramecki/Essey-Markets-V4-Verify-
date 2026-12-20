#[test_only]
module privacy_v3::halves_tests;

use privacy_v3::halves;
use privacy_v3::membership;
use std::unit_test::assert_eq;
use sui::address;
use sui::poseidon::poseidon_bn254;

#[test]
fun split_takes_the_top_and_bottom_sixteen_bytes() {
    let mut bytes = vector[];
    let mut i = 0u64;
    while (i < 32) {
        bytes.push_back((i as u8) + 1);
        i = i + 1;
    };
    let (lo, hi) = halves::split(&bytes);
    assert_eq!(hi, 0x0102030405060708090a0b0c0d0e0f10);
    assert_eq!(lo, 0x1112131415161718191a1b1c1d1e1f20);
}

fun id_of(v: u256): ID { object::id_from_address(address::from_u256(v)) }

#[test]
fun split_keeps_the_top_bit_of_a_room_at_or_above_2_255() {
    let v = (1u256 << 255) + (7 << 128) + 5;
    let (lo, hi) = halves::split(&id_of(v).to_bytes());
    assert_eq!(hi, (1 << 127) + 7);
    assert_eq!(lo, 5);
    assert_eq!((hi << 128) + lo, v);
}

#[test]
fun the_pass_context_folds_the_top_bit_of_the_room() {
    let v = (1u256 << 255) + (7 << 128) + 5;
    let bind = vector::tabulate!(32, |i| i as u8);
    let (bind_lo, bind_hi) = halves::split(&bind);
    let lifted = membership::context_for_testing(2, id_of(v), bind);
    assert_eq!(lifted, poseidon_bn254(&vector[2, 5, (1 << 127) + 7, bind_lo, bind_hi]));
    assert!(lifted != membership::context_for_testing(2, id_of((7 << 128) + 5), bind));
}

#[test, expected_failure(abort_code = 1, location = privacy_v3::halves)]
fun split_rejects_a_short_id() {
    let bytes = vector[1u8];
    halves::split(&bytes);
}
