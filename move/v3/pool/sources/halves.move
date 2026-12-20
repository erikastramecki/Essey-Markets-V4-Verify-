/// A Sui id is 32 bytes and can sit above the BN254 scalar, so a circuit takes it as two
/// 128-bit big-endian halves. The prover splits the same way.
module privacy_v3::halves;

const E_BAD_LENGTH: u64 = 1;

/// `(lo, hi)`: `lo` is the bottom 16 bytes, `hi` the top 16, both big-endian.
public fun split(bytes: &vector<u8>): (u256, u256) {
    assert!(bytes.length() == 32, E_BAD_LENGTH);
    (be16(bytes, 16), be16(bytes, 0))
}

fun be16(bytes: &vector<u8>, from: u64): u256 {
    let mut acc = 0u256;
    let mut i = from;
    while (i < from + 16) {
        acc = (acc << 8) + (bytes[i] as u256);
        i = i + 1;
    };
    acc
}

#[test_only]
public fun bad_length_for_testing(): u64 { E_BAD_LENGTH }
