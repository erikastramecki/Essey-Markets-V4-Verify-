/// GENERATED on the burst server by `circuits/v3/funds_read/gen-move-fixtures.mjs`. Do not edit.
/// The funds-read verifying key (PRV-22 a, Z1 freeze §3.9), a compile-time constant shared by the
/// request and listing Seal policies. Kind 31 is FundsRead, r1cs sha256 d88b2522d1cdb8a3538f8cd778ca3517b33f0fccb5c713bf74a235cb8e8d25e8.
/// Publics, in order: root, fee_commit, bind_lo, bind_hi (Z1 freeze §6.6).
module essey_v4_pool::funds_read_vk;

use sui::groth16;

const KIND_FUNDS_READ: u8 = 31;

// TESTNET-DEV single-party. NOT A CEREMONY. NOT FOR VALUE.
const VK_FUNDS_READ: vector<u8> = x"c7e253d6dbb0b365b15775ae9f8aa0ffcc1c8cde0bd7a4e8c0b376b0d92952a444d2615ebda233e141f4ca0a1270e1269680b20507d55f6872540af6c1bc2424dba1298a9727ff392b6f7f48b3e88e20cf925b7024be9992d3bbfae8820a0907edf692d95cbdde46ddda5ef7d422436779445c5e66006a42761e1f12efde0018c212f3aeb785e49712e7a9353349aaf1255dfb31b7bf60723a480d9293938e19fcb47125acc0064f26a86f5a3492bb550270f4346618788e971dd52120421d127b863ebd8975e0fa6b53f3ff4358a9b1cd774854ebd97fc537847f07eb86ac18050000000000000042a198b77ebf8086d72f458f4ed478afcb5a42f0481e889b2a6a1c9be1eaa91e93771229f7afcb3b53925bcc2862596a775e23442e01a0f6df322da14ebb0418f92cb5417a5457e10bfc25f59230c37269f443ffef50a40de4cf92396f42cc12365d78968ded2e875179a6537ac1c08c547de02c090be24bbe2f7ddcd4ff5ca7110d927b443bb09447aa8c6f18a33e910a036ee2d77822ca4453c00097d0c797";
/// blake2b256 of `VK_FUNDS_READ`.
const VK_FUNDS_READ_HASH: vector<u8> = x"9a47aedf29ce319c636a255ce02b47e63da541c71a454b78928d145437f957dc";

public fun kind(): u8 { KIND_FUNDS_READ }

public fun vk_hash(): vector<u8> { VK_FUNDS_READ_HASH }

public fun verify(publics: vector<u8>, proof: vector<u8>): bool {
    let vk = VK_FUNDS_READ;
    let pvk = groth16::prepare_verifying_key(&groth16::bn254(), &vk);
    groth16::verify_groth16_proof(
        &groth16::bn254(),
        &pvk,
        &groth16::public_proof_inputs_from_bytes(publics),
        &groth16::proof_points_from_bytes(proof),
    )
}

#[test_only]
public fun vk(): vector<u8> { VK_FUNDS_READ }
