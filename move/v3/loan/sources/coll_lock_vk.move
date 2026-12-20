/// GENERATED on the burst server by `circuits/v3/coll_lock/gen-move-fixtures.mjs`. Do not edit.
/// The collateral lock's verifying key, a compile-time constant (E-19).
/// Kind 16 is CollLock, r1cs sha256 2d5e7f7760b3c020f41eeb9d1dc3b65e2720a4ec939b02f4e5dee0a8cadf3ee3.
module essey_v3::coll_lock_vk;

use sui::groth16;

const KIND_COLL_LOCK: u8 = 16;

// TESTNET-DEV single-party. NOT A CEREMONY. NOT FOR VALUE.
const VK_COLL_LOCK: vector<u8> = x"c7e253d6dbb0b365b15775ae9f8aa0ffcc1c8cde0bd7a4e8c0b376b0d92952a444d2615ebda233e141f4ca0a1270e1269680b20507d55f6872540af6c1bc2424dba1298a9727ff392b6f7f48b3e88e20cf925b7024be9992d3bbfae8820a0907edf692d95cbdde46ddda5ef7d422436779445c5e66006a42761e1f12efde0018c212f3aeb785e49712e7a9353349aaf1255dfb31b7bf60723a480d9293938e1975f0208901894e2f35336aa7b12a0a1799676f2250bdb47d735c5e7f723ec8113951a22124e897ba5a39da631c088cbae607a5e32a126521831c3c9858930f820700000000000000df5ad05c3ef79928d1015e56ca85735979210fba65147a7fcc8943faf9dfb3a561167ac8a5f668b7ef8c16288901f3b798bd9effb5090590b2f4c5c87edf0b8abb261caeb87980916249a54b7eb833714e484f758b03f714469dffe3de7c240a754a189cb32b674d539deb3fba715a3c879a21e33c7eca0c50a290930205430fdf65fa1760318602ef14e2a06b36fdf1dddec04b38e59e5ab17a0a9005bac02ebf61905595b04a73352b58b49133e6ac76cebee803d80e74ab683f415c34c193dc52cb987228bb1246d6ab7e452ad4bf51b782195d26ccf9522770c8d6368da9";
/// blake2b256 of `VK_COLL_LOCK`.
const VK_COLL_LOCK_HASH: vector<u8> = x"d77dbb0442b5c41e64851d5ad5872cfef068240e3ef3013aff82ab23ad4be382";

public fun kind(): u8 { KIND_COLL_LOCK }

public fun vk_hash(): vector<u8> { VK_COLL_LOCK_HASH }

public(package) fun verify(publics: vector<u8>, proof: vector<u8>): bool {
    let vk = VK_COLL_LOCK;
    let pvk = groth16::prepare_verifying_key(&groth16::bn254(), &vk);
    groth16::verify_groth16_proof(
        &groth16::bn254(),
        &pvk,
        &groth16::public_proof_inputs_from_bytes(publics),
        &groth16::proof_points_from_bytes(proof),
    )
}

#[test_only]
public fun vk(): vector<u8> { VK_COLL_LOCK }
