/// Admin-set Groth16 keys for kinds 10 (JS4), 11 (DEP) and 12 (JS4C).
/// TESTNET-DEV single-party. NOT A CEREMONY. NOT FOR VALUE.
/// E-19 asks for compile-time constants. The A06 task stores a versioned config object
/// instead, because the ceremony keys are not final and ptau/zkey files stay out of git.
module essey_v4_pool::pool_vk;

use sui::groth16::{Self, PreparedVerifyingKey};
use sui::hash::blake2b256;

const KIND_JS4: u8 = 10;
const KIND_DEP: u8 = 11;
const KIND_JS4C: u8 = 12;

const E_VK_KIND: u64 = 41_013;

public struct VerifyingKey has key {
    id: UID,
    kind: u8,
    version: u64,
    vk_hash: vector<u8>,
    pvk: PreparedVerifyingKey,
}

public fun kind_js4(): u8 { KIND_JS4 }

public fun kind_dep(): u8 { KIND_DEP }

public fun kind_js4c(): u8 { KIND_JS4C }

public(package) fun issue(kind: u8, vk_bytes: vector<u8>, ctx: &mut TxContext): VerifyingKey {
    assert!(kind == KIND_JS4 || kind == KIND_DEP || kind == KIND_JS4C, E_VK_KIND);
    VerifyingKey {
        id: object::new(ctx),
        kind,
        version: 1,
        vk_hash: blake2b256(&vk_bytes),
        pvk: groth16::prepare_verifying_key(&groth16::bn254(), &vk_bytes),
    }
}

public(package) fun replace(vk: &mut VerifyingKey, vk_bytes: vector<u8>) {
    vk.pvk = groth16::prepare_verifying_key(&groth16::bn254(), &vk_bytes);
    vk.vk_hash = blake2b256(&vk_bytes);
    vk.version = vk.version + 1;
}

public fun kind(vk: &VerifyingKey): u8 { vk.kind }

public fun version(vk: &VerifyingKey): u64 { vk.version }

public fun vk_hash(vk: &VerifyingKey): vector<u8> { vk.vk_hash }

public(package) fun pvk(vk: &VerifyingKey): PreparedVerifyingKey { vk.pvk }

public(package) fun share(vk: VerifyingKey) {
    transfer::share_object(vk);
}

/// One Groth16 check. A06 entries call this at most once (SP-07: one or two verifies
/// sit at about 1,000,000 MIST; A §9 caps a transaction at 5,000,000 MIST and 2 verifies).
public(package) fun verify(
    pvk: &PreparedVerifyingKey,
    pubs: vector<u8>,
    proof: vector<u8>,
): bool {
    groth16::verify_groth16_proof(
        &groth16::bn254(),
        pvk,
        &groth16::public_proof_inputs_from_bytes(pubs),
        &groth16::proof_points_from_bytes(proof),
    )
}
