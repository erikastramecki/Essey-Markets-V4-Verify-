/// GENERATED on the burst server by `circuits/v3/reclaim_coll/gen-move-fixtures.mjs`. Do not edit.
/// The collateral reclaim's verifying key, a compile-time constant (E-19).
/// Kind 17 is ReclaimColl, r1cs sha256 46c8dd55dc8a038b0a1aa309d88c3f744be98d9df0645ba438d361748a9eda19.
module essey_v3::reclaim_coll_vk;

use sui::groth16;

const KIND_RECLAIM_COLL: u8 = 17;

// TESTNET-DEV single-party. NOT A CEREMONY. NOT FOR VALUE.
const VK_RECLAIM_COLL: vector<u8> = x"c7e253d6dbb0b365b15775ae9f8aa0ffcc1c8cde0bd7a4e8c0b376b0d92952a444d2615ebda233e141f4ca0a1270e1269680b20507d55f6872540af6c1bc2424dba1298a9727ff392b6f7f48b3e88e20cf925b7024be9992d3bbfae8820a0907edf692d95cbdde46ddda5ef7d422436779445c5e66006a42761e1f12efde0018c212f3aeb785e49712e7a9353349aaf1255dfb31b7bf60723a480d9293938e19778705278d18aca3a16cc22a8c18c0cf1917a101123913a43d09c2d57747c20eb9d04dcf50d0952a395ebe9b6fe371e0538ac45eb8169ac44b6092dece93e9900700000000000000d9a3d2bd34814cf157f4a67745bfd3edb191ddb34537dc7777a318dfbbd1221de1fdd25723e5aa64685bd28ff6968375f124e301ea297ec4e9680959b18f9c9dbc60b3ba0a387e7950cd8ab05fb7b4fbd4d6d4ab3d7bdd08e92ac3485c1210b0d3e61d8c286e53ff3b6ac609b9c14cf27b34aae392647275461fbb76e3f4a588acea55b59d3ddced4b4ca338f272f8a02366e6d32610bcbe9f4639c615c5749c364bcb0b60cf41e30eceb73740d69296a0313c3238b31f3306c5adc8a138162b83268017fac217ab5f299c931bb00b513040effdfa9df2f68c37d157b1aa2a2b";
/// blake2b256 of `VK_RECLAIM_COLL`.
const VK_RECLAIM_COLL_HASH: vector<u8> = x"cb743b6f8b1523a32f7c1f387c56fb52fb75211361c244c032787698332cb574";

public fun kind(): u8 { KIND_RECLAIM_COLL }

public fun vk_hash(): vector<u8> { VK_RECLAIM_COLL_HASH }

public(package) fun verify(publics: vector<u8>, proof: vector<u8>): bool {
    let vk = VK_RECLAIM_COLL;
    let pvk = groth16::prepare_verifying_key(&groth16::bn254(), &vk);
    groth16::verify_groth16_proof(
        &groth16::bn254(),
        &pvk,
        &groth16::public_proof_inputs_from_bytes(publics),
        &groth16::proof_points_from_bytes(proof),
    )
}

#[test_only]
public fun vk(): vector<u8> { VK_RECLAIM_COLL }
