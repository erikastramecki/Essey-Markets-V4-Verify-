/// GENERATED on the burst server by `circuits/v3/loan_repay/gen-move-fixtures.mjs`. Do not edit.
/// Kind 14 is LoanRepay, r1cs sha256 69b1ff6fc783ecd2986d9dc8e9c849c6737342e2060044c025539e93e9d5579c.
module essey_v3::loan_repay_vk;

use sui::groth16;

const KIND_LOAN_REPAY: u8 = 14;

// TESTNET-DEV single-party. NOT A CEREMONY. NOT FOR VALUE.
const VK_LOAN_REPAY: vector<u8> = x"c7e253d6dbb0b365b15775ae9f8aa0ffcc1c8cde0bd7a4e8c0b376b0d92952a444d2615ebda233e141f4ca0a1270e1269680b20507d55f6872540af6c1bc2424dba1298a9727ff392b6f7f48b3e88e20cf925b7024be9992d3bbfae8820a0907edf692d95cbdde46ddda5ef7d422436779445c5e66006a42761e1f12efde0018c212f3aeb785e49712e7a9353349aaf1255dfb31b7bf60723a480d9293938e198ec1f760e908ba0b61b8b8d0e16a2c65c00127eb0301b687006ee26e18143f2773a5545422998b33ef98a4641bc5898e0817791ad75781fc91ba0d89e03b2624090000000000000064df5b9aab77bcb0b58e6b895080edd4661c2c72d6e5992306fb984f22532881755ff6630ca0cd364f1967e8e37f8d307cdea1c37195a9659c7c2c9b45ce86258d70d710d15d6b1fb8ff6166827b750298bb337831dd93e0fb941717983eb2877cfddc42e819d434d7a3931e65151d6e445c386de3412799757be6d2318f8514fee5bc93d507337b18aee192459363440bbc16c50a213726c46819333ad78c28cd9d66bddca704055d872eda3b32c63ac7e692a1603ae883db95c8714e7bbaa0463d767f0f5f353698278a7866bf0276f0622010726da6908b1bfc3c2e290208165be4375181eced3aaad2566293eab5f2c30f516727a811041b97052e68359970b7bf9b327a3b37dd58b6ad5c4bf9c8a74c84e97714d4da365b66c5488ce883";
/// blake2b256 of `VK_LOAN_REPAY`.
const VK_LOAN_REPAY_HASH: vector<u8> = x"40ee152a0d71cbee2a2d70e71104096262d87dd6ab61ae415546eed878b895d1";

public fun kind(): u8 { KIND_LOAN_REPAY }

public fun vk_hash(): vector<u8> { VK_LOAN_REPAY_HASH }

public(package) fun verify(publics: vector<u8>, proof: vector<u8>): bool {
    let vk = VK_LOAN_REPAY;
    let pvk = groth16::prepare_verifying_key(&groth16::bn254(), &vk);
    groth16::verify_groth16_proof(
        &groth16::bn254(),
        &pvk,
        &groth16::public_proof_inputs_from_bytes(publics),
        &groth16::proof_points_from_bytes(proof),
    )
}

#[test_only]
public fun vk(): vector<u8> { VK_LOAN_REPAY }
