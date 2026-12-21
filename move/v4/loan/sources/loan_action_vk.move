/// The universal action circuit's verifying key, eight publics. TEST-ONLY: "ESSEY V4 KEEPER-READ BRANCH KR2M TEST-ONLY —
/// NOT A CEREMONY", one single-party throwaway setup for this branch's tests; the testnet key (V4-TESTNET-NOTES.md)
/// folds seven. Mainnet needs the real ceremony key.
module essey_v4::loan_action_vk;

use sui::groth16;

const VK_LOAN_ACTION: vector<u8> = x"11a30983b07a89e16291e89677362f68c1a6de581ea2122f05b59bfad436238f8e81c31280ef81dbf0697b74b9f0335be6902f9fdc4816de3767dba898b5820a12d6b3938f0f11d830847e56ebf6eb57d797474b0e82ce5ceaa121571b6b899eedf692d95cbdde46ddda5ef7d422436779445c5e66006a42761e1f12efde0018c212f3aeb785e49712e7a9353349aaf1255dfb31b7bf60723a480d9293938e19ebdc949a7ec525caae9c76758d60eff9185467ca9344f853478c7b11f5a4eb0a1193a1df89057bed4b8160eed6b55a79af7df30ae66331b9d5c1caf8e25eeaa30900000000000000668fa0599f9c4959d98038069ed0f516216fb58f7c7e596f58554f8a2cab748e7c9bfa567748fbcb6386088544a953c7c62fa48ae84a1d440531853e9afa4b87a814871ae3cfc6d4cbbe956c5c0cc5af12365496ddc8aef699c67d88c315d8a6e19ccafb9e1885e59bde3d2bc51454b905aa8b4b6ab978479a0d38cd02f01e00e5e8bb3fab5b88616319c04ba2712a263b2e033adad4bb470bc6b6a78ecb9d0b642ba48b1470684000f9e915f922bc62842eebab7de85312d9c3352adf661d1281d6f17fc37a16226ffe587781619e4c31d9a01ac7ac11032215d15cd74063837df86d515a69cf85cc3ccb7c9ba085d94aceea6f0f2684a184900fcfb3bbd20c11191181f86b3601e772f6e36b29ced837b32073fe2960628e2e24d22e25980e";
const VK_LOAN_ACTION_HASH: vector<u8> = x"d245f485b92ba0761775a0f416c942b3af407bbd1214f440ecb2cf454cbbb43a";

const SETUP_TEST_ONLY: bool = true;

const E_NO_KEY: u64 = 47_040;

public fun setup_test_only(): bool { SETUP_TEST_ONLY }

public fun is_set(): bool {
    let vk = VK_LOAN_ACTION;
    !vk.is_empty()
}

public fun vk_hash(): vector<u8> { VK_LOAN_ACTION_HASH }

public(package) fun verify(publics: vector<u8>, proof: vector<u8>): bool {
    assert!(is_set(), E_NO_KEY);
    let vk = VK_LOAN_ACTION;
    let pvk = groth16::prepare_verifying_key(&groth16::bn254(), &vk);
    groth16::verify_groth16_proof(
        &groth16::bn254(),
        &pvk,
        &groth16::public_proof_inputs_from_bytes(publics),
        &groth16::proof_points_from_bytes(proof),
    )
}

#[test_only]
public fun code_no_key(): u64 { E_NO_KEY }
