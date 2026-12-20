/// The universal action circuit's verifying key. TEST-ONLY: "ESSEY V4 TESTNET TEST-ONLY — NOT A CEREMONY", one
/// single-party setup, testnet only; hashes in V4-TESTNET-NOTES.md. Mainnet needs the real ceremony key.
module essey_v4::loan_action_vk;

use sui::groth16;

const VK_LOAN_ACTION: vector<u8> = x"c7e253d6dbb0b365b15775ae9f8aa0ffcc1c8cde0bd7a4e8c0b376b0d92952a444d2615ebda233e141f4ca0a1270e1269680b20507d55f6872540af6c1bc2424dba1298a9727ff392b6f7f48b3e88e20cf925b7024be9992d3bbfae8820a0907edf692d95cbdde46ddda5ef7d422436779445c5e66006a42761e1f12efde0018c212f3aeb785e49712e7a9353349aaf1255dfb31b7bf60723a480d9293938e19bbcc2a7ea783ed0775750454a68da9246e18ee58ca991ba89fd86638a87570292835f8855ad7b255adeccdd4d08411a323bb1bcc159cb0cba8505043b42d0a04080000000000000021aadf22e324382d7059ee6160ebab9e7389afe4aeddeba8cec7e71cf4c285211018c10b8b6effe3937c82c39f5b1ed4b3e8b66e53e45038dc534be643429f0459a627f6cdf66eeab9d7fb3a794509543ace5179fea7ce4c71ed8a8c3bb4a0aaf7846e7743cdd50d1f696eb20c97fc379feb888d0cc495135ecb78c0649bf603ec3715056219d12101b422cfcb0d68276f3be03e204642e64cd3def6b8b8de826de70b56b53847e6a85ed126051a03c6bc2932def91adf1d4d9e8fa919db71a4d0616cc227de043c69d3d82122aef2c2c81cb48ba4a4dce4b46ff2d738cc06a8449f6bc67973b9402001649a9835478f78652e06c839f6f771f4ebe38adc228c";
const VK_LOAN_ACTION_HASH: vector<u8> = x"c7bdfe8eefef7a9320a2371cdc5054a759e08a09c04eafefed813c1c50535b8a";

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
