/// GENERATED 2026-12-10 by the caps stream 2 scratch script `gen.mjs` (not in the repo). TEST-ONLY single-party
/// dev key, NOT A CEREMONY, NOT FOR VALUE, and NOT the JS4C key: Echo5 has five public inputs in
/// `pool::joinsplit2`'s pack order (root, n0, n1, hOut, hCtx2) and no join-split logic. The proofs were made
/// over values derived outside Move (circomlibjs Poseidon, keccak ext hash), so `sui::groth16` checks what
/// `transfer2` derives against them. The zkey was deleted. r1cs sha256
/// a50696bf5c7c13ce6dcdf4d39e11d1c8b037b6c716453086139bc006991e54aa.
/// Each proof: relayer 0xE1A7, nullifiers 10 and 11, leaves 4..7, eph 1 and 2, fee_ct 3, the harness fee
/// commit at version 1, now_s 1_794_000_000, cap_ct 201 and 202.
#[test_only]
module essey_v4_pool::js2_echo_fixtures;

public fun vk_echo5(): vector<u8> { x"c7e253d6dbb0b365b15775ae9f8aa0ffcc1c8cde0bd7a4e8c0b376b0d92952a444d2615ebda233e141f4ca0a1270e1269680b20507d55f6872540af6c1bc2424dba1298a9727ff392b6f7f48b3e88e20cf925b7024be9992d3bbfae8820a0907edf692d95cbdde46ddda5ef7d422436779445c5e66006a42761e1f12efde0018c212f3aeb785e49712e7a9353349aaf1255dfb31b7bf60723a480d9293938e19f3e90c3092f062c62babd7ca9152cda75bbbd134cafe24937c5586be06b33904c5a34058c8c605eafab083ae0bd4be33ab4316e27ac34ca401098b184ab3e62e0600000000000000bf4080073320a99f72174c6a1475d97d1d2940fa2d8711039564af90fd97b62ecdd4790d3adc23cbdfeed2ee938ffee06ab235eb684bd986be3a38585d624d13eace2ff4545fcd7907d0d9072b2c6dfde2b351f75aa67e720abd55f1158bccae186950e380bf2794d1408ee6aa848ed4158a07f0d39be0674d1a0e8a48ca75ac6f54d25bf33a119091317e612d69429e33ca2c8ac91809b7334750ca53b629952d75bed23409494b3697c1d1657632ced1d6cb29fa9ee6773f93fe91c4b20a08" }
/// relayer fee 0.
public fun proof_fee0(): vector<u8> { x"6fde3a1d8ae9b6de7c3f28b3a0bd540b1d9d27e59ac48f14a216c2150cad7b82408c90fe07653cc1e3d74cdab4b45ddd0d07ee5c58c7f0acd3cc0e96b02b9e07e44bc7adcbc9a0d09805f020d75406383761fb9be7e7577ba2c95a998f6c132ec02be69e7cb50c5da1c5e6cb336e61110e6dfe1ce15d060d6e5e9faf93113217" }
public fun h_ctx_fee0(): u256 { 16413668327084683427480992446034767564412146736150944010951847167679561402539 }
/// relayer fee 7.
public fun proof_fee7(): vector<u8> { x"7d0057529914058d5986064ddd9f198d05f7062636c227b62d5d4bdbd6f7ba1a862750297ee27258890c10110b5a8cfac8815cd497e97722b4ecf4be375ba00aee7ab19bf9facfca8c90872541dcda956e2e55803f6242bd5ef7b36833675311af002d2a46afd78f2d8b29a3e32ce30e2ac4214f0f1f74da6cd7a87fff56c70f" }
public fun h_ctx_fee7(): u256 { 19648476821246618478533056783532905629941877378376752396933526788150755613585 }
