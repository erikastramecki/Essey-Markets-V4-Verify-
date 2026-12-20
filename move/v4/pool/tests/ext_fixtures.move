/// GENERATED on the burst server. Key: `/srv/essey/swarm/logs/S2a/gen-echo-fixtures.sh` (2026-11-10).
/// Proofs: `/srv/essey/swarm/logs/A07-r2/gen-echo-fixtures.mjs` (2026-11-11), for the nine-term hCtx.
/// TEST-ONLY single-party dev key. Echo5 is NOT JS4: five public inputs in `pool::joinsplit`'s
/// pack order (root, n0, n1, hOut, hCtx) and no join-split logic. It exists so pool tests can run
/// a real `sui::groth16` check over the inputs Move derives. Arkworks-compressed bytes.
#[test_only]
module essey_v4_pool::ext_fixtures;

public fun vk_echo5(): vector<u8> { x"57ecbed593db3e6e0a3005547ea0d531fea480cae1bc8939a90c9e5265c1e0936cf0788f9cb5081cd2773324f11690b95060d8f24b2ca60dd5f5b0125a1d3f2f08851ea8cd324172688d3549fb4a7d4a3769e9ba56f6de2094750b18ed6c641eedf692d95cbdde46ddda5ef7d422436779445c5e66006a42761e1f12efde0018c212f3aeb785e49712e7a9353349aaf1255dfb31b7bf60723a480d9293938e1965a08f6ab423be6449be0c0cf5212a3af7e8ab441a0a6d4d78e7cb0ec2ca2d26b6c41d94b95f766d13a21690d59c59dda72a14293dd4d85781ef2fb41fd093a706000000000000002e7161287667b4ee52764389b7a332b7574115828270e20d469a069ad945c7a695e174cb2ba5d6fa15fd9e9e90f7bbe37d5095bc12bba6ecbf282e4b526fc02a2f9cbff7de522363788f38d60fc6e7790d9226decc1f560ffbc7de6c9df2138a87e4f00abb6f4f278ad0c0d3d9c7da0bc4b184df35162a5568ff70cd39ac1e2a1c8eb3bc495afe9a074cead7de935272c2b0c43f1910a8277424d336c425c389c5890f1adadcacb0cd6602a4c8dd6d5fd6d4403cf709b2a177cd5407b3cabc1f" }
/// recipient 0xF2E5, relayer 0xE1A7, fee 0, amount 400, nullifiers 20 and 21.
public fun proof_withdraw(): vector<u8> { x"559638abd892a52c4f5e5a93c5051699b17059fce7d96b0e09230db36432a509c0c2fa59424b990d373491d446a70c8d8fbf9685b3abc91aad8698472896ed1616cf8b0b0e94ee3020c0acab52d6b07e8a5efefea99bdf33d04bc6bdbecd8b04585337d0c6b64ecadbc9c30de7fd78da39ea618d78cb9c57ce9bc1690ae6c49b" }
/// recipient 0xff..ff, otherwise as `proof_withdraw`.
public fun proof_withdraw_above_r(): vector<u8> { x"956afbe44f97ae86af6f6d4f7dbcdbb95a08c4039328f576a155d201b2a3da1b164094d42dd5cd7e86e59fa60ede2248f8f33a54eca3952c47be9e3055bcba07c4d592fc07f6d7a1037aaabf96122b968d7a1a48167954eece943eb60c7e6f0228bf7748af024ce7d3c8294a3d3f92e7326ba7b686b5ca38078d765bb7e78b8a" }
/// relayer 0xE1A7, fee 0, nullifiers 10 and 11.
public fun proof_transfer(): vector<u8> { x"aa69c008cd1a428fac87f5ad6fee2d6aa0e3d6229535a7e3df94dccd3aa4eea09a242972ef0a54c8f6684637c12052905a40b826425e9ef93a706d534a295811d5ef2a2149ac882363681a3aefa50b855ba06e7164c295d1abc735783f0648a4efac2d11e5ae0e705fcc7119e628ffc6f470be104c8a78fd7109783a14ec43a0" }
