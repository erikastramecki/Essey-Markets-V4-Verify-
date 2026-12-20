/// F9 (Seal set constants). The second set is five servers at threshold 3, the first three at threshold 2; each
/// getter returns exactly the list written here. Every id and key below was compared with its testnet KeyServer
/// object (the `pk` of its versioned dynamic field, read over testnet GraphQL 2026-12-17).
/// `set_keys` hands `outer` the first set for set 1 and the second for any other number.
module essey_v4_seal_specs::seal_set;

use essey_v3_config::seal_servers;
use essey_v4::outer;
use essey_v4::seal_set_v2;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

#[mode(spec), ext(spec(prove, target = essey_v4::seal_set_v2::threshold))]
fun v2_threshold_spec(): u8 {
    let t = seal_set_v2::threshold();
    ensures(t == 3);
    t
}

#[mode(spec), ext(spec(prove, target = essey_v4::seal_set_v2::key_servers))]
fun v2_key_servers_spec(): vector<address> {
    let s = seal_set_v2::key_servers();
    ensures(s == vector[
        @0x6068c0acb197dddbacd4746a9de7f025b2ed5a5b6c1b1ab44dade4426d141da2,
        @0x5466b7df5c15b508678d51496ada8afab0d6f70a01c10613123382b1b8131007,
        @0x164ac3d2b3b8694b8181c13f671950004765c23f270321a45fdd04d40cccf0f2,
        @0x4cded1abeb52a22b6becb42a91d3686a4c901cf52eee16234214d0b5b2da4c46,
        @0x39cef09b24b667bc6ed54f7159d82352fe2d5dd97ca9a5beaa1d21aa774f25a2,
    ]);
    s
}

#[mode(spec), ext(spec(prove, target = essey_v4::seal_set_v2::public_keys))]
fun v2_public_keys_spec(): vector<vector<u8>> {
    let k = seal_set_v2::public_keys();
    ensures(k == vector[
        x"ad32b14db2d63ed925e7f81e179be66e4e586f12c08016c6294984f8f7f08b2a1dbcb578aca6277667491b64f160c71b16818e87096f9e85146dcc58e69f0c2ab7a27cbf1056fca68bc67e617a40879b21a3a8448cc75be29408385f4544a90a",
        x"b4a15c092fa80de33960f897f3e2330324b235430fd4780fb3c49b70305c602f03c2f49a430261fdbbc72cec52a5efef097265d7a47e794a7b1377edc80060c0f9d657a16b3fd8906d081b56197f110e31fec0e5222ea550347d423c99a9a737",
        x"90cd21cb4b5e866c22f6891ce31bb5cd791d7954dce76fa6ac91a70a884a9297dd89bbba33d10340eff20d1b26ae117504c86793c7516feb9e0026d934d853ca3841ff7922dc7e361cfa7e4a301ed45ed62a775af6ea8e27fedac81773337ee3",
        x"84fdc3ba2c12dc266535450eb21940f23a6a09fb6651ef4caa4107b9835b9d847af56f1a49606ece8f07d371ac028fee0bbc6f78aa65c1fb23de9c31ee6dd6ea71ca4e6bfbdf1d2a45b437435fe6c126bf52e2d7fb0cd4cfbdacd454033297ee",
        x"8b78580f90ff58e695fdbd2c24c1b96c498054c727bb4d03b66eac67c4d0eecfb0fa59e36f23b762d5dab5fd6df9a30411e2545bd844d595701b8ca75f0ffe0da5f97eb70eeb30aeae2bf828366d26140879c442b72989131b634d9165036cd5",
    ]);
    k
}

/// Five different servers, five different keys of 96 bytes each (a compressed G2 point).
#[mode(spec), ext(spec(prove))]
fun v2_shape_spec() {
    let s = seal_set_v2::key_servers();
    let k = seal_set_v2::public_keys();
    ensures(s.length() == 5 && k.length() == 5);
    ensures(s[0] != s[1] && s[0] != s[2] && s[0] != s[3] && s[0] != s[4]);
    ensures(s[1] != s[2] && s[1] != s[3] && s[1] != s[4]);
    ensures(s[2] != s[3] && s[2] != s[4] && s[3] != s[4]);
    ensures(k[0] != k[1] && k[0] != k[2] && k[0] != k[3] && k[0] != k[4]);
    ensures(k[1] != k[2] && k[1] != k[3] && k[1] != k[4]);
    ensures(k[2] != k[3] && k[2] != k[4] && k[3] != k[4]);
    ensures(k[0].length() == 96 && k[1].length() == 96 && k[2].length() == 96);
    ensures(k[3].length() == 96 && k[4].length() == 96);
}

#[mode(spec), ext(spec(prove, target = essey_v3_config::seal_servers::threshold))]
fun v1_threshold_spec(): u8 {
    let t = seal_servers::threshold();
    ensures(t == 2);
    t
}

#[mode(spec), ext(spec(prove, target = essey_v3_config::seal_servers::key_servers))]
fun v1_key_servers_spec(): vector<address> {
    let s = seal_servers::key_servers();
    ensures(s == vector[
        @0xb012378c9f3799fb5b1a7083da74a4069e3c3f1c93de0b27212a5799ce1e1e98,
        @0x5466b7df5c15b508678d51496ada8afab0d6f70a01c10613123382b1b8131007,
        @0x6068c0acb197dddbacd4746a9de7f025b2ed5a5b6c1b1ab44dade4426d141da2,
    ]);
    s
}

#[mode(spec), ext(spec(prove, target = essey_v3_config::seal_servers::public_keys))]
fun v1_public_keys_spec(): vector<vector<u8>> {
    let k = seal_servers::public_keys();
    ensures(k == vector[
        x"b8068e916e76791ec188624be83cabe2563719ed991a9732e54e8a04271037bc5f3b35356b2f9e22b3f5aa84856800f219bc7472422ffcaced0c921f43b4f192662deb294c0639dbf0e2d00ade5483bcae7c70b25f9c8a1d3d21130ce441febe",
        x"b4a15c092fa80de33960f897f3e2330324b235430fd4780fb3c49b70305c602f03c2f49a430261fdbbc72cec52a5efef097265d7a47e794a7b1377edc80060c0f9d657a16b3fd8906d081b56197f110e31fec0e5222ea550347d423c99a9a737",
        x"ad32b14db2d63ed925e7f81e179be66e4e586f12c08016c6294984f8f7f08b2a1dbcb578aca6277667491b64f160c71b16818e87096f9e85146dcc58e69f0c2ab7a27cbf1056fca68bc67e617a40879b21a3a8448cc75be29408385f4544a90a",
    ]);
    k
}

/// The set number `outer` reads a stored layer's keys with: 1 is the first set, any other number the second.
#[mode(spec), ext(spec(prove, target = essey_v4::outer::set_keys))]
fun set_keys_spec(set: u8): (u8, vector<address>, vector<vector<u8>>) {
    let (t, s, k) = outer::set_keys(set);
    ensures(set != 1 || (t == seal_servers::threshold() && s == seal_servers::key_servers()));
    ensures(set != 1 || k == seal_servers::public_keys());
    ensures(set == 1 || (t == seal_set_v2::threshold() && s == seal_set_v2::key_servers()));
    ensures(set == 1 || k == seal_set_v2::public_keys());
    (t, s, k)
}
