/// Wave P3.2b: the second Seal set, five independent open-mode testnet servers at threshold 3. Object ids, URLs and
/// public keys read over testnet GraphQL 2026-12-14 (each object's KeyServerV1 field). Overclock
/// (0x9c949e53…4105) did not answer and Triton One holds its slot. TESTNET object ids.
module essey_v4::seal_set_v2;

const THRESHOLD: u8 = 3;

const KS_RUBY: address = @0x6068c0acb197dddbacd4746a9de7f025b2ed5a5b6c1b1ab44dade4426d141da2;
const KS_NODEINFRA: address = @0x5466b7df5c15b508678d51496ada8afab0d6f70a01c10613123382b1b8131007;
const KS_STUDIO_MIRAI: address = @0x164ac3d2b3b8694b8181c13f671950004765c23f270321a45fdd04d40cccf0f2;
const KS_TRITON_ONE: address = @0x4cded1abeb52a22b6becb42a91d3686a4c901cf52eee16234214d0b5b2da4c46;
const KS_H2O_NODES: address = @0x39cef09b24b667bc6ed54f7159d82352fe2d5dd97ca9a5beaa1d21aa774f25a2;

const PK_RUBY: vector<u8> =
    x"ad32b14db2d63ed925e7f81e179be66e4e586f12c08016c6294984f8f7f08b2a1dbcb578aca6277667491b64f160c71b16818e87096f9e85146dcc58e69f0c2ab7a27cbf1056fca68bc67e617a40879b21a3a8448cc75be29408385f4544a90a";
const PK_NODEINFRA: vector<u8> =
    x"b4a15c092fa80de33960f897f3e2330324b235430fd4780fb3c49b70305c602f03c2f49a430261fdbbc72cec52a5efef097265d7a47e794a7b1377edc80060c0f9d657a16b3fd8906d081b56197f110e31fec0e5222ea550347d423c99a9a737";
const PK_STUDIO_MIRAI: vector<u8> =
    x"90cd21cb4b5e866c22f6891ce31bb5cd791d7954dce76fa6ac91a70a884a9297dd89bbba33d10340eff20d1b26ae117504c86793c7516feb9e0026d934d853ca3841ff7922dc7e361cfa7e4a301ed45ed62a775af6ea8e27fedac81773337ee3";
const PK_TRITON_ONE: vector<u8> =
    x"84fdc3ba2c12dc266535450eb21940f23a6a09fb6651ef4caa4107b9835b9d847af56f1a49606ece8f07d371ac028fee0bbc6f78aa65c1fb23de9c31ee6dd6ea71ca4e6bfbdf1d2a45b437435fe6c126bf52e2d7fb0cd4cfbdacd454033297ee";
const PK_H2O_NODES: vector<u8> =
    x"8b78580f90ff58e695fdbd2c24c1b96c498054c727bb4d03b66eac67c4d0eecfb0fa59e36f23b762d5dab5fd6df9a30411e2545bd844d595701b8ca75f0ffe0da5f97eb70eeb30aeae2bf828366d26140879c442b72989131b634d9165036cd5";

public fun threshold(): u8 { THRESHOLD }

public fun key_servers(): vector<address> {
    vector[KS_RUBY, KS_NODEINFRA, KS_STUDIO_MIRAI, KS_TRITON_ONE, KS_H2O_NODES]
}

public fun public_keys(): vector<vector<u8>> {
    vector[PK_RUBY, PK_NODEINFRA, PK_STUDIO_MIRAI, PK_TRITON_ONE, PK_H2O_NODES]
}
