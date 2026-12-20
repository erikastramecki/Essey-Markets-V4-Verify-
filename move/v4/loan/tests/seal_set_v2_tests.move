#[test_only]
module essey_v4::seal_set_v2_tests;

use essey_v3_config::seal_servers;
use essey_v4::seal_set_v2;
use std::unit_test::assert_eq;

/// Each slot's object id and its key as read over testnet GraphQL 2026-12-14 (KeyServerV1 `pk`), so a swapped key
/// fails here. Overclock 0x9c949e53…4105 did not answer; Triton One holds slot 3.
#[test]
fun the_slots_are_the_read_objects_and_keys_in_order() {
    assert_eq!(
        seal_set_v2::key_servers(),
        vector[
            @0x6068c0acb197dddbacd4746a9de7f025b2ed5a5b6c1b1ab44dade4426d141da2,
            @0x5466b7df5c15b508678d51496ada8afab0d6f70a01c10613123382b1b8131007,
            @0x164ac3d2b3b8694b8181c13f671950004765c23f270321a45fdd04d40cccf0f2,
            @0x4cded1abeb52a22b6becb42a91d3686a4c901cf52eee16234214d0b5b2da4c46,
            @0x39cef09b24b667bc6ed54f7159d82352fe2d5dd97ca9a5beaa1d21aa774f25a2,
        ],
    );
    assert_eq!(
        seal_set_v2::public_keys(),
        vector[
            x"ad32b14db2d63ed925e7f81e179be66e4e586f12c08016c6294984f8f7f08b2a1dbcb578aca6277667491b64f160c71b16818e87096f9e85146dcc58e69f0c2ab7a27cbf1056fca68bc67e617a40879b21a3a8448cc75be29408385f4544a90a",
            x"b4a15c092fa80de33960f897f3e2330324b235430fd4780fb3c49b70305c602f03c2f49a430261fdbbc72cec52a5efef097265d7a47e794a7b1377edc80060c0f9d657a16b3fd8906d081b56197f110e31fec0e5222ea550347d423c99a9a737",
            x"90cd21cb4b5e866c22f6891ce31bb5cd791d7954dce76fa6ac91a70a884a9297dd89bbba33d10340eff20d1b26ae117504c86793c7516feb9e0026d934d853ca3841ff7922dc7e361cfa7e4a301ed45ed62a775af6ea8e27fedac81773337ee3",
            x"84fdc3ba2c12dc266535450eb21940f23a6a09fb6651ef4caa4107b9835b9d847af56f1a49606ece8f07d371ac028fee0bbc6f78aa65c1fb23de9c31ee6dd6ea71ca4e6bfbdf1d2a45b437435fe6c126bf52e2d7fb0cd4cfbdacd454033297ee",
            x"8b78580f90ff58e695fdbd2c24c1b96c498054c727bb4d03b66eac67c4d0eecfb0fa59e36f23b762d5dab5fd6df9a30411e2545bd844d595701b8ca75f0ffe0da5f97eb70eeb30aeae2bf828366d26140879c442b72989131b634d9165036cd5",
        ],
    );
}

#[test]
fun five_distinct_servers_at_threshold_3() {
    let servers = seal_set_v2::key_servers();
    assert_eq!(servers.length(), 5);
    assert_eq!(seal_set_v2::threshold(), 3);
    assert!(servers.all!(|s| servers.count!(|t| t == s) == 1));
}

#[test]
fun one_96_byte_key_per_server_distinct() {
    let pks = seal_set_v2::public_keys();
    assert_eq!(pks.length(), seal_set_v2::key_servers().length());
    pks.do_ref!(|pk| assert_eq!(pk.length(), 96));
    assert!(pks.all!(|p| pks.count!(|q| q == p) == 1));
}

/// Ruby and NodeInfra are in both sets: one object each, so one key each.
#[test]
fun shared_servers_carry_v1s_keys() {
    let (v1, v1_pks) = (seal_servers::key_servers(), seal_servers::public_keys());
    let (v2, v2_pks) = (seal_set_v2::key_servers(), seal_set_v2::public_keys());
    let mut shared = 0u64;
    v2.length().do!(|i| {
        let (found, j) = v1.index_of(&v2[i]);
        if (found) {
            assert_eq!(v2_pks[i], v1_pks[j]);
            shared = shared + 1;
        };
    });
    assert_eq!(shared, 2);
}
