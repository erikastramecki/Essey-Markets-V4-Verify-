#[test_only]
module essey_v3_config::seal_servers_tests;

use essey_v3_config::seal_servers;
use std::unit_test::assert_eq;

const BLS_G2_COMPRESSED_BYTES: u64 = 96;

fun distinct<T>(v: &vector<T>): bool {
    let mut i = 0;
    while (i < v.length()) {
        let mut j = i + 1;
        while (j < v.length()) {
            if (&v[i] == &v[j]) return false;
            j = j + 1;
        };
        i = i + 1;
    };
    true
}

fun most_slots_held(ops: &vector<u8>): u64 {
    let mut most = 0;
    let mut i = 0;
    while (i < ops.length()) {
        let held = ops.count!(|op| *op == ops[i]);
        if (held > most) most = held;
        i = i + 1;
    };
    most
}

#[test]
fun t_seal_ops_three_distinct_operators_threshold_two_none_holds_a_quorum() {
    let ops = seal_servers::operators();
    assert_eq!(seal_servers::threshold(), 2);
    assert_eq!(ops.length(), 3);
    assert!(distinct(&ops));
    assert!(most_slots_held(&ops) < (seal_servers::threshold() as u64));
}

#[test]
fun t_seal_ops_check_refuses_an_operator_holding_two_slots() {
    let ops = vector[0u8, 1, 0];
    assert!(!distinct(&ops));
    assert_eq!(most_slots_held(&ops), 2);
    assert!(!(most_slots_held(&ops) < (seal_servers::threshold() as u64)));
}

#[test]
fun the_slots_are_the_c_spec_7_2_object_ids_in_order() {
    assert_eq!(
        seal_servers::key_servers(),
        vector[
            @0xb012378c9f3799fb5b1a7083da74a4069e3c3f1c93de0b27212a5799ce1e1e98,
            @0x5466b7df5c15b508678d51496ada8afab0d6f70a01c10613123382b1b8131007,
            @0x6068c0acb197dddbacd4746a9de7f025b2ed5a5b6c1b1ab44dade4426d141da2,
        ],
    );
    assert!(distinct(&seal_servers::key_servers()));
}

#[test]
fun the_public_keys_are_the_sp_05_bytes_one_per_slot() {
    let pks = seal_servers::public_keys();
    assert_eq!(pks.length(), seal_servers::key_servers().length());
    assert_eq!(pks.length(), seal_servers::operators().length());
    assert!(distinct(&pks));
    pks.do_ref!(|pk| assert_eq!(pk.length(), BLS_G2_COMPRESSED_BYTES));
    assert_eq!(
        pks[0],
        x"b8068e916e76791ec188624be83cabe2563719ed991a9732e54e8a04271037bc5f3b35356b2f9e22b3f5aa84856800f219bc7472422ffcaced0c921f43b4f192662deb294c0639dbf0e2d00ade5483bcae7c70b25f9c8a1d3d21130ce441febe",
    );
    assert_eq!(
        pks[1],
        x"b4a15c092fa80de33960f897f3e2330324b235430fd4780fb3c49b70305c602f03c2f49a430261fdbbc72cec52a5efef097265d7a47e794a7b1377edc80060c0f9d657a16b3fd8906d081b56197f110e31fec0e5222ea550347d423c99a9a737",
    );
    assert_eq!(
        pks[2],
        x"ad32b14db2d63ed925e7f81e179be66e4e586f12c08016c6294984f8f7f08b2a1dbcb578aca6277667491b64f160c71b16818e87096f9e85146dcc58e69f0c2ab7a27cbf1056fca68bc67e617a40879b21a3a8448cc75be29408385f4544a90a",
    );
}
