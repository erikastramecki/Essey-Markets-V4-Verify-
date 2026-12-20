/// C-SPEC 7.2 (MM-8): the one Seal set every V3 policy pins. Slot order is committee, NodeInfra, Ruby.
/// Public keys are the on-chain keys SP-05 measured on testnet 2026-11-10 (spikes/v3/SPIKE-RESULTS.md).
/// TESTNET object ids. A different set is a new package.
module essey_v3_config::seal_servers;

const THRESHOLD: u8 = 2;

const OP_COMMITTEE: u8 = 0;
const OP_NODEINFRA: u8 = 1;
const OP_RUBY: u8 = 2;

const KS_COMMITTEE: address = @0xb012378c9f3799fb5b1a7083da74a4069e3c3f1c93de0b27212a5799ce1e1e98;
const KS_NODEINFRA: address = @0x5466b7df5c15b508678d51496ada8afab0d6f70a01c10613123382b1b8131007;
const KS_RUBY: address = @0x6068c0acb197dddbacd4746a9de7f025b2ed5a5b6c1b1ab44dade4426d141da2;

const PK_COMMITTEE: vector<u8> =
    x"b8068e916e76791ec188624be83cabe2563719ed991a9732e54e8a04271037bc5f3b35356b2f9e22b3f5aa84856800f219bc7472422ffcaced0c921f43b4f192662deb294c0639dbf0e2d00ade5483bcae7c70b25f9c8a1d3d21130ce441febe";
const PK_NODEINFRA: vector<u8> =
    x"b4a15c092fa80de33960f897f3e2330324b235430fd4780fb3c49b70305c602f03c2f49a430261fdbbc72cec52a5efef097265d7a47e794a7b1377edc80060c0f9d657a16b3fd8906d081b56197f110e31fec0e5222ea550347d423c99a9a737";
const PK_RUBY: vector<u8> =
    x"ad32b14db2d63ed925e7f81e179be66e4e586f12c08016c6294984f8f7f08b2a1dbcb578aca6277667491b64f160c71b16818e87096f9e85146dcc58e69f0c2ab7a27cbf1056fca68bc67e617a40879b21a3a8448cc75be29408385f4544a90a";

public fun threshold(): u8 { THRESHOLD }

public fun key_servers(): vector<address> { vector[KS_COMMITTEE, KS_NODEINFRA, KS_RUBY] }

public fun public_keys(): vector<vector<u8>> { vector[PK_COMMITTEE, PK_NODEINFRA, PK_RUBY] }

/// The operator behind each slot. The committee counts as one operator.
public fun operators(): vector<u8> { vector[OP_COMMITTEE, OP_NODEINFRA, OP_RUBY] }
