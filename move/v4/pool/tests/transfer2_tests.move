/// `transfer2` (kind 12). Shape, clock, replay and mode cases run under the stub. The digest cases pin the Echo5
/// key of `js2_echo_fixtures` as kind 12 with the stub off, so `sui::groth16` checks what `joinsplit2` derives.
/// A real JS4C proof through `transfer2` waits for the JS4C key.
#[test_only]
module essey_v4_pool::transfer2_tests;

use essey_v3_config::domains;
use essey_v3_config::fee_config::{Self, FeeAdminCap, FeeConfig};
use essey_v4_pool::ext_fixtures;
use essey_v4_pool::harness;
use essey_v4_pool::js2_echo_fixtures as fx;
use essey_v4_pool::js4_fixtures;
use essey_v4_pool::pool::{Self, Pool, PoolAdminCap, PoolCommitment, Transfer2Call};
use essey_v4_pool::pool_vk::{Self, VerifyingKey};
use std::unit_test::assert_eq;
use sui::clock::Clock;
use sui::coin::Coin;
use sui::event;
use sui::sui::SUI;
use sui::test_scenario::{Self as ts, Scenario};

const SUBMITTER: address = @0x5B;
const NOW_S: u64 = 1_794_000_000;
const OTHER_COMMIT: u256 = 777;

/// The `transfer2` arguments a case may move. `honest` is what `fx::proof_fee0` was made for.
public struct Call has copy, drop {
    proof: vector<u8>,
    n0: u256,
    n1: u256,
    outs: vector<u256>,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    fee_commit: u256,
    relayer: address,
    relayer_fee: u64,
    encs: vector<vector<u8>>,
    now_s: u64,
    cap_ct: vector<u256>,
}

fun honest(): Call {
    Call {
        proof: fx::proof_fee0(), n0: 10, n1: 11, outs: vector[4, 5, 6, 7], eph_x: 1, eph_y: 2, fee_ct: 3,
        fee_commit: harness::zero_commit(), relayer: harness::relayer(), relayer_fee: 0,
        encs: harness::encs(4), now_s: NOW_S, cap_ct: vector[201, 202],
    }
}

fun send(pool: &mut Pool<SUI>, cfg: &FeeConfig<SUI>, clock: &Clock, sc: &mut Scenario, root: u256, c: Call) {
    pool::transfer2<SUI>(
        pool, cfg, c.proof, root, c.n0, c.n1, c.outs, c.eph_x, c.eph_y, c.fee_ct, c.fee_commit, c.relayer,
        c.relayer_fee, c.encs, c.now_s, c.cap_ct, clock, sc.ctx(),
    );
}

fun pin(sc: &mut Scenario, kind: u8, vk_bytes: vector<u8>) {
    let (pool, cfg, admin, faucet) = harness::open(sc);
    let vk_id = pool::issue_vk(&admin, kind, vk_bytes, sc.ctx());
    harness::shut(pool, cfg, admin, faucet);
    let (mut pool, cfg, admin, faucet) = harness::open(sc);
    let vk = ts::take_shared_by_id<VerifyingKey>(sc, vk_id);
    assert_eq!(vk.kind(), kind);
    pool::pin_vk(&admin, &mut pool, &vk);
    ts::return_shared(vk);
    harness::shut(pool, cfg, admin, faucet);
}

/// 1_000 deposited under the stub (leaves 2 and 3, the tree the fixture proofs name), then the stub is off.
fun funded(sc: &mut Scenario, clock: &Clock, pool_fee: u64) {
    harness::boot_fee(sc, pool_fee);
    let (mut pool, cfg, admin, faucet) = harness::open(sc);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, clock, sc.ctx(), 1_000, 2, 3);
    pool::disable_stub_for_testing(&mut pool);
    harness::shut(pool, cfg, admin, faucet);
}

/// `funded`, optionally with `vk_bytes` pinned as `kind`, then `c` through `transfer2` from SUBMITTER.
fun real(pool_fee: u64, kind: u8, vk_bytes: vector<u8>, c: Call): (Scenario, Clock) {
    let (mut sc, clock) = harness::start();
    funded(&mut sc, &clock, pool_fee);
    if (kind != 0) pin(&mut sc, kind, vk_bytes);
    let (mut pool, cfg, admin, faucet) = harness::open_as(&mut sc, SUBMITTER);
    let root = pool.root();
    send(&mut pool, &cfg, &clock, &mut sc, root, c);
    assert!(pool.is_spent(c.n0) && pool.is_spent(c.n1));
    assert_eq!(pool.next_index(), 6);
    assert_eq!(pool.balance(), 1_000 - c.relayer_fee);
    harness::shut(pool, cfg, admin, faucet);
    (sc, clock)
}

fun pinned(c: Call) {
    let (sc, clock) = real(0, pool_vk::kind_js4c(), fx::vk_echo5(), c);
    harness::end(sc, clock);
}

/// A stubbed pool holding 1_000, its clock `$ms` past `harness::now()`, whose second is `NOW_S`. The scenario's
/// own clock runs a few ms ahead of the harness one and refuses to go back, so `$ms` is 0 or well past that.
macro fun stubbed_at($ms: u64, $body: |&mut Pool<SUI>, &FeeConfig<SUI>, &PoolAdminCap, &mut Scenario, &Clock, u256|) {
    let (mut sc, mut clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 1_000, 2, 3);
    let root = pool.root();
    if ($ms > 0) clock.set_for_testing(harness::now() + $ms);
    $body(&mut pool, &cfg, &admin, &mut sc, &clock, root);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

macro fun stubbed($body: |&mut Pool<SUI>, &FeeConfig<SUI>, &PoolAdminCap, &mut Scenario, &Clock, u256|) {
    stubbed_at!(0, $body)
}

fun stub_send(c: Call) {
    stubbed!(|pool, cfg, _admin, sc, clock, root| send(pool, cfg, clock, sc, root, c));
}

fun after_ms(ms: u64, now_s: u64) {
    stubbed_at!(ms, |pool, cfg, _admin, sc, clock, root| {
        let mut c = honest();
        c.now_s = now_s;
        send(pool, cfg, clock, sc, root, c);
    });
}

#[test, expected_failure(abort_code = 41_019, location = essey_v4_pool::pool)]
fun transfer2_before_any_pin_aborts_41019() {
    let (sc, clock) = real(0, 0, vector[], honest());
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_019, location = essey_v4_pool::pool)]
fun transfer2_with_only_kind_10_pinned_aborts_41019() {
    let (sc, clock) = real(0, pool_vk::kind_js4(), fx::vk_echo5(), honest());
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_019, location = essey_v4_pool::pool)]
fun kind_12_unpinned_has_no_prepared_key_41019() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::verify_pinned_for_testing(&pool, pool_vk::kind_js4c(), vector[], vector[]);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test]
fun caps_vk_is_issued_pinned_read_and_re_pinned() {
    let (mut sc, clock) = harness::start();
    funded(&mut sc, &clock, 0);
    let (pool, cfg, admin, faucet) = harness::open(&mut sc);
    let k12 = pool_vk::kind_js4c();
    assert_eq!(k12, 12);
    assert_eq!(pool.vk_version(k12), 0);
    assert_eq!(pool.vk_hash(k12), vector[]);
    let dev = essey_v4_pool::dev_keys::vk_js4();
    let vk_id = pool::issue_vk(&admin, k12, dev, sc.ctx());
    harness::shut(pool, cfg, admin, faucet);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    let mut vk = ts::take_shared_by_id<VerifyingKey>(&sc, vk_id);
    assert_eq!(vk.kind(), k12);
    assert_eq!(vk.version(), 1);
    assert_eq!(pool.vk_version(k12), 0);

    pool::pin_vk(&admin, &mut pool, &vk);
    assert_eq!(pool.vk_version(k12), 1);
    assert_eq!(pool.vk_hash(k12), sui::hash::blake2b256(&dev));
    assert_eq!(pool.vk_version(pool_vk::kind_js4()), 0);
    assert_eq!(pool.vk_version(pool_vk::kind_dep()), 0);
    assert_eq!(pool.vk_hash(pool_vk::kind_js4()), vector[]);
    let (dev_pub, dev_proof) = (essey_v4_pool::dev_keys::pub_js4(), essey_v4_pool::dev_keys::proof_js4());
    assert!(pool::verify_pinned_for_testing(&pool, k12, dev_pub, dev_proof));

    pool::replace_vk(&admin, &mut vk, fx::vk_echo5());
    assert_eq!(vk.version(), 2);
    assert_eq!(pool.vk_version(k12), 1);
    assert!(pool::verify_pinned_for_testing(&pool, k12, dev_pub, dev_proof));

    pool::pin_vk(&admin, &mut pool, &vk);
    assert_eq!(pool.vk_version(k12), 2);
    assert_eq!(pool.vk_hash(k12), sui::hash::blake2b256(&fx::vk_echo5()));
    ts::return_shared(vk);
    let root = pool.root();
    send(&mut pool, &cfg, &clock, &mut sc, root, honest());
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test]
fun pinning_kind_10_or_11_leaves_kind_12_unpinned() {
    let (mut sc, clock) = harness::start();
    funded(&mut sc, &clock, 0);
    pin(&mut sc, pool_vk::kind_js4(), fx::vk_echo5());
    pin(&mut sc, pool_vk::kind_dep(), essey_v4_pool::dev_keys::vk_deposit());
    let (pool, cfg, admin, faucet) = harness::open(&mut sc);
    assert_eq!(pool.vk_version(pool_vk::kind_js4()), 1);
    assert_eq!(pool.vk_version(pool_vk::kind_dep()), 1);
    assert_eq!(pool.vk_version(pool_vk::kind_js4c()), 0);
    assert_eq!(pool.vk_hash(pool_vk::kind_js4c()), vector[]);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test]
fun transfer2_verifies_the_digest_derived_outside_move() {
    let (mut sc, clock) = real(0, pool_vk::kind_js4c(), fx::vk_echo5(), honest());
    let nulls = event::events_by_type<pool::NewNullifier>();
    assert_eq!(nulls.length(), 2);
    assert_eq!(pool::nullifier_of(&nulls[0]), 10);
    assert_eq!(pool::nullifier_of(&nulls[1]), 11);
    let leaves = event::events_by_type<PoolCommitment<SUI>>();
    assert_eq!(leaves.length(), 4);
    let (pool, cfg, admin, faucet) = harness::open(&mut sc);
    4u64.do!(|i| {
        let (index, commitment, enc) = pool::commitment_parts(&leaves[i]);
        assert_eq!(index, 2 + i);
        assert_eq!(commitment, 4 + (i as u256));
        assert_eq!(enc, harness::enc());
        assert_eq!(pool::commitment_pool(&leaves[i]), object::id(&pool));
    });
    harness::shut(pool, cfg, admin, faucet);
    assert!(!ts::has_most_recent_for_address<Coin<SUI>>(harness::relayer()));
    harness::end(sc, clock);
}

fun assert_call(e: &Transfer2Call<SUI>, pool: ID, c: Call) {
    let (at, n0, n1, outs) = pool::transfer2_call_spend(e);
    assert_eq!(at, pool);
    assert_eq!(n0, c.n0);
    assert_eq!(n1, c.n1);
    assert_eq!(outs, c.outs);
    let (eph_x, now_s, cap_ct) = pool::transfer2_call_cap(e);
    assert_eq!(eph_x, c.eph_x);
    assert_eq!(now_s, c.now_s);
    assert_eq!(cap_ct, c.cap_ct);
}

#[test]
fun transfer2_emits_one_event_of_its_own_public_arguments() {
    let (mut sc, clock) = real(0, pool_vk::kind_js4c(), fx::vk_echo5(), honest());
    let calls = event::events_by_type<Transfer2Call<SUI>>();
    assert_eq!(calls.length(), 1);
    let (pool, cfg, admin, faucet) = harness::open(&mut sc);
    assert_call(&calls[0], object::id(&pool), honest());
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test]
fun every_transfer2_of_a_transaction_emits_its_own_event_in_call_order() {
    stubbed!(|pool, cfg, _admin, sc, clock, root| {
        let mut plain = honest();
        plain.n0 = 20;
        plain.n1 = 21;
        plain.outs = vector[14, 15, 16, 17];
        plain.eph_x = 31;
        plain.now_s = NOW_S - 15;
        plain.cap_ct = vector[0, 0];
        send(pool, cfg, clock, sc, root, honest());
        send(pool, cfg, clock, sc, root, plain);
        let calls = event::events_by_type<Transfer2Call<SUI>>();
        assert_eq!(calls.length(), 2);
        assert_call(&calls[0], object::id(pool), honest());
        assert_call(&calls[1], object::id(pool), plain);
    });
}

#[test]
fun kind_12_is_pinned_under_a_key_version_3_never_reads() {
    let (mut sc, clock) = harness::start();
    funded(&mut sc, &clock, 0);
    pin(&mut sc, pool_vk::kind_js4c(), fx::vk_echo5());
    let (pool, cfg, admin, faucet) = harness::open(&mut sc);
    assert_eq!(pool.vk_version(pool_vk::kind_js4c()), 1);
    assert!(!pool.version_3_caps_key_exists_for_testing());
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test]
fun transfer2_with_relayer_fee_7_pays_the_bound_relayer_7() {
    let mut c = honest();
    c.proof = fx::proof_fee7();
    c.relayer_fee = 7;
    let (mut sc, clock) = real(7, pool_vk::kind_js4c(), fx::vk_echo5(), c);
    sc.next_tx(harness::relayer());
    assert_eq!(harness::burn(sc.take_from_sender<Coin<SUI>>()), 7);
    assert!(!ts::has_most_recent_for_address<Coin<SUI>>(SUBMITTER));
    harness::end(sc, clock);
}

#[test]
fun h_ctx_js2_matches_the_values_the_fixture_proofs_were_made_over() {
    let relayer = harness::relayer();
    let ext0 = pool::ext_hash(0, @0x0, relayer, 0, pool::ext_kind_transfer());
    let ext7 = pool::ext_hash(7, @0x0, relayer, 0, pool::ext_kind_transfer());
    let commit = harness::zero_commit();
    assert_eq!(pool::h_ctx_js2(0, ext0, commit, 1, 2, 3, 1, 0, NOW_S as u256, 201, 202), fx::h_ctx_fee0());
    assert_eq!(pool::h_ctx_js2(0, ext7, commit, 1, 2, 3, 1, 7, NOW_S as u256, 201, 202), fx::h_ctx_fee7());
}

/// A second derivation, independent of the circuit stream's: circomlibjs `buildPoseidon` and poseidon-lite
/// `poseidon12` (they agree) over `[ess4/js2 as a big-endian integer, then the eleven arguments in order]`.
#[test]
fun h_ctx_js2_matches_two_js_poseidon_libraries() {
    assert_eq!(
        pool::h_ctx_js2(0, 101, 102, 103, 104, 105, 1, 0, 1_794_000_000, 201, 202),
        16786603524204793610203123432358365777998439709923359280302032108297336813414,
    );
    let r = domains::r();
    assert_eq!(
        pool::h_ctx_js2(
            r - 400, r - 1, r - 2, r - 3, r - 4, r - 5, 7, 18446744073709551615, 18446744073709551600, r - 6, r - 7,
        ),
        333408188030958400517841453649102466589837848516117546340685849945098582072,
    );
}

/// The six cases of the caps circuit stream's `h-ctx-js2.kat.json` (an internal development branch, copied
/// 2026-12-10 while still uncommitted there, sha256 45d5183e5603f523…): rows in `h_ctx_js2`'s argument order. That file
/// says the first four are witnesses its tests run through JS4C, so their digest is the circuit's.
fun kat(rows: vector<u256>, h_ctx: u256) {
    assert_eq!(rows.length(), 11);
    let got = pool::h_ctx_js2(
        rows[0], rows[1], rows[2], rows[3], rows[4], rows[5], rows[6], rows[7], rows[8], rows[9], rows[10],
    );
    assert_eq!(got, h_ctx);
}

#[test]
fun h_ctx_js2_kat_plain_transfer_fee0() {
    kat(
        vector[
            0,
            1146298716247144016577177279528193762651708205462471196280331535858626508961,
            1464756662959445122405564461543857968486636601440494992491461859047004151067,
            12252886604826192316928789929706397349846234911198931249025449955069330867144,
            1286140751908834028607023759717162073146610688084909004843365841635476459484,
            11912248556797792533182913992302296297850250737485896308731076189809514041012,
            1,
            0,
            1800000000,
            9380523591719035034058345487208412051116485744409474542801179398898607634320,
            18444767631446844586480547143291182685924268883704029998460273510825862452839,
        ],
        4805867931517444681339744537112905435276204506235539143900803279339175924070,
    );
}

#[test]
fun h_ctx_js2_kat_plain_withdraw_relayer_fee() {
    kat(
        vector[
            21888242871839275222246405745257275088548364400416034343698204186575808395617,
            5481766826191254036727988618518627669645289719689560034613782384016016085064,
            10602032002450762019116786956922031350247847852169083330958818947562091468552,
            12252886604826192316928789929706397349846234911198931249025449955069330867144,
            1286140751908834028607023759717162073146610688084909004843365841635476459484,
            11912248556797792533182913992302296297850250737485896308731076189809514042012,
            1,
            7,
            1800000000,
            9380523591719035034058345487208412051116485744409474542801179398898607634320,
            18444767631446844586480547143291182685924268883704029998460273510825862452839,
        ],
        2401975027485107538654725610842606258966336660565052855909777541777971125106,
    );
}

#[test]
fun h_ctx_js2_kat_agent_spend() {
    kat(
        vector[
            0,
            1146298716247144016577177279528193762651708205462471196280331535858626508961,
            1464756662959445122405564461543857968486636601440494992491461859047004151067,
            12252886604826192316928789929706397349846234911198931249025449955069330867144,
            1286140751908834028607023759717162073146610688084909004843365841635476459484,
            11912248556797792533182913992302296297850250737485896308731076189809514041012,
            1,
            0,
            1800000000,
            14639940233894385182125176504164026991833171349384591079067832567803233695165,
            8723910997945209127332236004738430976699050483245972878431513094985389483164,
        ],
        4450312410039602123706735461111265063995856481349091786738200051529774492566,
    );
}

#[test]
fun h_ctx_js2_kat_owner_set() {
    kat(
        vector[
            0,
            1146298716247144016577177279528193762651708205462471196280331535858626508961,
            1464756662959445122405564461543857968486636601440494992491461859047004151067,
            12252886604826192316928789929706397349846234911198931249025449955069330867144,
            1286140751908834028607023759717162073146610688084909004843365841635476459484,
            11912248556797792533182913992302296297850250737485896308731076189809514041012,
            1,
            0,
            1800000000,
            21792673401212952285317440132249941430226497806230926314831216809190889320577,
            526439611077554306507597350761084461928966398954956770522261468358883228554,
        ],
        19336390571282443186966769816858206010545385282435840039572374582942944657892,
    );
}

#[test]
fun h_ctx_js2_kat_all_zero() {
    kat(
        vector[
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
        ],
        11810204869973286095986361466270072512863238279989482468081506642584717828519,
    );
}

#[test]
fun h_ctx_js2_kat_all_max() {
    kat(
        vector[
            21888242871839275222246405745257275088548364400416034343698204186575808495616,
            21888242871839275222246405745257275088548364400416034343698204186575808495616,
            21888242871839275222246405745257275088548364400416034343698204186575808495616,
            21888242871839275222246405745257275088548364400416034343698204186575808495616,
            21888242871839275222246405745257275088548364400416034343698204186575808495616,
            21888242871839275222246405745257275088548364400416034343698204186575808495616,
            21888242871839275222246405745257275088548364400416034343698204186575808495616,
            21888242871839275222246405745257275088548364400416034343698204186575808495616,
            18446744073709551615,
            21888242871839275222246405745257275088548364400416034343698204186575808495616,
            21888242871839275222246405745257275088548364400416034343698204186575808495616,
        ],
        5248435177738787828006803041030019804068129456497610042243592258077189727591,
    );
}

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun transfer2_changed_now_s_aborts_41005() {
    let mut c = honest();
    c.now_s = NOW_S - 15;
    pinned(c);
}

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun transfer2_swapped_cap_ct_aborts_41005() {
    let mut c = honest();
    c.cap_ct = vector[202, 201];
    pinned(c);
}

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun transfer2_changed_cap_ct0_aborts_41005() {
    let mut c = honest();
    c.cap_ct = vector[200, 202];
    pinned(c);
}

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun transfer2_changed_cap_ct1_aborts_41005() {
    let mut c = honest();
    c.cap_ct = vector[201, 203];
    pinned(c);
}

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun transfer2_changed_relayer_aborts_41005() {
    let mut c = honest();
    c.relayer = harness::fresh();
    pinned(c);
}

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun transfer2_changed_n0_aborts_41005() {
    let mut c = honest();
    c.n0 = 12;
    pinned(c);
}

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun transfer2_changed_n1_aborts_41005() {
    let mut c = honest();
    c.n1 = 12;
    pinned(c);
}

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun transfer2_swapped_nullifiers_abort_41005() {
    let mut c = honest();
    c.n0 = 11;
    c.n1 = 10;
    pinned(c);
}

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun transfer2_changed_pad_slot_leaf_aborts_41005() {
    let mut c = honest();
    c.outs = vector[4, 5, 6, 8];
    pinned(c);
}

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun transfer2_swapped_out_leaves_abort_41005() {
    let mut c = honest();
    c.outs = vector[5, 4, 6, 7];
    pinned(c);
}

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun transfer2_swapped_eph_aborts_41005() {
    let mut c = honest();
    c.eph_x = 2;
    c.eph_y = 1;
    pinned(c);
}

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun transfer2_changed_fee_ct_aborts_41005() {
    let mut c = honest();
    c.fee_ct = 4;
    pinned(c);
}

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun transfer2_fee_0_proof_against_a_payout_of_7_aborts_41005() {
    let mut c = honest();
    c.relayer_fee = 7;
    let (sc, clock) = real(7, pool_vk::kind_js4c(), fx::vk_echo5(), c);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun transfer2_fee_7_proof_with_a_payout_of_0_aborts_41005() {
    let mut c = honest();
    c.proof = fx::proof_fee7();
    pinned(c);
}

/// `ext_fixtures::proof_transfer` is valid under `ext_fixtures::vk_echo5` for these same arguments and the kind-10
/// digest (`ext_proof_tests`). With that very key pinned as kind 12 it fails: only `hCtx2` differs.
#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun a_proof_over_the_kind_10_digest_fails_transfer2_41005() {
    let mut c = honest();
    c.proof = ext_fixtures::proof_transfer();
    let (sc, clock) = real(0, pool_vk::kind_js4c(), ext_fixtures::vk_echo5(), c);
    harness::end(sc, clock);
}

/// The converse: the key `transfer2` accepts `honest` under, pinned as kind 10, refuses that proof on `transfer`.
#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun a_proof_over_the_kind_12_digest_fails_transfer_41005() {
    let (mut sc, clock) = harness::start();
    funded(&mut sc, &clock, 0);
    pin(&mut sc, pool_vk::kind_js4(), fx::vk_echo5());
    let (mut pool, cfg, admin, faucet) = harness::open_as(&mut sc, SUBMITTER);
    let root = pool.root();
    pool::transfer<SUI>(
        &mut pool, &cfg, fx::proof_fee0(), root, 10, 11, vector[4, 5, 6, 7], 1, 2, 3, harness::zero_commit(),
        harness::relayer(), 0, harness::encs(4), &clock, sc.ctx(),
    );
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun a_real_js4_proof_under_the_js4_key_fails_transfer2_41005() {
    let mut c = honest();
    c.proof = js4_fixtures::fee0_proof();
    let (sc, clock) = real(0, pool_vk::kind_js4c(), js4_fixtures::vk(), c);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_004, location = essey_v4_pool::pool)]
fun transfer2_replay_of_a_landed_call_aborts_41004() {
    let (mut sc, clock) = harness::start();
    funded(&mut sc, &clock, 0);
    pin(&mut sc, pool_vk::kind_js4c(), fx::vk_echo5());
    let (mut pool, cfg, admin, faucet) = harness::open_as(&mut sc, SUBMITTER);
    let root = pool.root();
    send(&mut pool, &cfg, &clock, &mut sc, root, honest());
    assert!(pool.is_known_root(root));
    send(&mut pool, &cfg, &clock, &mut sc, root, honest());
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

/// The spent check runs before the proof: a replayed pair with any proof bytes is refused as spent.
#[test, expected_failure(abort_code = 41_004, location = essey_v4_pool::pool)]
fun transfer2_replay_is_refused_before_its_proof_is_read_41004() {
    let (mut sc, clock) = harness::start();
    funded(&mut sc, &clock, 0);
    pin(&mut sc, pool_vk::kind_js4c(), fx::vk_echo5());
    let (mut pool, cfg, admin, faucet) = harness::open_as(&mut sc, SUBMITTER);
    let root = pool.root();
    send(&mut pool, &cfg, &clock, &mut sc, root, honest());
    let mut c = honest();
    c.proof = vector[];
    send(&mut pool, &cfg, &clock, &mut sc, root, c);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

/// `fx::proof_fee0` binds the harness commit at version 1. After an update both commits are acceptable for the
/// grace hour: the old one still verifies (folded at version 1, not the config's 2), the new one does not.
fun in_grace(fee_commit: u256) {
    let (mut sc, clock) = harness::start();
    funded(&mut sc, &clock, 0);
    pin(&mut sc, pool_vk::kind_js4c(), fx::vk_echo5());
    let (mut pool, mut cfg, admin, faucet) = harness::open_as(&mut sc, SUBMITTER);
    let fee_cap = ts::take_from_address<FeeAdminCap>(&sc, harness::admin());
    fee_config::update(&fee_cap, &mut cfg, OTHER_COMMIT, harness::hour(), &clock);
    ts::return_to_address(harness::admin(), fee_cap);
    assert_eq!(fee_config::version(&cfg), 2);
    assert!(fee_config::acceptable(&cfg, harness::zero_commit(), &clock));
    assert!(fee_config::acceptable(&cfg, OTHER_COMMIT, &clock));
    let root = pool.root();
    let mut c = honest();
    c.fee_commit = fee_commit;
    send(&mut pool, &cfg, &clock, &mut sc, root, c);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test]
fun transfer2_proved_fee_commit_verifies_inside_the_grace_window() { in_grace(harness::zero_commit()) }

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun transfer2_fee_commit_swapped_for_the_other_accepted_commit_aborts_41005() { in_grace(OTHER_COMMIT) }

#[test, expected_failure(abort_code = 41_004, location = essey_v4_pool::pool)]
fun a_nullifier_spent_by_transfer_aborts_transfer2_41004() {
    stubbed!(|pool, cfg, _admin, sc, clock, root| {
        harness::transfer(pool, cfg, clock, sc.ctx(), root, 10, 20, vector[4, 5, 6, 7], 0);
        send(pool, cfg, clock, sc, root, honest());
    });
}

#[test, expected_failure(abort_code = 41_004, location = essey_v4_pool::pool)]
fun a_nullifier_spent_by_transfer2_aborts_transfer_41004() {
    stubbed!(|pool, cfg, _admin, sc, clock, root| {
        send(pool, cfg, clock, sc, root, honest());
        harness::transfer(pool, cfg, clock, sc.ctx(), root, 20, 11, vector[4, 5, 6, 7], 0);
    });
}

#[test, expected_failure(abort_code = 41_003, location = essey_v4_pool::pool)]
fun transfer2_duplicate_nullifier_aborts_41003() {
    let mut c = honest();
    c.n1 = c.n0;
    stub_send(c);
}

#[test, expected_failure(abort_code = 41_002, location = essey_v4_pool::pool)]
fun transfer2_unknown_root_aborts_41002() {
    stubbed!(|pool, cfg, _admin, sc, clock, root| send(pool, cfg, clock, sc, root + 1, honest()));
}

#[test]
fun transfer2_spends_against_a_root_of_a_rolled_tree() {
    stubbed!(|pool, cfg, _admin, sc, clock, root| {
        pool::set_next_index_for_testing(pool, pool::cap_leaves() - pool::heartbeat_reserve());
        pool::roll_tree(pool);
        pool::set_next_index_for_testing(pool, pool::cap_leaves() - pool::heartbeat_reserve());
        pool::roll_tree(pool);
        assert_eq!(pool.tree_no(), 2);
        send(pool, cfg, clock, sc, root, honest());
        assert!(pool.is_spent(10) && pool.is_spent(11));
        assert_eq!(pool.next_index(), 4);
    });
}

#[test, expected_failure(abort_code = 41_033, location = essey_v4_pool::pool)]
fun transfer2_one_cap_ct_aborts_41033() {
    let mut c = honest();
    c.cap_ct = vector[201];
    stub_send(c);
}

#[test, expected_failure(abort_code = 41_033, location = essey_v4_pool::pool)]
fun transfer2_three_cap_ct_abort_41033() {
    let mut c = honest();
    c.cap_ct = vector[201, 202, 203];
    stub_send(c);
}

#[test, expected_failure(abort_code = 41_033, location = essey_v4_pool::pool)]
fun transfer2_no_cap_ct_aborts_41033() {
    let mut c = honest();
    c.cap_ct = vector[];
    stub_send(c);
}

#[test, expected_failure(abort_code = 41_014, location = essey_v4_pool::pool)]
fun transfer2_cap_ct0_at_r_aborts_41014() {
    let mut c = honest();
    c.cap_ct = vector[domains::r(), 202];
    stub_send(c);
}

#[test, expected_failure(abort_code = 41_014, location = essey_v4_pool::pool)]
fun transfer2_cap_ct1_at_r_aborts_41014() {
    let mut c = honest();
    c.cap_ct = vector[201, domains::r()];
    stub_send(c);
}

#[test]
fun transfer2_takes_the_largest_field_values() {
    let top = domains::r() - 1;
    let mut c = honest();
    c.cap_ct = vector[top, top];
    c.eph_x = top;
    c.eph_y = top;
    c.fee_ct = top;
    stub_send(c);
}

#[test, expected_failure(abort_code = 41_014, location = essey_v4_pool::pool)]
fun transfer2_eph_x_at_r_aborts_41014() {
    let mut c = honest();
    c.eph_x = domains::r();
    stub_send(c);
}

#[test, expected_failure(abort_code = 41_014, location = essey_v4_pool::pool)]
fun transfer2_eph_y_at_r_aborts_41014() {
    let mut c = honest();
    c.eph_y = domains::r();
    stub_send(c);
}

#[test, expected_failure(abort_code = 41_014, location = essey_v4_pool::pool)]
fun transfer2_fee_ct_at_r_aborts_41014() {
    let mut c = honest();
    c.fee_ct = domains::r();
    stub_send(c);
}

#[test, expected_failure(abort_code = 41_014, location = essey_v4_pool::pool)]
fun transfer2_leaf_at_r_aborts_41014() {
    let mut c = honest();
    c.outs = vector[4, 5, 6, domains::r()];
    stub_send(c);
}

#[test, expected_failure(abort_code = 41_014, location = essey_v4_pool::pool)]
fun transfer2_nullifier_at_r_aborts_41014() {
    let mut c = honest();
    c.n1 = domains::r();
    stub_send(c);
}

#[test, expected_failure(abort_code = 41_010, location = essey_v4_pool::pool)]
fun transfer2_two_leaves_abort_41010() {
    let mut c = honest();
    c.outs = vector[4, 5];
    c.encs = harness::encs(2);
    stub_send(c);
}

#[test, expected_failure(abort_code = 41_010, location = essey_v4_pool::pool)]
fun transfer2_six_leaves_abort_41010() {
    let mut c = honest();
    c.outs = vector[4, 5, 6, 7, 8, 9];
    c.encs = harness::encs(6);
    stub_send(c);
}

#[test, expected_failure(abort_code = 41_017, location = essey_v4_pool::pool)]
fun transfer2_three_encs_abort_41017() {
    let mut c = honest();
    c.encs = harness::encs(3);
    stub_send(c);
}

#[test, expected_failure(abort_code = 41_017, location = essey_v4_pool::pool)]
fun transfer2_short_enc_aborts_41017() {
    let mut c = honest();
    c.encs.pop_back();
    c.encs.push_back(vector[0x11]);
    stub_send(c);
}

#[test, expected_failure(abort_code = 41_015, location = essey_v4_pool::pool)]
fun transfer2_relayer_fee_other_than_the_pools_aborts_41015() {
    let mut c = honest();
    c.relayer_fee = 1;
    stub_send(c);
}

#[test, expected_failure(abort_code = 41_018, location = essey_v4_pool::pool)]
fun transfer2_fee_with_no_relayer_aborts_41018() {
    stubbed!(|pool, cfg, _admin, sc, clock, root| {
        pool::set_relayer_fee_for_testing(pool, 7);
        let mut c = honest();
        c.relayer_fee = 7;
        c.relayer = @0x0;
        send(pool, cfg, clock, sc, root, c);
    });
}

#[test, expected_failure(abort_code = 41_006, location = essey_v4_pool::pool)]
fun transfer2_unaccepted_fee_commit_aborts_41006() {
    let mut c = honest();
    c.fee_commit = c.fee_commit + 1;
    stub_send(c);
}

#[test, expected_failure(abort_code = 41_031, location = essey_v4_pool::pool)]
fun transfer2_now_s_off_the_15_s_grid_aborts_41031() { after_ms(0, NOW_S - 1) }

#[test, expected_failure(abort_code = 41_031, location = essey_v4_pool::pool)]
fun transfer2_now_s_on_a_5_s_step_aborts_41031() { after_ms(0, NOW_S - 5) }

#[test, expected_failure(abort_code = 41_031, location = essey_v4_pool::pool)]
fun transfer2_now_s_on_a_3_s_step_aborts_41031() { after_ms(0, NOW_S - 3) }

#[test, expected_failure(abort_code = 41_032, location = essey_v4_pool::pool)]
fun transfer2_now_s_ahead_of_the_clock_aborts_41032() { after_ms(0, NOW_S + 15) }

/// The clock's second is floored: 14.999 s into a grid step, the next grid point is still ahead.
#[test, expected_failure(abort_code = 41_032, location = essey_v4_pool::pool)]
fun transfer2_now_s_ahead_of_a_mid_step_clock_aborts_41032() {
    after_ms(14_999, NOW_S + 15)
}

#[test, expected_failure(abort_code = 41_032, location = essey_v4_pool::pool)]
fun transfer2_now_s_135_s_old_aborts_41032() { after_ms(0, NOW_S - 135) }

#[test, expected_failure(abort_code = 41_032, location = essey_v4_pool::pool)]
fun transfer2_now_s_121_s_behind_the_clock_aborts_41032() { after_ms(1_000, NOW_S - 120) }

#[test]
fun transfer2_now_s_exactly_120_s_old_passes() { after_ms(0, NOW_S - 120) }

#[test]
fun transfer2_now_s_at_the_clocks_second_passes() { after_ms(999, NOW_S) }

#[test, expected_failure(abort_code = 41_029, location = essey_v4_pool::pool)]
fun transfer2_on_an_exit_only_pool_aborts_41029() {
    stubbed!(|pool, cfg, admin, sc, clock, root| {
        pool::set_mode(admin, pool, 1);
        send(pool, cfg, clock, sc, root, honest());
    });
}

#[test, expected_failure(abort_code = 41_001, location = essey_v4_pool::pool)]
fun transfer2_on_a_closed_pool_aborts_41001() {
    stubbed!(|pool, cfg, admin, sc, clock, root| {
        pool::set_mode(admin, pool, 2);
        send(pool, cfg, clock, sc, root, honest());
    });
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun transfer2_on_a_pool_migrated_past_this_code_aborts_41020() {
    stubbed!(|pool, cfg, _admin, sc, clock, root| {
        pool::set_version_for_testing(pool, 3);
        send(pool, cfg, clock, sc, root, honest());
    });
}

#[test, expected_failure(abort_code = 41_020, location = essey_v4_pool::pool)]
fun transfer2_on_an_unmigrated_pool_aborts_41020() {
    stubbed!(|pool, cfg, _admin, sc, clock, root| {
        pool::set_version_for_testing(pool, 1);
        send(pool, cfg, clock, sc, root, honest());
    });
}

/// New business: the four leaves must leave the heartbeat reserve free.
#[test]
fun transfer2_fills_the_tree_up_to_the_heartbeat_reserve() {
    stubbed!(|pool, cfg, _admin, sc, clock, root| {
        pool::set_next_index_for_testing(pool, pool::cap_leaves() - pool::heartbeat_reserve() - 4);
        send(pool, cfg, clock, sc, root, honest());
    });
}

#[test, expected_failure(abort_code = 41_007, location = essey_v4_pool::pool)]
fun transfer2_into_the_heartbeat_reserve_aborts_41007() {
    stubbed!(|pool, cfg, _admin, sc, clock, root| {
        pool::set_next_index_for_testing(pool, pool::cap_leaves() - pool::heartbeat_reserve() - 2);
        send(pool, cfg, clock, sc, root, honest());
    });
}
