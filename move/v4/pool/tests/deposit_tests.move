#[test_only]
module essey_v4_pool::deposit_tests;

use essey_v3_config::domains;
use essey_v3_config::fee_config::{Self, FeeAdminCap, FeeConfig};
use essey_v4_pool::dev_keys;
use essey_v4_pool::harness::{Self, enc};
use essey_v4_pool::pool::{Self, FaucetCap, Pool, PoolAdminCap};
use essey_v4_pool::pool_vk::{Self, VerifyingKey};
use std::unit_test::assert_eq;
use sui::coin;
use sui::event;
use sui::hash::blake2b256;
use sui::poseidon::poseidon_bn254;
use sui::sui::SUI;
use sui::test_scenario::{Self as ts};

const UNKNOWN_KIND: u8 = 13;

#[test]
fun pool_deposit_commitment_only_args() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 1_000, 2, 3);
    let ev = event::events_by_type<pool::PoolCommitment<SUI>>();
    assert_eq!(ev.length(), 2);
    let (index, commitment, enc_note) = pool::commitment_parts(&ev[0]);
    assert_eq!(index, 0);
    assert_eq!(commitment, 2);
    assert_eq!(enc_note.length(), 128);
    let (index1, fee_note, _) = pool::commitment_parts(&ev[1]);
    assert_eq!(index1, 1);
    assert_eq!(fee_note, 3);
    assert_eq!(pool.balance(), 1_000);
    assert_eq!(event::events_by_type<pool::NewNullifier>().length(), 0);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun pool_deposit_bad_proof_aborts_41005() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    let vk_id = pool::issue_vk(&admin, pool_vk::kind_dep(), dev_keys::vk_deposit(), sc.ctx());
    harness::shut(pool, cfg, admin, faucet);
    sc.next_tx(harness::admin());
    let vk = ts::take_shared_by_id<VerifyingKey>(&sc, vk_id);
    let (mut pool, cfg, admin, faucet) = (
        sc.take_shared<Pool<SUI>>(),
        sc.take_shared<FeeConfig<SUI>>(),
        ts::take_from_address<PoolAdminCap>(&sc, harness::admin()),
        ts::take_from_address<FaucetCap>(&sc, harness::admin()),
    );
    pool::pin_vk(&admin, &mut pool, &vk);
    pool::allow_amount_for_testing(&mut pool, 1_000);
    pool::deposit<SUI>(
        &mut pool, &cfg, coin::mint_for_testing<SUI>(1_000, sc.ctx()), dev_keys::proof_deposit(),
        2, 3, 1, 2, 3, harness::zero_commit(), enc(), enc(), &clock, sc.ctx(),
    );
    ts::return_shared(vk);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test]
fun pool_spike_deposit_vk_verifies() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    let bytes = dev_keys::vk_deposit();
    let vk_id = pool::issue_vk(&admin, pool_vk::kind_dep(), bytes, sc.ctx());
    harness::shut(pool, cfg, admin, faucet);
    sc.next_tx(harness::admin());
    let mut vk = ts::take_shared_by_id<VerifyingKey>(&sc, vk_id);
    let (mut pool, cfg, admin, faucet) = (
        sc.take_shared<Pool<SUI>>(),
        sc.take_shared<FeeConfig<SUI>>(),
        ts::take_from_address<PoolAdminCap>(&sc, harness::admin()),
        ts::take_from_address<FaucetCap>(&sc, harness::admin()),
    );
    pool::pin_vk(&admin, &mut pool, &vk);
    assert_eq!(pool.vk_version(pool_vk::kind_dep()), 1);
    assert_eq!(pool.vk_hash(pool_vk::kind_dep()), blake2b256(&dev_keys::vk_deposit()));
    assert!(pool::verify_pinned_for_testing(&pool, pool_vk::kind_dep(), dev_keys::pub_deposit(), dev_keys::proof_deposit()));
    let mut flipped = dev_keys::pub_deposit();
    let b = flipped[0];
    *&mut flipped[0] = b ^ 1;
    assert!(!pool::verify_pinned_for_testing(&pool, pool_vk::kind_dep(), flipped, dev_keys::proof_deposit()));
    pool::replace_vk(&admin, &mut vk, dev_keys::vk_js4());
    assert_eq!(vk.version(), 2);
    assert_eq!(pool.vk_version(pool_vk::kind_dep()), 1);
    pool::pin_vk(&admin, &mut pool, &vk);
    assert_eq!(pool.vk_version(pool_vk::kind_dep()), 2);
    ts::return_shared(vk);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test]
fun pool_spike_js4_vk_verifies() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    let vk_id = pool::issue_vk(&admin, pool_vk::kind_js4(), dev_keys::vk_js4(), sc.ctx());
    harness::shut(pool, cfg, admin, faucet);
    sc.next_tx(harness::admin());
    let vk = ts::take_shared_by_id<VerifyingKey>(&sc, vk_id);
    let (mut pool, cfg, admin, faucet) = (
        sc.take_shared<Pool<SUI>>(),
        sc.take_shared<FeeConfig<SUI>>(),
        ts::take_from_address<PoolAdminCap>(&sc, harness::admin()),
        ts::take_from_address<FaucetCap>(&sc, harness::admin()),
    );
    pool::pin_vk(&admin, &mut pool, &vk);
    assert!(pool::verify_pinned_for_testing(&pool, pool_vk::kind_js4(), dev_keys::pub_js4(), dev_keys::proof_js4()));
    ts::return_shared(vk);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_019, location = essey_v4_pool::pool)]
fun pool_dep_vk_unpinned_aborts_41019() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 10, 2, 3);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_019, location = essey_v4_pool::pool)]
fun pool_js4_vk_unpinned_aborts_41019() { verify_unpinned(pool_vk::kind_js4()) }

#[test, expected_failure(abort_code = 41_013, location = essey_v4_pool::pool)]
fun pool_verify_unknown_kind_aborts_41013() { verify_unpinned(UNKNOWN_KIND) }

fun verify_unpinned(kind: u8) {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::verify_pinned_for_testing(&pool, kind, dev_keys::pub_js4(), dev_keys::proof_js4());
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_013, location = essey_v4_pool::pool)]
fun issue_vk_unknown_kind_aborts_41013() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::issue_vk(&admin, UNKNOWN_KIND, dev_keys::vk_deposit(), sc.ctx());
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_013, location = essey_v4_pool::pool_vk)]
fun pool_vk_issue_unknown_kind_aborts_41013() {
    let mut sc = ts::begin(harness::admin());
    pool_vk::share(pool_vk::issue(UNKNOWN_KIND, dev_keys::vk_deposit(), sc.ctx()));
    sc.end();
}

#[test, expected_failure(abort_code = 41_013, location = essey_v4_pool::pool)]
fun vk_version_unknown_kind_aborts_41013() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool.vk_version(UNKNOWN_KIND);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_013, location = essey_v4_pool::pool)]
fun vk_hash_unknown_kind_aborts_41013() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool.vk_hash(UNKNOWN_KIND);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test]
fun pool_faucet_requires_cap() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    pool::fund_faucet(&admin, &mut pool, coin::mint_for_testing<SUI>(500, sc.ctx()));
    pool::set_faucet_grant(&admin, &mut pool, 200);
    pool::faucet_grant<SUI>(
        &mut pool, &faucet, &cfg, vector[1], 8, 9, 1, 2, 3, harness::zero_commit(), enc(), enc(), &clock,
    );
    assert_eq!(pool.balance(), 200);
    assert_eq!(pool.faucet_balance(), 300);
    let ev = event::events_by_type<pool::PoolCommitment<SUI>>();
    assert_eq!(ev.length(), 2);
    let (_, note, _) = pool::commitment_parts(&ev[0]);
    assert_eq!(note, 8);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

/// E-21. fee_bps = 100 would charge a deposit. The faucet statement pins base 0, and
/// `fee = bps==0 ? 0 : clamp(floor(base*bps/10^4), min, min(max, base))` is then 0.
/// The grant is credited in full.
#[test]
fun pool_faucet_nonzero_bps_still_pays_fee_zero() {
    let grant = 10_000u64;
    let bps = 100u64;
    let fee_min = 1u64;
    let fee_max = 50u64;
    assert_eq!(fee_of(0, bps, fee_min, fee_max), 0);
    assert_eq!(fee_of(grant, bps, fee_min, fee_max), fee_max);
    assert_eq!(pool::dep_fee_base(true, grant), 0);
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, mut cfg, admin, faucet) = harness::open(&mut sc);
    let fee_cap = ts::take_from_address<FeeAdminCap>(&sc, harness::admin());
    let commit = poseidon_bn254(&vector[
        domains::dom_fee(), (bps as u256), (fee_min as u256), (fee_max as u256), 2, 3, 4, 5, 2,
    ]);
    fee_config::update(&fee_cap, &mut cfg, commit, 0, &clock);
    assert_eq!(cfg.version(), 2);
    harness::stub(&mut pool);
    pool::fund_faucet(&admin, &mut pool, coin::mint_for_testing<SUI>(grant, sc.ctx()));
    pool::set_faucet_grant(&admin, &mut pool, grant);
    pool::faucet_grant<SUI>(
        &mut pool, &faucet, &cfg, vector[1], 8, 9, 1, 2, 3, commit, enc(), enc(), &clock,
    );
    assert_eq!(pool.balance(), grant);
    assert_eq!(pool.faucet_balance(), 0);
    let pinned = pool::h_ctx_dep(grant as u256, 0, commit, 1, 2, 3, cfg.version() as u256);
    let charged = pool::h_ctx_dep(grant as u256, grant as u256, commit, 1, 2, 3, cfg.version() as u256);
    assert!(pinned != charged);
    assert_eq!(
        pinned,
        pool::h_ctx_dep(grant as u256, pool::dep_fee_base(true, grant), commit, 1, 2, 3, 2),
    );
    ts::return_to_address(harness::admin(), fee_cap);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

fun fee_of(base: u64, bps: u64, fee_min: u64, fee_max: u64): u64 {
    if (bps == 0) return 0;
    let q = (((base as u128) * (bps as u128)) / 10_000u128) as u64;
    let cap = if (fee_max < base) fee_max else base;
    let lo = if (fee_min < cap) fee_min else cap;
    if (q < lo) lo else if (q > cap) cap else q
}

#[test, expected_failure(abort_code = 41_012, location = essey_v4_pool::pool)]
fun pool_faucet_empty_aborts_41012() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    pool::set_faucet_grant(&admin, &mut pool, 1);
    pool::faucet_grant<SUI>(
        &mut pool, &faucet, &cfg, vector[1], 8, 9, 1, 2, 3, harness::zero_commit(), enc(), enc(), &clock,
    );
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

/// Zero is no denomination, so the denomination rule refuses it before anything else.
#[test, expected_failure(abort_code = 41_023, location = essey_v4_pool::pool)]
fun pool_deposit_zero_aborts_41023() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    pool::deposit<SUI>(
        &mut pool, &cfg, coin::mint_for_testing<SUI>(0, sc.ctx()), vector[1], 2, 3, 1, 2, 3,
        harness::zero_commit(), enc(), enc(), &clock, sc.ctx(),
    );
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_017, location = essey_v4_pool::pool)]
fun pool_enc_len_aborts_41017() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    pool::allow_amount_for_testing(&mut pool, 10);
    pool::deposit<SUI>(
        &mut pool, &cfg, coin::mint_for_testing<SUI>(10, sc.ctx()), vector[1], 2, 3, 1, 2, 3,
        harness::zero_commit(), vector[1], enc(), &clock, sc.ctx(),
    );
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_014, location = essey_v4_pool::pool)]
fun pool_field_ge_r_aborts_41014() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 10, essey_v3_config::domains::r(), 3);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_016, location = essey_v4_pool::pool)]
fun pool_fee_cfg_mismatch_aborts_41016() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    sc.next_tx(harness::admin());
    let fee_cap = ts::take_from_address<FeeAdminCap>(&sc, harness::admin());
    fee_config::create<SUI>(&fee_cap, 9, sc.ctx());
    ts::return_to_address(harness::admin(), fee_cap);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 10, 2, 3);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}
