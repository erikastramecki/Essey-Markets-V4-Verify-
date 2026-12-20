#[test_only]
module essey_v4_pool::pool_tests;

use essey_v3_config::domains;
use essey_v3_config::fee_config::{Self, FeeAdminCap, FeeConfig, FeeConfigUpdated};
use essey_v4_pool::harness::{Self, enc};
use essey_v4_pool::pool::{Self, Pool};
use std::unit_test::assert_eq;
use sui::bcs;
use sui::coin;
use sui::event;
use essey_v4_pool::pool::PoolAdminCap;
use sui::sui::SUI;
use sui::test_scenario::{Self as ts};

const AMOUNT: u64 = 0x0102030405060708;

#[test]
fun the_abort_codes_match_the_register() {
    let codes = pool::abort_codes_for_testing();
    let expect = vector[
        41_001, 41_002, 41_003, 41_004, 41_005, 41_006, 41_007, 41_008, 41_009,
        41_010, 41_011, 41_012, 41_013, 41_014, 41_015, 41_016, 41_017, 41_018,
        41_019, 41_020, 41_021, 41_022, 41_023, 41_024, 41_027, 41_028, 41_029, 41_030,
    ];
    assert_eq!(codes, expect);
    assert_eq!(pool::depth(), 20);
    assert_eq!(pool::cap_leaves(), 1048576);
    assert_eq!(pool::enc_len(), 128);
    assert_eq!(pool::ext_kind_transfer(), 1);
    assert_eq!(pool::ext_kind_withdraw(), 2);
    assert_eq!(domains::r(), essey_v4_pool::merkle_tree::field_modulus());
}

#[test]
fun pool_creation_emits_only_pool_event() {
    let (mut sc, clock) = harness::start();
    sc.next_tx(harness::admin());
    let fee_cap = ts::take_from_address<FeeAdminCap>(&sc, harness::admin());
    fee_config::create<SUI>(&fee_cap, harness::zero_commit(), sc.ctx());
    ts::return_to_address(harness::admin(), fee_cap);
    sc.next_tx(harness::admin());
    let cfg = sc.take_shared<FeeConfig<SUI>>();
    let cfg_id = object::id(&cfg);
    let admin = ts::take_from_address<PoolAdminCap>(&sc, harness::admin());
    pool::new_for_testing<SUI>(&admin, &cfg, 0, 9, sc.ctx());
    let ev = event::events_by_type<pool::PoolEvent>();
    assert_eq!(ev.length(), 1);
    assert_eq!(event::events_by_type<pool::PoolCommitment<SUI>>().length(), 0);
    assert_eq!(event::events_by_type<pool::NewNullifier>().length(), 0);
    let event_id = pool::pool_event_id(&ev[0]);
    ts::return_shared(cfg);
    ts::return_to_address(harness::admin(), admin);
    let effects = sc.next_tx(harness::admin());
    assert_eq!(effects.num_user_events(), 1);
    let pool = sc.take_shared<Pool<SUI>>();
    assert_eq!(object::id(&pool), event_id);
    assert_eq!(pool.fee_cfg_id(), cfg_id);
    assert_eq!(pool.version(), 2);
    assert_eq!(pool.denominations(), pool::denoms_for(9));
    assert_eq!(pool.mode(), 0);
    assert!(pool.is_known_root(pool.root()));
    ts::return_shared(pool);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_001, location = essey_v4_pool::pool)]
fun a_closed_pool_refuses_a_deposit() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    pool::set_mode(&admin, &mut pool, 2);
    assert_eq!(pool.mode(), 2);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 10, 2, 3);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_006, location = essey_v4_pool::pool)]
fun pool_fee_commit_stale_aborts_41006() {
    let (mut sc, mut clock) = harness::start();
    let (old, _) = harness::boot(&mut sc);
    let (mut pool, mut cfg, admin, faucet) = harness::open(&mut sc);
    let fee_cap = ts::take_from_address<FeeAdminCap>(&sc, harness::admin());
    let updated_at = clock.timestamp_ms() + harness::hour();
    clock.set_for_testing(updated_at);
    fee_config::update(&fee_cap, &mut cfg, 9, 0, &clock);
    clock.set_for_testing(updated_at + 1);
    harness::stub(&mut pool);
    pool::allow_amount_for_testing(&mut pool, 10);
    pool::deposit<SUI>(
        &mut pool, &cfg, coin::mint_for_testing<SUI>(10, sc.ctx()), vector[1], 2, 3, 1, 2, 3,
        old, enc(), enc(), &clock, sc.ctx(),
    );
    ts::return_to_address(harness::admin(), fee_cap);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test]
fun pool_fee_commit_prev_in_grace_ok() {
    let (mut sc, mut clock) = harness::start();
    let (old, _) = harness::boot(&mut sc);
    let (mut pool, mut cfg, admin, faucet) = harness::open(&mut sc);
    let fee_cap = ts::take_from_address<FeeAdminCap>(&sc, harness::admin());
    fee_config::update(&fee_cap, &mut cfg, 9, harness::hour(), &clock);
    let grace_instant = clock.timestamp_ms() + harness::hour();
    clock.set_for_testing(grace_instant);
    assert_eq!(pool::folded_fee_version(&cfg, old, &clock), 1);
    assert_eq!(pool::folded_fee_version(&cfg, 9, &clock), 2);
    harness::stub(&mut pool);
    pool::allow_amount_for_testing(&mut pool, 10);
    pool::deposit<SUI>(
        &mut pool, &cfg, coin::mint_for_testing<SUI>(10, sc.ctx()), vector[1], 2, 3, 1, 2, 3,
        old, enc(), enc(), &clock, sc.ctx(),
    );
    assert_eq!(pool.balance(), 10);
    ts::return_to_address(harness::admin(), fee_cap);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test]
fun pool_events_only_allowed() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), AMOUNT, 2, 3);
    let commits = event::events_by_type<pool::PoolCommitment<SUI>>();
    assert_eq!(commits.length(), 2);
    assert_eq!(event::events_by_type<pool::NewNullifier>().length(), 0);
    assert_eq!(event::events_by_type<pool::PoolEvent>().length(), 0);
    assert_eq!(event::events_by_type<FeeConfigUpdated>().length(), 0);
    let amount = AMOUNT;
    let amount_bytes = bcs::to_bytes(&amount);
    let fresh = bcs::to_bytes(&harness::fresh());
    let mut i = 0;
    while (i < commits.length()) {
        let (_, _, enc_note) = pool::commitment_parts(&commits[i]);
        let bytes = bcs::to_bytes(&commits[i]);
        assert!(!contains(&bytes, &amount_bytes));
        assert!(!contains(&bytes, &fresh));
        assert_eq!(enc_note.length(), 128);
        i = i + 1;
    };
    harness::shut(pool, cfg, admin, faucet);
    let effects = sc.next_tx(harness::admin());
    assert_eq!(effects.num_user_events(), 2);
    harness::end(sc, clock);
}

#[test]
fun pool_events_carry_no_amount_or_address() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open_as(&mut sc, harness::relayer());
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), AMOUNT, 2, 3);
    let root = pool.root();
    harness::withdraw(&mut pool, &cfg, &clock, sc.ctx(), root, 30, 31, 400, harness::fresh(), 0);
    let amount = AMOUNT;
    let amount_bytes = bcs::to_bytes(&amount);
    let paid = bcs::to_bytes(&400u64);
    let fresh = bcs::to_bytes(&harness::fresh());
    let relayer = bcs::to_bytes(&harness::relayer());
    let commits = event::events_by_type<pool::PoolCommitment<SUI>>();
    let nulls = event::events_by_type<pool::NewNullifier>();
    assert!(commits.length() > 0);
    assert_eq!(nulls.length(), 2);
    let mut i = 0;
    while (i < commits.length()) {
        let bytes = bcs::to_bytes(&commits[i]);
        assert!(!contains(&bytes, &amount_bytes));
        assert!(!contains(&bytes, &paid));
        assert!(!contains(&bytes, &fresh));
        assert!(!contains(&bytes, &relayer));
        i = i + 1;
    };
    i = 0;
    while (i < nulls.length()) {
        let bytes = bcs::to_bytes(&nulls[i]);
        assert!(!contains(&bytes, &fresh));
        assert!(!contains(&bytes, &relayer));
        assert!(!contains(&bytes, &paid));
        i = i + 1;
    };
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test]
fun pool_dep_digest_uses_native_poseidon() {
    let h = pool::h_ctx_dep(10, 10, 4, 1, 2, 3, 1);
    let again = sui::poseidon::poseidon_bn254(&vector[domains::dom_dep(), 10, 10, 4, 1, 2, 3, 1]);
    assert_eq!(pool::dep_fee_base(false, 10), 10);
    assert_eq!(pool::dep_fee_base(true, 10), 0);
    assert_eq!(h, again);
    let ext = pool::ext_hash(0, @0x0, harness::relayer(), 0, pool::ext_kind_transfer());
    let ctx = pool::h_ctx_js(0, ext, 4, 1, 2, 3, 1, 7);
    let manual = sui::poseidon::poseidon_bn254(&vector[domains::dom_js(), 0, ext, 4, 1, 2, 3, 1, 7]);
    assert_eq!(ctx, manual);
    assert!(ctx != pool::h_ctx_js(0, ext, 4, 1, 2, 3, 1, 0));
    assert_eq!(pool::public_amount_withdraw(5), domains::r() - 5);
}

fun contains(hay: &vector<u8>, needle: &vector<u8>): bool {
    if (needle.length() == 0 || hay.length() < needle.length()) return false;
    let last = hay.length() - needle.length();
    let mut i = 0;
    while (i <= last) {
        let mut j = 0;
        while (j < needle.length()) {
            if (hay[i + j] != needle[j]) break;
            j = j + 1;
        };
        if (j == needle.length()) return true;
        i = i + 1;
    };
    false
}
