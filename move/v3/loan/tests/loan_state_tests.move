#[test_only]
module essey_v3::loan_state_tests;

use essey_v3::collateral_tests::good_ct;
use essey_v3::entry_kit as kit;
use essey_v3::loan::{Self, LoanUpdated, LoanW3, ShieldedLoan};
use essey_v3::refi;
use essey_v3_config::domains;
use essey_v3_config::fee_config::{Self, FeeAdminCap, FeeConfig};
use essey_v3_config::keys::{Self, KeyAdminCap, KeyRegistry};
use privacy_v3::pool::{Self, Pool, PoolAdminCap};
use sui::clock;
use sui::event;
use sui::poseidon::poseidon_bn254;
use sui::sui::SUI;
use sui::test_scenario::{Self as ts, Scenario};

const ADMIN: address = @0xA11CE;
const KEY: u256 = 0x1234;
const REQ: u256 = 555;
const COLL_COMMIT: u256 = 9;
const CLOSE_MS: u64 = 1_794_000_060_000;
const OPEN_ACTION: u256 =
    6833612828656890387923830878662166751515313107200217692574913316941746265692;

public struct COLL has drop {}

fun market(): ID { object::id_from_address(@0x3A) }

fun pool_c(): ID { object::id_from_address(@0xC011) }

fun new_pool(sc: &mut Scenario): ID {
    sc.next_tx(ADMIN);
    let cfg = sc.take_shared<FeeConfig<SUI>>();
    let cap = sc.take_from_address<PoolAdminCap>(ADMIN);
    pool::new_for_testing<SUI>(&cap, &cfg, 0, 9, sc.ctx());
    ts::return_shared(cfg);
    sc.next_tx(ADMIN);
    let id = ts::most_recent_id_shared<Pool<SUI>>().destroy_some();
    let mut p = sc.take_shared_by_id<Pool<SUI>>(id);
    pool::allow_room<SUI, LoanW3>(&cap, &mut p);
    ts::return_shared(p);
    ts::return_to_address(ADMIN, cap);
    id
}

/// `allow` false leaves `LoanW3` off the key registry's allow-list.
fun start(allow: bool): (Scenario, ID) {
    let mut sc = ts::begin(ADMIN);
    keys::init_for_testing(sc.ctx());
    fee_config::init_for_testing(sc.ctx());
    pool::init_for_testing(sc.ctx());
    sc.next_tx(ADMIN);
    let fee_cap = sc.take_from_address<FeeAdminCap>(ADMIN);
    fee_config::create<SUI>(&fee_cap, 1, sc.ctx());
    ts::return_to_address(ADMIN, fee_cap);
    let pool_l = new_pool(&mut sc);
    sc.next_tx(ADMIN);
    if (allow) {
        let cap = sc.take_from_address<KeyAdminCap>(ADMIN);
        let mut reg = sc.take_shared<KeyRegistry>();
        keys::allow<LoanW3>(&cap, &mut reg);
        ts::return_shared(reg);
        ts::return_to_address(ADMIN, cap);
        sc.next_tx(ADMIN);
    };
    (sc, pool_l)
}

fun draft(sc: &mut Scenario, reg: &mut KeyRegistry, key: u256, pool_l: ID): ShieldedLoan<COLL, SUI> {
    draft_with(sc, reg, key, pool_l, COLL_COMMIT)
}

fun draft_with(
    sc: &mut Scenario,
    reg: &mut KeyRegistry,
    key: u256,
    pool_l: ID,
    coll_commit: u256,
): ShieldedLoan<COLL, SUI> {
    loan::new(
        reg, key, market(), pool_l, pool_c(), 1, 1, 1, 1, 7_000, 9_000, 500, 100, 50, 42, REQ, b"sealed",
        vector[], 0, CLOSE_MS, coll_commit, sc.ctx(),
    )
}

fun draft_keepers(sc: &mut Scenario, keeper_liq: u64, keeper_default: u64): ShieldedLoan<COLL, SUI> {
    let pool_l = object::id_from_address(@0x11);
    let mut reg = sc.take_shared<KeyRegistry>();
    let l = loan::new(
        &mut reg, KEY, market(), pool_l, pool_c(), 1, 1, 1, 1, 7_000, 9_000, 500, keeper_liq,
        keeper_default, 42, REQ, b"sealed", vector[], 0, CLOSE_MS, COLL_COMMIT, sc.ctx(),
    );
    ts::return_shared(reg);
    l
}

#[test]
fun a_loan_stores_keeper_rates_of_9000() {
    let (mut sc, _) = start(true);
    let l = draft_keepers(&mut sc, 9_000, 9_000);
    assert!(l.keeper_bps(4) == 9_000 && l.keeper_bps(5) == 9_000 && l.keeper_bps(7) == 9_000);
    finish(sc, l);
}

#[test, expected_failure(abort_code = 42_032, location = essey_v3::loan)]
fun a_liquidation_keeper_rate_of_9001_aborts_42032() {
    let (mut sc, _) = start(true);
    let _l = draft_keepers(&mut sc, 9_001, 50);
    abort
}

#[test, expected_failure(abort_code = 42_032, location = essey_v3::loan)]
fun a_default_keeper_rate_of_9001_aborts_42032() {
    let (mut sc, _) = start(true);
    let _l = draft_keepers(&mut sc, 100, 9_001);
    abort
}

fun draft_one(sc: &mut Scenario, key: u256, pool_l: ID): ShieldedLoan<COLL, SUI> {
    let mut reg = sc.take_shared<KeyRegistry>();
    let l = draft(sc, &mut reg, key, pool_l);
    ts::return_shared(reg);
    l
}

fun open_hash(l: &ShieldedLoan<COLL, SUI>): u256 { loan::action_hash(KEY, 0, b"open", l.open_args()) }

fun walk(l: &mut ShieldedLoan<COLL, SUI>, path: vector<u8>) {
    path.do!(|s| {
        if (l.state() == loan::state_bidding() || l.state() == loan::state_refi_bidding()) {
            l.settle_round_for_testing();
        };
        l.set_state(s)
    });
}

/// REFI_BIDDING through `refi::open_refi`, with round 1 OPEN.
fun in_refi(sc: &mut Scenario, pool_l: ID): ShieldedLoan<COLL, SUI> {
    let mut l = draft_one(sc, KEY, pool_l);
    walk(&mut l, vector[loan::state_bidding(), loan::state_active()]);
    let mut clock = clock::create_for_testing(sc.ctx());
    clock.set_for_testing(CLOSE_MS - 3_600_000);
    let close = loan::close_after_for_testing(clock.timestamp_ms(), 1);
    let args = refi::open_refi_args(object::id(&l), pool_l, REQ + 1, &vector[], &kit::memo(), close);
    let pass = kit::pass(42, KEY, loan::action_hash(KEY, 0, b"refi", args));
    refi::open_refi(&mut l, pass, REQ + 1, vector[], kit::memo(), close, &clock);
    clock.destroy_for_testing();
    l
}

fun finish(sc: Scenario, l: ShieldedLoan<COLL, SUI>) {
    l.share_for_testing();
    sc.end();
}

#[test]
fun loan_new_request_returns_by_value() {
    let (mut sc, pool_l) = start(true);
    let mut reg = sc.take_shared<KeyRegistry>();
    let l = draft(&mut sc, &mut reg, KEY, pool_l);
    assert!(l.state() == loan::state_draft());
    assert!(l.loan_key() == KEY && l.market_id() == market());
    assert!(l.terms_commit() == 0 && l.req_commit() == REQ);
    assert!(l.round_status_for_testing(0) == 0 && l.nonce_for_testing() == 0);
    assert!(!l.coll_for_testing().is_locked());
    let (kind, bound) = keys::bound(&reg, KEY);
    assert!(kind == keys::kind_loan() && bound == object::id(&l));
    ts::return_shared(reg);
    finish(sc, l);
}

#[test, expected_failure(abort_code = 40_021, location = essey_v3_config::keys)]
fun loan_key_reuse_aborts_40021() {
    let (mut sc, pool_l) = start(true);
    let mut reg = sc.take_shared<KeyRegistry>();
    let _first = draft(&mut sc, &mut reg, KEY, pool_l);
    let _second = draft(&mut sc, &mut reg, KEY, pool_l);
    abort
}

#[test, expected_failure(abort_code = 40_022, location = essey_v3_config::keys)]
fun loan_key_zero_aborts_40022() {
    let (mut sc, pool_l) = start(true);
    let _l = draft_one(&mut sc, 0, pool_l);
    abort
}

#[test, expected_failure(abort_code = 40_023, location = essey_v3_config::keys)]
fun loan_witness_not_allowed_aborts_40023() {
    let (mut sc, pool_l) = start(false);
    let _l = draft_one(&mut sc, KEY, pool_l);
    abort
}

#[test]
fun set_state_table_is_exactly_the_spec() {
    let allowed = vector[
        vector[0, 1], vector[0, 7], vector[1, 2], vector[1, 7], vector[2, 8], vector[8, 2],
        vector[2, 3], vector[2, 4], vector[2, 5], vector[8, 3], vector[8, 4], vector[8, 5],
        vector[3, 6], vector[7, 6],
    ];
    let mut legal = 0u64;
    11u8.do!(|from| 11u8.do!(|to| {
        let want = allowed.contains(&vector[from, to]);
        assert!(loan::legal_for_testing(from, to) == want);
        if (want) legal = legal + 1;
    }));
    assert!(legal == 14);
}

#[test]
fun set_state_walks_the_life() {
    let (mut sc, pool_l) = start(true);
    let mut l = draft_one(&mut sc, KEY, pool_l);
    walk(&mut l, vector[1, 2, 8, 2, 3]);
    assert!(l.state() == loan::state_repaid());
    l.set_state(loan::state_closed());
    assert!(l.state() == loan::state_closed());
    finish(sc, l);
}

#[test]
fun set_state_reaches_repaid_with_locked_collateral() {
    let (mut sc, pool_l) = start(true);
    let mut l = draft_one(&mut sc, KEY, pool_l);
    l.lock_collateral(COLL_COMMIT, good_ct(KEY, 0));
    walk(&mut l, vector[1, 2, 3]);
    assert!(l.state() == loan::state_repaid() && l.coll_for_testing().is_locked());
    finish(sc, l);
}

/// file U B1: the guard is on the target state, so REPAID is refused like CANCELLED. The lock
/// lands at REPAID, so the close is the only step a locked loan takes here.
#[test, expected_failure(abort_code = 42_031, location = essey_v3::loan)]
fun set_state_repaid_to_closed_with_locked_collateral_aborts_42031() {
    let (mut sc, pool_l) = start(true);
    let mut l = draft_one(&mut sc, KEY, pool_l);
    walk(&mut l, vector[1, 2, 3]);
    l.lock_collateral(COLL_COMMIT, good_ct(KEY, 0));
    l.set_state(loan::state_closed());
    abort
}

#[test, expected_failure(abort_code = 42_001, location = essey_v3::loan)]
fun set_state_illegal_step_to_closed_with_locked_collateral_aborts_42001() {
    let (mut sc, pool_l) = start(true);
    let mut l = draft_one(&mut sc, KEY, pool_l);
    l.lock_collateral(COLL_COMMIT, good_ct(KEY, 0));
    walk(&mut l, vector[1, 2]);
    l.set_state(loan::state_closed());
    abort
}

#[test]
fun set_state_repaid_to_closed_once_the_collateral_is_unlocked() {
    let (mut sc, pool_l) = start(true);
    let mut l = draft_one(&mut sc, KEY, pool_l);
    l.lock_collateral(COLL_COMMIT, good_ct(KEY, 0));
    walk(&mut l, vector[1, 2, 8, 3]);
    l.coll_mut().unlock();
    l.set_state(loan::state_closed());
    assert!(l.state() == loan::state_closed());
    finish(sc, l);
}

#[test, expected_failure(abort_code = 42_001, location = essey_v3::loan)]
fun set_state_draft_to_active_aborts_42001() {
    let (mut sc, pool_l) = start(true);
    let mut l = draft_one(&mut sc, KEY, pool_l);
    l.set_state(loan::state_active());
    abort
}

#[test, expected_failure(abort_code = 42_001, location = essey_v3::loan)]
fun set_state_liquidated_to_closed_aborts_42001() {
    let (mut sc, pool_l) = start(true);
    let mut l = draft_one(&mut sc, KEY, pool_l);
    walk(&mut l, vector[1, 2, 4]);
    l.set_state(loan::state_closed());
    abort
}

#[test, expected_failure(abort_code = 42_001, location = essey_v3::loan)]
fun set_state_out_of_closed_aborts_42001() {
    let (mut sc, pool_l) = start(true);
    let mut l = draft_one(&mut sc, KEY, pool_l);
    walk(&mut l, vector[1, 7, 6]);
    l.set_state(loan::state_active());
    abort
}

#[test]
fun cancel_open_round_cancels_the_round() {
    let (mut sc, pool_l) = start(true);
    let mut l = in_refi(&mut sc, pool_l);
    l.cancel_open_round();
    assert!(l.round_status_for_testing(1) == 2 && l.round_status_for_testing(0) == 1);
    assert!(l.state() == loan::state_refi_bidding());
    l.set_state(loan::state_liquidated());
    finish(sc, l);
}

#[test, expected_failure(abort_code = 42_001, location = essey_v3::loan)]
fun cancel_open_round_when_active_aborts_42001() {
    let (mut sc, pool_l) = start(true);
    let mut l = draft_one(&mut sc, KEY, pool_l);
    walk(&mut l, vector[1, 2]);
    l.cancel_open_round();
    abort
}

#[test, expected_failure(abort_code = 42_022, location = essey_v3::loan)]
fun cancel_open_round_twice_aborts_42022() {
    let (mut sc, pool_l) = start(true);
    let mut l = in_refi(&mut sc, pool_l);
    l.cancel_open_round();
    l.cancel_open_round();
    abort
}

#[test]
/// The raw blake2b of this vector is above R, so the expected value pins the reduction.
fun next_action_hashes_then_bumps_the_nonce() {
    let (mut sc, pool_l) = start(true);
    let mut l = draft_one(&mut sc, KEY, pool_l);
    let first = l.next_action(b"open", vector[1, 2, 5]);
    assert!(first == 20196302907471651499358814599847617952151106407016233103473162357725768956398);
    assert!(first == loan::action_hash(KEY, 0, b"open", vector[1, 2, 5]));
    assert!(l.nonce_for_testing() == 1);
    let second = l.next_action(b"open", vector[1, 2, 5]);
    assert!(second == loan::action_hash(KEY, 1, b"open", vector[1, 2, 5]) && second != first);
    assert!(l.nonce_for_testing() == 2);
    finish(sc, l);
}

#[test]
fun lock_field_and_id_of_key_follow_the_formulas() {
    assert!(loan::lock_field(KEY, 3) == poseidon_bn254(&vector[domains::dom_round(), KEY, 3]));
    assert!(loan::lock_field(KEY, 3) != loan::lock_field(KEY, 4));
    assert!(loan::id_of_key(KEY) == object::id_from_address(sui::address::from_u256(KEY)));
}

#[test]
fun loan_events_id_only() {
    let (mut sc, pool_l) = start(true);
    let l = draft_one(&mut sc, KEY, pool_l);
    l.emit_updated();
    let seen = event::events_by_type<LoanUpdated>();
    assert!(seen.length() == 1 && sui::bcs::to_bytes(&seen[0]) == object::id(&l).to_bytes());
    finish(sc, l);
}

#[test]
fun lock_collateral_locks_then_coll_mut_reaches_it() {
    let (mut sc, pool_l) = start(true);
    let mut l = draft_one(&mut sc, KEY, pool_l);
    l.lock_collateral(COLL_COMMIT, good_ct(KEY, 0));
    assert!(l.coll_for_testing().is_locked() && l.coll_for_testing().coll_note() == COLL_COMMIT);
    l.coll_mut().write_ct(good_ct(KEY, 1), true);
    assert!(l.coll_for_testing().keeper_ct_version() == 1);
    finish(sc, l);
}

#[test, expected_failure(abort_code = 42_025, location = essey_v3::loan)]
fun lock_collateral_other_commit_aborts_42025() {
    let (mut sc, pool_l) = start(true);
    let mut l = draft_one(&mut sc, KEY, pool_l);
    l.lock_collateral(COLL_COMMIT + 1, good_ct(KEY, 0));
    abort
}

#[test, expected_failure(abort_code = 42_024, location = essey_v3::collateral)]
fun lock_collateral_twice_aborts_42024() {
    let (mut sc, pool_l) = start(true);
    let mut l = draft_one(&mut sc, KEY, pool_l);
    l.lock_collateral(COLL_COMMIT, good_ct(KEY, 0));
    l.lock_collateral(COLL_COMMIT, good_ct(KEY, 1));
    abort
}

#[test, expected_failure(abort_code = 42_016, location = essey_v3::loan)]
fun coll_mut_before_lock_aborts_42016() {
    let (mut sc, pool_l) = start(true);
    let mut l = draft_one(&mut sc, KEY, pool_l);
    l.coll_mut();
    abort
}

#[test, expected_failure(abort_code = 42_016, location = essey_v3::collateral)]
fun loan_coll_note_before_lock_aborts_42016() {
    let (mut sc, pool_l) = start(true);
    let l = draft_one(&mut sc, KEY, pool_l);
    l.coll_for_testing().coll_note();
    abort
}

#[test]
fun open_action_changes_with_collateral_commit() {
    let (mut sc, pool_l) = start(true);
    let mut reg = sc.take_shared<KeyRegistry>();
    let a = draft_with(&mut sc, &mut reg, KEY, pool_l, COLL_COMMIT);
    let b = draft_with(&mut sc, &mut reg, KEY + 1, pool_l, COLL_COMMIT + 1);
    let c = draft_with(&mut sc, &mut reg, KEY + 2, pool_l, COLL_COMMIT);
    ts::return_shared(reg);
    assert!(a.open_args() == c.open_args() && a.open_args().length() == 136);
    assert!(open_hash(&a) != open_hash(&b));
    assert!(open_hash(&a) == OPEN_ACTION);
    b.share_for_testing();
    c.share_for_testing();
    finish(sc, a);
}

#[test]
fun abort_codes_and_limits_match_the_register() {
    let codes = vector[
        42_001, 42_008, 42_012, 42_016, 42_020, 42_022, 42_025, 42_031, 42_032, 42_042, 42_045, 42_046,
    ];
    assert!(loan::abort_codes_for_testing() == codes);
    let limits = vector[300_000, 384, 86_400_000, 86_400_000, 7_776_000_000, 1024];
    assert!(loan::limits_for_testing() == limits);
    let states = vector[
        loan::state_draft(), loan::state_bidding(), loan::state_active(), loan::state_repaid(),
        loan::state_liquidated(), loan::state_closed(), loan::state_cancelled(),
        loan::state_refi_bidding(),
    ];
    assert!(states == vector[0, 1, 2, 3, 4, 6, 7, 8]);
}
