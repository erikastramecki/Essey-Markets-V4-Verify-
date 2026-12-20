#[test_only]
module essey_v3::request_tests;

use essey_v3::entry_kit::{Self as kit, Shared};
use essey_v3::loan::{Self, LoanUpdated, ShieldedLoan};
use essey_v3::request;
use essey_v3::tcoll::TCOLL;
use essey_v3::tloan::TLOAN;
use essey_v3_config::domains;
use essey_v3_config::fee_config::{Self, FeeAdminCap, FeeConfig};
use essey_v3_config::keys;
use essey_v3_market::market::{Self, MarketAdminCap};
use privacy_v3::membership::{Self, Membership};
use privacy_v3::pool::{Self, Pool, PoolAdminCap};
use std::unit_test::assert_eq;
use sui::clock::Clock;
use sui::event;
use sui::test_scenario::{Self as ts, Scenario};

const OTHER_TAG: u256 = 43;
const SETTLE_WINDOW_MS: u64 = 86_400_000;
const STUCK_ROUND_CANCEL_MS: u64 = 86_400_000;
const NEW_FEE_COMMIT: u256 = 777;
const COLL_FEE_COMMIT: u256 = 888;

/// `new_request` with a pass made for (`pass_key`, `pass_sealed`, `pass_coll`) and called with
/// (`sealed`, `coll`), closing at `close_ms`.
fun open_as(
    s: &mut Shared,
    sc: &mut Scenario,
    clock: &Clock,
    pass_key: u256,
    pass_sealed: vector<u8>,
    pass_coll: u256,
    sealed: vector<u8>,
    close_ms: u64,
    coll: u256,
): ShieldedLoan<TCOLL, TLOAN> {
    let action = kit::open_action(kit::key(), kit::req(), pass_sealed, close_ms, s.market_id(), pass_coll);
    let pass = kit::pass(kit::tag(), pass_key, action);
    s.open_with(clock, pass, kit::key(), kit::req(), sealed, close_ms, coll, sc.ctx())
}

fun open_at(s: &mut Shared, sc: &mut Scenario, clock: &Clock, close_ms: u64): ShieldedLoan<TCOLL, TLOAN> {
    open_as(
        s, sc, clock, kit::key(), kit::sealed(), kit::coll_commit(), kit::sealed(), close_ms,
        kit::coll_commit(),
    )
}

fun open_sealed(s: &mut Shared, sc: &mut Scenario, clock: &Clock, sealed: vector<u8>): ShieldedLoan<TCOLL, TLOAN> {
    open_as(s, sc, clock, kit::key(), sealed, kit::coll_commit(), sealed, kit::close_ms(), kit::coll_commit())
}

fun second_pool<T>(sc: &mut Scenario): Pool<T> {
    let cap = sc.take_from_address<PoolAdminCap>(kit::admin());
    let cfg = sc.take_shared<FeeConfig<T>>();
    let first = ts::most_recent_id_shared<Pool<T>>().destroy_some();
    pool::new_for_testing<T>(&cap, &cfg, 0, 9, sc.ctx());
    ts::return_shared(cfg);
    ts::return_to_address(kit::admin(), cap);
    sc.next_tx(kit::admin());
    let other = ts::most_recent_id_shared<Pool<T>>().destroy_some();
    assert!(other != first);
    sc.take_shared_by_id<Pool<T>>(other)
}

#[test]
fun new_request_is_a_draft_bound_to_the_pass_tag_market_and_pools() {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    let l = s.open(&clock, kit::key(), sc.ctx());
    assert_eq!(l.state(), loan::state_draft());
    assert_eq!(l.borrower_tag(), kit::tag());
    assert_eq!(l.nonce_for_testing(), 1);
    assert_eq!(l.market_id(), s.market_id());
    assert_eq!(l.pool_l(), object::id(s.pool_l()));
    assert_eq!(l.req_commit(), kit::req());
    assert!(!l.coll_for_testing().is_locked());
    let (kind, bound) = keys::bound(s.reg(), kit::key());
    assert!(kind == keys::kind_loan() && bound == object::id(&l));
    assert_eq!(event::events_by_type<LoanUpdated>().length(), 0);
    l.share_for_testing();
    s.give();
    kit::finish(sc, clock);
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun new_request_pass_for_another_collateral_commit_aborts_41105() {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    let _l = open_as(
        &mut s, &mut sc, &clock, kit::key(), kit::sealed(), kit::coll_commit() + 1, kit::sealed(),
        kit::close_ms(), kit::coll_commit(),
    );
    abort
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun new_request_pass_for_another_sealed_request_aborts_41105() {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    let _l = open_as(
        &mut s, &mut sc, &clock, kit::key(), b"other", kit::coll_commit(), kit::sealed(), kit::close_ms(),
        kit::coll_commit(),
    );
    abort
}

#[test, expected_failure(abort_code = 42_002, location = essey_v3::request)]
fun new_request_pass_for_another_room_aborts_42002() {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    let _l = open_as(
        &mut s, &mut sc, &clock, kit::key() + 1, kit::sealed(), kit::coll_commit(), kit::sealed(),
        kit::close_ms(), kit::coll_commit(),
    );
    abort
}

const STEP_MS: u64 = 300_000;

/// PRV-27 (b): a close `steps` grid steps after `kit::now()` (on the grid), with the clock `late_ms` past it.
fun open_steps(steps: u64, late_ms: u64, extra_ms: u64) {
    let (mut sc, mut clock) = kit::begin();
    clock.set_for_testing(kit::now() + late_ms);
    let mut s = kit::take(&sc);
    open_at(&mut s, &mut sc, &clock, kit::now() + steps * STEP_MS + extra_ms).share_for_testing();
    s.give();
    kit::finish(sc, clock);
}

#[test]
fun new_request_accepts_a_window_of_1_step() { open_steps(1, 0, 0) }

#[test]
fun new_request_accepts_a_window_of_6_steps() { open_steps(6, 0, 0) }

#[test]
fun new_request_accepts_a_window_of_24_steps() { open_steps(24, 0, 0) }

#[test]
fun new_request_accepts_a_window_of_72_steps() { open_steps(72, 0, 0) }

/// The window counts from the clock rounded up to the grid: one ms past a step, the next step plus one is one step.
#[test]
fun one_ms_past_a_step_the_window_counts_from_the_next_step() { open_steps(2, 1, 0) }

#[test]
fun the_last_ms_of_a_step_counts_from_the_next_step() { open_steps(7, STEP_MS - 1, 0) }

#[test, expected_failure(abort_code = 42_046, location = essey_v3::loan)]
fun a_window_of_2_steps_aborts_42046() { open_steps(2, 0, 0) }

#[test, expected_failure(abort_code = 42_046, location = essey_v3::loan)]
fun a_window_of_73_steps_aborts_42046() { open_steps(73, 0, 0) }

#[test, expected_failure(abort_code = 42_046, location = essey_v3::loan)]
fun a_close_at_the_clock_aborts_42046() { open_steps(0, 0, 0) }

/// One ms into a step, the step's own end is a window of 0 steps.
#[test, expected_failure(abort_code = 42_046, location = essey_v3::loan)]
fun a_close_at_the_clock_s_next_step_aborts_42046() { open_steps(1, 1, 0) }

#[test, expected_failure(abort_code = 42_046, location = essey_v3::loan)]
fun a_close_one_ms_off_the_grid_aborts_42046() { open_steps(1, 0, 1) }

#[test, expected_failure(abort_code = 42_046, location = essey_v3::loan)]
fun a_close_one_ms_before_the_grid_aborts_42046() { open_steps(6, 0, STEP_MS - 1) }

/// PRV-36 (c): the request memo is stored with round 0 and folded into the open action the pass signs.
#[test]
fun new_request_stores_the_memo_the_pass_signed() {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    let l = open_at(&mut s, &mut sc, &clock, kit::close_ms());
    assert_eq!(l.memos_for_testing(0)[0], kit::memo());
    l.share_for_testing();
    s.give();
    kit::finish(sc, clock);
}

fun open_with_memo(memo: vector<u8>, pass_memo: vector<u8>) {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    let action = kit::open_action_with_memo(
        kit::key(), kit::req(), kit::sealed(), kit::close_ms(), s.market_id(), kit::coll_commit(), pass_memo,
    );
    let pass = kit::pass(kit::tag(), kit::key(), action);
    let l = s.open_with_memo(
        &clock, pass, kit::key(), kit::req(), kit::sealed(), memo, kit::close_ms(), kit::coll_commit(), sc.ctx(),
    );
    l.share_for_testing();
    s.give();
    kit::finish(sc, clock);
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun a_pass_for_another_request_memo_aborts_41105() {
    open_with_memo(kit::memo(), loan::memo_for_testing(0x4e))
}

#[test, expected_failure(abort_code = 42_045, location = essey_v3::loan)]
fun a_request_memo_of_383_bytes_aborts_42045() {
    let mut m = kit::memo();
    m.pop_back();
    open_with_memo(m, m)
}

#[test, expected_failure(abort_code = 42_045, location = essey_v3::loan)]
fun a_request_memo_of_0_bytes_aborts_42045() { open_with_memo(vector[], vector[]) }

#[test]
fun new_request_accepts_a_sealed_request_of_1024_bytes() {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    open_sealed(&mut s, &mut sc, &clock, vector::tabulate!(1024, |_| 7u8)).share_for_testing();
    s.give();
    kit::finish(sc, clock);
}

#[test, expected_failure(abort_code = 42_014, location = essey_v3::request)]
fun new_request_sealed_request_of_1025_bytes_aborts_42014() {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    let _l = open_sealed(&mut s, &mut sc, &clock, vector::tabulate!(1025, |_| 7u8));
    abort
}

#[test, expected_failure(abort_code = 42_018, location = essey_v3::request)]
fun new_request_req_commit_of_r_aborts_42018() {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    let pass = kit::pass(kit::tag(), kit::key(), 1);
    let _l = s.open_with(
        &clock, pass, kit::key(), domains::r(), kit::sealed(), kit::close_ms(), kit::coll_commit(), sc.ctx(),
    );
    abort
}

#[test, expected_failure(abort_code = 42_018, location = essey_v3::request)]
fun new_request_collateral_commit_of_r_aborts_42018() {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    let pass = kit::pass(kit::tag(), kit::key(), 1);
    let _l = s.open_with(
        &clock, pass, kit::key(), kit::req(), kit::sealed(), kit::close_ms(), domains::r(), sc.ctx(),
    );
    abort
}

fun pause<T>(sc: &Scenario, p: &mut Pool<T>) {
    let cap = sc.take_from_address<PoolAdminCap>(kit::admin());
    pool::set_paused(&cap, p, true);
    ts::return_to_address(kit::admin(), cap);
}

#[test, expected_failure(abort_code = 42_021, location = essey_v3::request)]
fun new_request_while_the_loan_pool_is_paused_aborts_42021() {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    pause(&sc, s.pool_l());
    let _l = s.open(&clock, kit::key(), sc.ctx());
    abort
}

#[test, expected_failure(abort_code = 42_021, location = essey_v3::request)]
fun new_request_while_the_collateral_pool_is_paused_aborts_42021() {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    pause(&sc, s.pool_c());
    let _l = s.open(&clock, kit::key(), sc.ctx());
    abort
}

/// Z1: `share_request` registers no pool room, so it does not read the pool.
#[test]
fun share_request_while_the_loan_pool_is_paused_lands() {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    let l = s.open_locked(&clock, kit::key(), sc.ctx());
    pause(&sc, s.pool_l());
    request::share_request(l);
    s.give();
    kit::finish(sc, clock);
}

/// C3: cancel is an exit and stays open while both pools are paused.
#[test]
fun cancel_while_both_pools_are_paused() {
    let (mut sc, clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    let mut s = kit::take(&sc);
    let cap = sc.take_from_address<PoolAdminCap>(kit::admin());
    pool::set_paused(&cap, s.pool_l(), true);
    pool::set_paused(&cap, s.pool_c(), true);
    ts::return_to_address(kit::admin(), cap);
    kit::give(s);
    request::cancel(&mut l, kit::cancel_pass(kit::tag(), kit::key()), &clock);
    assert_eq!(l.state(), 7);
    ts::return_shared(l);
    kit::finish(sc, clock);
}

#[test]
fun share_request_shares_a_locked_draft_as_bidding() {
    let (mut sc, clock) = kit::begin();
    let l = kit::bidding(&mut sc, &clock, kit::key());
    assert_eq!(l.state(), loan::state_bidding());
    assert_eq!(l.round_status_for_testing(0), 0);
    let pool_l = sc.take_shared<Pool<TLOAN>>();
    assert_eq!(pool::room_reserved(&pool_l, object::id(&l)), 0);
    ts::return_shared(pool_l);
    ts::return_shared(l);
    kit::finish(sc, clock);
}

#[test]
fun share_request_emits_loan_updated_with_the_loan_id() {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    let l = s.open_locked(&clock, kit::key(), sc.ctx());
    let id = object::id(&l);
    request::share_request(l);
    let events = event::events_by_type<LoanUpdated>();
    assert_eq!(events.length(), 1);
    assert_eq!(sui::bcs::to_bytes(&events[0]), id.to_bytes());
    s.give();
    kit::finish(sc, clock);
}

#[test, expected_failure(abort_code = 42_016, location = essey_v3::loan)]
fun share_request_without_locked_collateral_aborts_42016() {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    let l = s.open(&clock, kit::key(), sc.ctx());
    request::share_request(l);
    abort
}

#[test, expected_failure(abort_code = 42_016, location = essey_v3::loan)]
fun share_hook_without_locked_collateral_aborts_42016() {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    s.open(&clock, kit::key(), sc.ctx()).share();
    abort
}

#[test, expected_failure(abort_code = 42_030, location = essey_v3::request)]
fun new_request_with_a_second_loan_pool_aborts_42030() {
    let (mut sc, clock) = kit::begin();
    let other = second_pool<TLOAN>(&mut sc);
    let mut s = kit::take(&sc);
    s.open_with_loan_pool(&other, &clock, sc.ctx()).share_for_testing();
    abort
}

#[test, expected_failure(abort_code = 42_030, location = essey_v3::request)]
fun new_request_with_a_second_collateral_pool_aborts_42030() {
    let (mut sc, clock) = kit::begin();
    let other = second_pool<TCOLL>(&mut sc);
    let mut s = kit::take(&sc);
    s.open_with_coll_pool(&other, &clock, sc.ctx()).share_for_testing();
    abort
}

#[test]
fun new_request_takes_the_market_pools_while_second_pools_exist() {
    let (mut sc, clock) = kit::begin();
    let other_l = second_pool<TLOAN>(&mut sc);
    let other_c = second_pool<TCOLL>(&mut sc);
    let mut s = kit::take(&sc);
    let (pool_l, pool_c) = (s.market().pool_l(), s.market().pool_c());
    assert!(pool_l != object::id(&other_l) && pool_c != object::id(&other_c));
    let l = s.open(&clock, kit::key(), sc.ctx());
    assert_eq!(l.pool_l(), pool_l);
    assert_eq!(object::id(s.pool_l()), pool_l);
    l.share_for_testing();
    ts::return_shared(other_l);
    ts::return_shared(other_c);
    s.give();
    kit::finish(sc, clock);
}

#[test, expected_failure(abort_code = 42_020, location = essey_v3::loan)]
fun share_request_of_another_version_aborts_42020() {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    let mut l = s.open_locked(&clock, kit::key(), sc.ctx());
    l.set_version_for_testing(1);
    request::share_request(l);
    abort
}

#[test, expected_failure(abort_code = 42_001, location = essey_v3::loan)]
fun share_request_of_a_bidding_loan_aborts_42001() {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    let mut l = s.open_locked(&clock, kit::key(), sc.ctx());
    l.set_state(loan::state_bidding());
    request::share_request(l);
    abort
}

#[test, expected_failure(abort_code = 42_012, location = essey_v3::loan)]
fun set_state_bidding_to_active_with_the_round_open_aborts_42012() {
    let (mut sc, clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    l.set_state(loan::state_active());
    abort
}

#[test, expected_failure(abort_code = 42_012, location = essey_v3::loan)]
fun set_state_refi_bidding_to_liquidated_with_the_round_open_aborts_42012() {
    let (mut sc, clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    l.activate_for_testing(1);
    kit::refi(&mut sc, &clock, &mut l, kit::req());
    l.set_state(loan::state_liquidated());
    abort
}

#[test, expected_failure(abort_code = 42_001, location = essey_v3::loan)]
fun set_borrower_tag_after_draft_aborts_42001() {
    let (mut sc, clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    l.set_borrower_tag(OTHER_TAG);
    abort
}

#[test]
fun cancel_with_the_borrower_pass_cancels_the_loan_and_round_0() {
    let (mut sc, clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    request::cancel(&mut l, kit::cancel_pass(kit::tag(), kit::key()), &clock);
    assert_eq!(l.state(), 7);
    assert_eq!(l.round_status_for_testing(0), 2);
    assert_eq!(l.nonce_for_testing(), 2);
    ts::return_shared(l);
    kit::finish(sc, clock);
}

#[test, expected_failure(abort_code = 42_003, location = essey_v3::request)]
fun cancel_with_another_members_pass_aborts_42003() {
    let (mut sc, clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    request::cancel(&mut l, kit::cancel_pass(OTHER_TAG, kit::key()), &clock);
    abort
}

#[test, expected_failure(abort_code = 42_002, location = essey_v3::request)]
fun cancel_with_a_pass_for_another_room_aborts_42002() {
    let (mut sc, clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    let action = loan::action_hash(kit::key(), 1, b"cancel", vector[]);
    let pass = option::some(kit::pass(kit::tag(), kit::key() + 1, action));
    request::cancel(&mut l, pass, &clock);
    abort
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun cancel_with_the_open_pass_replayed_aborts_41105() {
    let (mut sc, clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    let open = kit::open_action(
        kit::key(), kit::req(), kit::sealed(), kit::close_ms(), l.market_id(), kit::coll_commit(),
    );
    request::cancel(&mut l, option::some(kit::pass(kit::tag(), kit::key(), open)), &clock);
    abort
}

#[test]
fun cancel_without_a_pass_after_the_settle_window() {
    let (mut sc, mut clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    clock.set_for_testing(kit::close_ms() + SETTLE_WINDOW_MS + 1);
    request::cancel(&mut l, option::none(), &clock);
    assert_eq!(l.state(), 7);
    assert_eq!(l.round_status_for_testing(0), 2);
    ts::return_shared(l);
    kit::finish(sc, clock);
}

#[test, expected_failure(abort_code = 42_008, location = essey_v3::request)]
fun cancel_without_a_pass_at_the_end_of_the_window_aborts_42008() {
    let (mut sc, mut clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    clock.set_for_testing(kit::close_ms() + SETTLE_WINDOW_MS);
    request::cancel(&mut l, option::none(), &clock);
    abort
}

#[test, expected_failure(abort_code = 42_001, location = essey_v3::request)]
fun cancel_twice_aborts_42001() {
    let (mut sc, mut clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    clock.set_for_testing(kit::close_ms() + SETTLE_WINDOW_MS + 1);
    request::cancel(&mut l, option::none(), &clock);
    request::cancel(&mut l, option::none(), &clock);
    abort
}

/// On chain a DRAFT is cancelled in the transaction that opened it, on the same clock.
#[test, expected_failure(abort_code = 42_008, location = essey_v3::request)]
fun cancel_of_a_draft_without_a_pass_aborts_42008() {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    let mut l = s.open_locked(&clock, kit::key(), sc.ctx());
    request::cancel(&mut l, option::none(), &clock);
    abort
}

/// AUD-A14B2B-R3 LOW-1: with no pass a DRAFT is refused by its state once the clock allows it.
#[test, expected_failure(abort_code = 42_001, location = essey_v3::request)]
fun cancel_of_a_draft_without_a_pass_after_the_settle_window_aborts_42001() {
    let (mut sc, mut clock) = kit::begin();
    let mut s = kit::take(&sc);
    let mut l = s.open_locked(&clock, kit::key(), sc.ctx());
    clock.set_for_testing(kit::close_ms() + SETTLE_WINDOW_MS + 1);
    request::cancel(&mut l, option::none(), &clock);
    abort
}

#[test, expected_failure(abort_code = 42_020, location = essey_v3::loan)]
fun cancel_of_another_version_aborts_42020() {
    let (mut sc, clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    l.set_version_for_testing(1);
    request::cancel(&mut l, kit::cancel_pass(kit::tag(), kit::key()), &clock);
    abort
}

#[test, expected_failure(abort_code = 42_001, location = essey_v3::loan)]
fun cancel_of_an_active_loan_aborts_42001() {
    let (mut sc, clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    l.settle_round_for_testing();
    l.set_state(loan::state_active());
    request::cancel(&mut l, kit::cancel_pass(kit::tag(), kit::key()), &clock);
    abort
}

/// reply A3 1f. The loan is by value, so the cancel and the share are one transaction.
#[test]
fun cancel_of_a_locked_draft_then_share_cancelled() {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    let mut l = s.open_locked(&clock, kit::key(), sc.ctx());
    let id = object::id(&l);
    request::cancel(&mut l, kit::cancel_pass(kit::tag(), kit::key()), &clock);
    assert_eq!(l.state(), 7);
    assert_eq!(l.round_status_for_testing(0), 2);
    request::share_cancelled(l);
    let events = event::events_by_type<LoanUpdated>();
    assert_eq!(events.length(), 1);
    assert_eq!(sui::bcs::to_bytes(&events[0]), id.to_bytes());
    s.give();
    sc.next_tx(kit::admin());
    let l = sc.take_shared_by_id<ShieldedLoan<TCOLL, TLOAN>>(id);
    assert_eq!(l.state(), 7);
    assert!(l.coll_for_testing().is_locked());
    ts::return_shared(l);
    kit::finish(sc, clock);
}

#[test, expected_failure(abort_code = 42_003, location = essey_v3::request)]
fun cancel_of_a_draft_with_another_members_pass_aborts_42003() {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    let mut l = s.open_locked(&clock, kit::key(), sc.ctx());
    request::cancel(&mut l, kit::cancel_pass(OTHER_TAG, kit::key()), &clock);
    abort
}

#[test, expected_failure(abort_code = 42_001, location = essey_v3::request)]
fun share_cancelled_of_a_draft_aborts_42001() {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    request::share_cancelled(s.open_locked(&clock, kit::key(), sc.ctx()));
    abort
}

#[test, expected_failure(abort_code = 42_016, location = essey_v3::loan)]
fun share_cancelled_without_locked_collateral_aborts_42016() {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    let mut l = s.open(&clock, kit::key(), sc.ctx());
    request::cancel(&mut l, kit::cancel_pass(kit::tag(), kit::key()), &clock);
    request::share_cancelled(l);
    abort
}

#[test, expected_failure(abort_code = 42_020, location = essey_v3::loan)]
fun share_cancelled_of_another_version_aborts_42020() {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    let mut l = s.open_locked(&clock, kit::key(), sc.ctx());
    request::cancel(&mut l, kit::cancel_pass(kit::tag(), kit::key()), &clock);
    l.set_version_for_testing(1);
    request::share_cancelled(l);
    abort
}

fun stuck_pass(tag: u256): Membership {
    kit::pass(tag, kit::key(), loan::action_hash(kit::key(), 1, b"cancel", vector[]))
}

#[test]
fun cancel_stuck_at_24_hours_cancels_the_loan_and_round_0() {
    let (mut sc, mut clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    clock.set_for_testing(kit::now() + STUCK_ROUND_CANCEL_MS);
    request::cancel_stuck(&mut l, stuck_pass(kit::tag()), &clock);
    assert_eq!(l.state(), 7);
    assert_eq!(l.round_status_for_testing(0), 2);
    assert_eq!(l.nonce_for_testing(), 2);
    ts::return_shared(l);
    kit::finish(sc, clock);
}

#[test, expected_failure(abort_code = 42_008, location = essey_v3::loan)]
fun cancel_stuck_one_ms_before_24_hours_aborts_42008() {
    let (mut sc, mut clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    clock.set_for_testing(kit::now() + STUCK_ROUND_CANCEL_MS - 1);
    request::cancel_stuck(&mut l, stuck_pass(kit::tag()), &clock);
    abort
}

#[test, expected_failure(abort_code = 42_003, location = essey_v3::request)]
fun cancel_stuck_with_another_members_pass_aborts_42003() {
    let (mut sc, mut clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    clock.set_for_testing(kit::now() + STUCK_ROUND_CANCEL_MS);
    request::cancel_stuck(&mut l, stuck_pass(OTHER_TAG), &clock);
    abort
}

#[test, expected_failure(abort_code = 42_020, location = essey_v3::loan)]
fun cancel_stuck_of_another_version_aborts_42020() {
    let (mut sc, mut clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    clock.set_for_testing(kit::now() + STUCK_ROUND_CANCEL_MS);
    l.set_version_for_testing(1);
    request::cancel_stuck(&mut l, stuck_pass(kit::tag()), &clock);
    abort
}

/// "First round" is round 0: a refi round is refused however long round 0 has been open.
#[test, expected_failure(abort_code = 42_001, location = essey_v3::loan)]
fun cancel_stuck_in_a_refi_round_aborts_42001() {
    let (mut sc, mut clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    l.activate_for_testing(1);
    kit::refi(&mut sc, &clock, &mut l, kit::req());
    clock.set_for_testing(kit::now() + STUCK_ROUND_CANCEL_MS);
    let action = loan::action_hash(kit::key(), 2, b"cancel", vector[]);
    request::cancel_stuck(&mut l, kit::pass(kit::tag(), kit::key(), action), &clock);
    abort
}

/// The 24 hours let in the borrower only: with no pass the settle window still decides.
#[test, expected_failure(abort_code = 42_008, location = essey_v3::request)]
fun cancel_without_a_pass_24_hours_after_open_aborts_42008() {
    let (mut sc, mut clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    clock.set_for_testing(kit::now() + STUCK_ROUND_CANCEL_MS);
    request::cancel(&mut l, option::none(), &clock);
    abort
}

fun set_fee(sc: &Scenario, s: &mut Shared, clock: &Clock, commit: u256) {
    let cap = sc.take_from_address<FeeAdminCap>(kit::admin());
    fee_config::update(&cap, s.cfg_l(), commit, 0, clock);
    ts::return_to_address(kit::admin(), cap);
}

/// B7 and reply 2d: the loan pool's fee config as it stands at open.
#[test]
fun new_request_snapshots_the_fee_config_of_the_loan_pool() {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    let l = s.open(&clock, kit::key(), sc.ctx());
    assert_eq!(l.fee_commit(), kit::fee_commit());
    assert_eq!(l.cfg_version(), 1);
    assert_eq!(l.fee_commit(), s.cfg_l().commit());
    l.share_for_testing();
    s.give();
    kit::finish(sc, clock);
}

#[test]
fun a_fee_change_after_open_leaves_the_snapshot_and_the_next_loan_takes_the_new_one() {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    let old = s.open(&clock, kit::key(), sc.ctx());
    set_fee(&sc, &mut s, &clock, NEW_FEE_COMMIT);
    assert_eq!(old.fee_commit(), kit::fee_commit());
    assert_eq!(old.cfg_version(), 1);
    let new = s.open(&clock, kit::key() + 1, sc.ctx());
    assert_eq!(new.fee_commit(), NEW_FEE_COMMIT);
    assert_eq!(new.cfg_version(), 2);
    old.share_for_testing();
    new.share_for_testing();
    s.give();
    kit::finish(sc, clock);
}

#[test, expected_failure(abort_code = 42_027, location = essey_v3::request)]
fun new_request_with_a_fee_config_the_loan_pool_did_not_pin_aborts_42027() {
    let (mut sc, clock) = kit::begin();
    let cap = sc.take_from_address<FeeAdminCap>(kit::admin());
    let other = fee_config::create<TLOAN>(&cap, NEW_FEE_COMMIT, sc.ctx());
    ts::return_to_address(kit::admin(), cap);
    sc.next_tx(kit::admin());
    let mut s = kit::take(&sc);
    let other = sc.take_shared_by_id<FeeConfig<TLOAN>>(other);
    s.open_with_fee_config(&other, &clock, sc.ctx()).share_for_testing();
    abort
}

/// The loan pool's edge config, set with `PoolAdminCap`; returns it taken. Rate-bearing in O5.
fun set_edge_l(sc: &mut Scenario): (Shared, FeeConfig<TLOAN>) {
    let cap = sc.take_from_address<FeeAdminCap>(kit::admin());
    let edge = fee_config::create<TLOAN>(&cap, NEW_FEE_COMMIT, sc.ctx());
    ts::return_to_address(kit::admin(), cap);
    sc.next_tx(kit::admin());
    let edge = sc.take_shared_by_id<FeeConfig<TLOAN>>(edge);
    let mut s = kit::take(sc);
    let pool_cap = sc.take_from_address<PoolAdminCap>(kit::admin());
    pool::set_edge_fee_cfg(&pool_cap, s.pool_l(), &edge);
    ts::return_to_address(kit::admin(), pool_cap);
    (s, edge)
}

/// PRV-02 O5: a loan never snapshots the pool's edge (rate) config, only the pinned zero-rate one.
#[test, expected_failure(abort_code = 42_027, location = essey_v3::request)]
fun new_request_with_the_loan_pools_edge_fee_config_aborts_42027() {
    let (mut sc, clock) = kit::begin();
    let (mut s, edge) = set_edge_l(&mut sc);
    s.open_with_fee_config(&edge, &clock, sc.ctx()).share_for_testing();
    abort
}

#[test]
fun with_an_edge_config_set_a_new_loan_still_snapshots_the_pinned_config() {
    let (mut sc, clock) = kit::begin();
    let (mut s, edge) = set_edge_l(&mut sc);
    let l = s.open(&clock, kit::key(), sc.ctx());
    assert_eq!(l.fee_commit(), kit::fee_commit());
    assert!(l.fee_commit() != edge.commit());
    l.share_for_testing();
    ts::return_shared(edge);
    s.give();
    kit::finish(sc, clock);
}

fun set_coll_fee(sc: &Scenario, s: &mut Shared, clock: &Clock, commit: u256) {
    let cap = sc.take_from_address<FeeAdminCap>(kit::admin());
    fee_config::update(&cap, s.cfg_c(), commit, 0, clock);
    ts::return_to_address(kit::admin(), cap);
}

/// 1408Z 2c: the collateral pool's fee config as it stands at open, each value in its own
/// field next to the loan pool's.
#[test]
fun new_request_snapshots_the_fee_config_of_the_collateral_pool() {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    set_coll_fee(&sc, &mut s, &clock, COLL_FEE_COMMIT);
    let l = s.open(&clock, kit::key(), sc.ctx());
    assert_eq!(l.coll_fee_commit(), COLL_FEE_COMMIT);
    assert_eq!(l.coll_cfg_version(), 2);
    assert_eq!(l.coll_fee_commit(), s.cfg_c().commit());
    assert_eq!(l.fee_commit(), kit::fee_commit());
    assert_eq!(l.cfg_version(), 1);
    l.share_for_testing();
    s.give();
    kit::finish(sc, clock);
}

#[test]
fun a_collateral_fee_change_after_open_leaves_the_snapshot_and_the_next_loan_takes_the_new_one() {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    let old = s.open(&clock, kit::key(), sc.ctx());
    set_coll_fee(&sc, &mut s, &clock, COLL_FEE_COMMIT);
    assert_eq!(old.coll_fee_commit(), 1);
    assert_eq!(old.coll_cfg_version(), 1);
    let new = s.open(&clock, kit::key() + 1, sc.ctx());
    assert_eq!(new.coll_fee_commit(), COLL_FEE_COMMIT);
    assert_eq!(new.coll_cfg_version(), 2);
    assert_eq!(new.fee_commit(), old.fee_commit());
    old.share_for_testing();
    new.share_for_testing();
    s.give();
    kit::finish(sc, clock);
}

#[test, expected_failure(abort_code = 42_027, location = essey_v3::request)]
fun new_request_with_a_fee_config_the_collateral_pool_did_not_pin_aborts_42027() {
    let (mut sc, clock) = kit::begin();
    let cap = sc.take_from_address<FeeAdminCap>(kit::admin());
    let other = fee_config::create<TCOLL>(&cap, 1, sc.ctx());
    ts::return_to_address(kit::admin(), cap);
    sc.next_tx(kit::admin());
    let mut s = kit::take(&sc);
    let other = sc.take_shared_by_id<FeeConfig<TCOLL>>(other);
    assert!(other.commit() == s.cfg_c().commit());
    s.open_with_coll_fee_config(&other, &clock, sc.ctx()).share_for_testing();
    abort
}

/// (ltv, liq, bonus, keeper rate of LIQUIDATE 4, of DEFAULT 5, of FAULT 7) as stored on the loan.
fun stored_rates(l: &ShieldedLoan<TCOLL, TLOAN>): vector<u64> {
    vector[l.ltv_bps(), l.liq_bps(), l.bonus_bps(), l.keeper_bps(4), l.keeper_bps(5), l.keeper_bps(7)]
}

/// file U F7: the market's five rates as they stand at open (`entry_kit.move:139-142`).
#[test]
fun new_request_snapshots_the_market_risk_rates() {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    let l = s.open(&clock, kit::key(), sc.ctx());
    assert_eq!(stored_rates(&l), vector[7_000, 9_000, 500, 100, 50, 100]);
    let (ltv, liq, bonus, _, _) = s.market().params();
    assert_eq!(vector[l.ltv_bps(), l.liq_bps(), l.bonus_bps()], vector[ltv, liq, bonus]);
    9u8.do!(|mode| assert_eq!(l.keeper_bps(mode), s.market().keeper_bps(mode)));
    l.share_for_testing();
    s.give();
    kit::finish(sc, clock);
}

#[test]
fun a_market_change_after_open_leaves_the_snapshot_and_the_next_loan_takes_the_new_one() {
    let (mut sc, mut clock) = kit::begin();
    let mut s = kit::take(&sc);
    let old = s.open(&clock, kit::key(), sc.ctx());
    let cap = sc.take_from_address<MarketAdminCap>(kit::admin());
    market::propose(&cap, s.market_mut(), 5_000, 8_000, 600, 200, 150, &clock);
    clock.set_for_testing(kit::now() + market::timelock_ms());
    market::commit(&cap, s.market_mut(), &clock);
    ts::return_to_address(kit::admin(), cap);
    assert_eq!(s.market().keeper_bps(4), 200);
    assert_eq!(stored_rates(&old), vector[7_000, 9_000, 500, 100, 50, 100]);
    let (key, close_ms) = (kit::key() + 1, loan::close_after_for_testing(clock.timestamp_ms(), 1));
    let action = kit::open_action(key, kit::req(), kit::sealed(), close_ms, s.market_id(), kit::coll_commit());
    let new = s.open_with(
        &clock, kit::pass(kit::tag(), key, action), key, kit::req(), kit::sealed(), close_ms,
        kit::coll_commit(), sc.ctx(),
    );
    assert_eq!(stored_rates(&new), vector[5_000, 8_000, 600, 200, 150, 200]);
    old.share_for_testing();
    new.share_for_testing();
    s.give();
    kit::finish(sc, clock);
}

/// AUD-MKTP R2 L1 (mutant M7): each pool id lands in its own field, on the loan and on its collateral.
#[test]
fun new_request_stores_each_pool_id_in_its_own_field() {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    let (pool_l, pool_c) = (object::id(s.pool_l()), object::id(s.pool_c()));
    assert!(pool_l != pool_c);
    let l = s.open(&clock, kit::key(), sc.ctx());
    assert_eq!(l.pool_l(), pool_l);
    assert_eq!(l.pool_c(), pool_c);
    assert_eq!(l.coll_for_testing().coll_pool(), pool_c);
    l.share_for_testing();
    s.give();
    kit::finish(sc, clock);
}
