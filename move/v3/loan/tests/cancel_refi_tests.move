/// `refi::cancel_refi` on a loan taken to REFI_BIDDING through `refi::open_refi` (`kit::refi`).
#[test_only]
module essey_v3::cancel_refi_tests;

use essey_v3::collateral;
use essey_v3::entry_kit as kit;
use essey_v3::loan::{Self, LoanUpdated, ShieldedLoan};
use essey_v3::refi;
use essey_v3::tcoll::TCOLL;
use essey_v3::tloan::TLOAN;
use privacy_v3::membership::Membership;
use privacy_v3::pool::{Self, Pool, PoolAdminCap};
use std::unit_test::assert_eq;
use sui::bcs;
use sui::clock::Clock;
use sui::event;
use sui::test_scenario::{Self as ts, Scenario};

const SUBMITTER: address = @0x5B;
const TERMS: u256 = 31;
const REFI_NONCE: u64 = 2;
const SETTLE_WINDOW_MS: u64 = 86_400_000;
const ROUND_OPEN: u8 = 0;
const ROUND_SETTLED: u8 = 1;
const ROUND_CANCELLED: u8 = 2;

/// 0033 Q2, built here from the call's arguments, not from `refi::cancel_refi_args`.
fun action(kind: vector<u8>, loan: ID, pool_l: ID, nonce: u64): u256 {
    let mut b = loan.to_bytes();
    b.append(pool_l.to_bytes());
    loan::action_hash(kit::key(), nonce, kind, b)
}

fun borrower(l: &ShieldedLoan<TCOLL, TLOAN>): Option<Membership> {
    signed(kit::tag(), kit::key(), action(b"cancel_refi", l.id(), l.pool_l(), l.nonce_for_testing()))
}

fun signed(tag: u256, room_key: u256, action: u256): Option<Membership> {
    option::some(kit::pass(tag, room_key, action))
}

fun active(sc: &mut Scenario, clock: &Clock): ShieldedLoan<TCOLL, TLOAN> {
    let mut l = kit::bidding(sc, clock, kit::key());
    l.activate_for_testing(TERMS);
    l
}

fun refi_bidding(sc: &mut Scenario, clock: &Clock): ShieldedLoan<TCOLL, TLOAN> {
    let mut l = active(sc, clock);
    kit::refi(sc, clock, &mut l, kit::req());
    l
}

fun settle_by(l: &ShieldedLoan<TCOLL, TLOAN>): u64 { l.close_ms() + SETTLE_WINDOW_MS }

fun cancel(sc: &mut Scenario, clock: &Clock, l: &mut ShieldedLoan<TCOLL, TLOAN>, pass: Option<Membership>) {
    sc.next_tx(SUBMITTER);
    refi::cancel_refi(l, pass, clock);
    sc.next_tx(kit::admin());
}

/// `[room_reserved, reserved_pairs]` of the loan pool.
fun reserved(sc: &mut Scenario, l: &ShieldedLoan<TCOLL, TLOAN>): vector<u64> {
    sc.next_tx(kit::admin());
    let pool_l = sc.take_shared_by_id<Pool<TLOAN>>(l.pool_l());
    let pairs = vector[pool::room_reserved(&pool_l, l.id()), pool::reserved_pairs(&pool_l)];
    ts::return_shared(pool_l);
    pairs
}

fun done(sc: Scenario, clock: Clock, l: ShieldedLoan<TCOLL, TLOAN>) {
    ts::return_shared(l);
    kit::finish(sc, clock);
}

/// A-SPEC §4 row REFI_BIDDING to ACTIVE, 0033 Q4: the old terms, the lock and the ciphertext stay. Z1: neither
/// `open_refi` nor `cancel_refi` reserves or releases a pool pair (`pool::room_apply` takes no reservation).
#[test]
fun loan_cancel_refi_reserves_and_releases_no_pair() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    let before = reserved(&mut sc, &l);
    assert_eq!(before, vector[0, 0]);
    let coll_note = collateral::coll_note(l.coll_for_testing());
    let ct_version = collateral::keeper_ct_version(l.coll_for_testing());
    kit::refi(&mut sc, &clock, &mut l, kit::req());
    assert_eq!(reserved(&mut sc, &l), before);
    assert_eq!(l.nonce_for_testing(), REFI_NONCE);
    let pass = borrower(&l);
    cancel(&mut sc, &clock, &mut l, pass);
    assert_eq!(l.state(), loan::state_active());
    assert_eq!(l.round(), 1);
    assert_eq!(l.round_status_for_testing(0), ROUND_SETTLED);
    assert_eq!(l.round_status_for_testing(1), ROUND_CANCELLED);
    assert_eq!(l.terms_commit(), TERMS);
    assert_eq!(l.nonce_for_testing(), REFI_NONCE + 1);
    assert!(collateral::is_locked(l.coll_for_testing()));
    assert_eq!(collateral::coll_note(l.coll_for_testing()), coll_note);
    assert_eq!(collateral::keeper_ct_version(l.coll_for_testing()), ct_version);
    assert_eq!(reserved(&mut sc, &l), before);
    done(sc, clock, l);
}

/// A cancel keeps the heartbeat cover and pushes no `payoff_eph` entry: entry i stays the i-th settled round's.
#[test]
fun cancel_refi_leaves_the_heartbeat_cover_and_the_payoff_list() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    collateral::set_cover_for_testing(l.coll_mut(), 77, 6, 123_456);
    kit::refi(&mut sc, &clock, &mut l, kit::req());
    let pass = borrower(&l);
    cancel(&mut sc, &clock, &mut l, pass);
    assert_eq!(collateral::floor_price(l.coll_for_testing()), 77);
    assert_eq!(collateral::hb_expiry_ms(l.coll_for_testing()), 123_456);
    assert_eq!(l.payoff_eph_for_testing().length(), 0);
    done(sc, clock, l);
}

#[test]
fun cancel_refi_emits_loan_updated_with_the_loan_id() {
    let (mut sc, clock) = kit::begin();
    let mut l = refi_bidding(&mut sc, &clock);
    sc.next_tx(SUBMITTER);
    let pass = borrower(&l);
    refi::cancel_refi(&mut l, pass, &clock);
    let events = event::events_by_type<LoanUpdated>();
    assert_eq!(events.length(), 1);
    assert_eq!(bcs::to_bytes(&events[0]), l.id().to_bytes());
    done(sc, clock, l);
}

/// The borrower's pass needs no window: it lands at the last settleable millisecond too.
#[test]
fun cancel_refi_with_the_borrower_pass_at_the_end_of_the_window() {
    let (mut sc, mut clock) = kit::begin();
    let mut l = refi_bidding(&mut sc, &clock);
    clock.set_for_testing(settle_by(&l));
    let pass = borrower(&l);
    cancel(&mut sc, &clock, &mut l, pass);
    assert_eq!(l.state(), loan::state_active());
    done(sc, clock, l);
}

/// 0153 §5.6 Q1: the borrower's pass lands at any time, past the settle window too.
#[test]
fun cancel_refi_with_the_borrower_pass_after_the_window() {
    let (mut sc, mut clock) = kit::begin();
    let mut l = refi_bidding(&mut sc, &clock);
    clock.set_for_testing(settle_by(&l) + 1);
    let pass = borrower(&l);
    cancel(&mut sc, &clock, &mut l, pass);
    assert_eq!(l.state(), loan::state_active());
    assert_eq!(l.round_status_for_testing(1), ROUND_CANCELLED);
    assert_eq!(l.nonce_for_testing(), REFI_NONCE + 1);
    done(sc, clock, l);
}

#[test]
fun cancel_refi_without_a_pass_after_the_settle_window() {
    let (mut sc, mut clock) = kit::begin();
    let mut l = refi_bidding(&mut sc, &clock);
    let held = reserved(&mut sc, &l);
    clock.set_for_testing(settle_by(&l) + 1);
    cancel(&mut sc, &clock, &mut l, option::none());
    assert_eq!(l.state(), loan::state_active());
    assert_eq!(l.round_status_for_testing(1), ROUND_CANCELLED);
    assert_eq!(l.nonce_for_testing(), REFI_NONCE);
    assert_eq!(reserved(&mut sc, &l), held);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_008, location = essey_v3::refi)]
fun cancel_refi_without_a_pass_at_the_end_of_the_window_aborts_42008() {
    let (mut sc, mut clock) = kit::begin();
    let mut l = refi_bidding(&mut sc, &clock);
    clock.set_for_testing(settle_by(&l));
    cancel(&mut sc, &clock, &mut l, option::none());
    done(sc, clock, l);
}

/// The window is the refi round's, not round 0's, which closed before the refi round opened.
#[test, expected_failure(abort_code = 42_008, location = essey_v3::refi)]
fun cancel_refi_without_a_pass_after_round_0_s_window_aborts_42008() {
    let (mut sc, mut clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    clock.set_for_testing(kit::close_ms() + SETTLE_WINDOW_MS + 1);
    kit::refi(&mut sc, &clock, &mut l, kit::req());
    cancel(&mut sc, &clock, &mut l, option::none());
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_003, location = essey_v3::refi)]
fun cancel_refi_with_another_members_pass_aborts_42003() {
    let (mut sc, clock) = kit::begin();
    let mut l = refi_bidding(&mut sc, &clock);
    let pass = signed(kit::tag() + 1, kit::key(), action(b"cancel_refi", l.id(), l.pool_l(), REFI_NONCE));
    cancel(&mut sc, &clock, &mut l, pass);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_002, location = essey_v3::request)]
fun cancel_refi_with_a_pass_for_another_room_aborts_42002() {
    let (mut sc, clock) = kit::begin();
    let mut l = refi_bidding(&mut sc, &clock);
    let pass = signed(kit::tag(), kit::key() + 1, action(b"cancel_refi", l.id(), l.pool_l(), REFI_NONCE));
    cancel(&mut sc, &clock, &mut l, pass);
    done(sc, clock, l);
}

/// What the pass signed in place of `(kind, loan, pool_l, nonce)`, as the relayer then submits it.
fun relayed(kind: vector<u8>, loan_is_pool: bool, pool_is_loan: bool, nonce: u64) {
    let (mut sc, clock) = kit::begin();
    let mut l = refi_bidding(&mut sc, &clock);
    let loan = if (loan_is_pool) l.pool_l() else l.id();
    let pool_l = if (pool_is_loan) l.id() else l.pool_l();
    let pass = signed(kit::tag(), kit::key(), action(kind, loan, pool_l, nonce));
    cancel(&mut sc, &clock, &mut l, pass);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun a_pass_for_another_loan_id_aborts_41105() { relayed(b"cancel_refi", true, false, REFI_NONCE) }

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun a_pass_for_another_pool_id_aborts_41105() { relayed(b"cancel_refi", false, true, REFI_NONCE) }

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun a_pass_for_the_two_ids_swapped_aborts_41105() { relayed(b"cancel_refi", true, true, REFI_NONCE) }

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun a_pass_for_another_nonce_aborts_41105() { relayed(b"cancel_refi", false, false, REFI_NONCE - 1) }

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun a_refi_pass_replayed_as_cancel_refi_aborts_41105() { relayed(b"refi", false, false, REFI_NONCE) }

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun a_cancel_lender_pass_replayed_as_cancel_refi_aborts_41105() {
    relayed(b"cancel_lender", false, false, REFI_NONCE)
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun a_cancel_pass_replayed_as_cancel_refi_aborts_41105() {
    let (mut sc, clock) = kit::begin();
    let mut l = refi_bidding(&mut sc, &clock);
    let pass = signed(kit::tag(), kit::key(), loan::action_hash(kit::key(), REFI_NONCE, b"cancel", vector[]));
    cancel(&mut sc, &clock, &mut l, pass);
    done(sc, clock, l);
}

/// The nonce advanced: the pass that cancelled round 1 does not cancel round 2.
#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun the_same_pass_does_not_cancel_a_second_round_aborts_41105() {
    let (mut sc, clock) = kit::begin();
    let mut l = refi_bidding(&mut sc, &clock);
    let pass = borrower(&l);
    cancel(&mut sc, &clock, &mut l, pass);
    kit::refi(&mut sc, &clock, &mut l, kit::req());
    let replay = signed(kit::tag(), kit::key(), action(b"cancel_refi", l.id(), l.pool_l(), REFI_NONCE));
    cancel(&mut sc, &clock, &mut l, replay);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_001, location = essey_v3::loan)]
fun cancel_refi_twice_aborts_42001() {
    let (mut sc, clock) = kit::begin();
    let mut l = refi_bidding(&mut sc, &clock);
    let pass = borrower(&l);
    cancel(&mut sc, &clock, &mut l, pass);
    let again = borrower(&l);
    cancel(&mut sc, &clock, &mut l, again);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_001, location = essey_v3::loan)]
fun cancel_refi_twice_without_a_pass_aborts_42001() {
    let (mut sc, mut clock) = kit::begin();
    let mut l = refi_bidding(&mut sc, &clock);
    clock.set_for_testing(settle_by(&l) + 1);
    cancel(&mut sc, &clock, &mut l, option::none());
    cancel(&mut sc, &clock, &mut l, option::none());
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_001, location = essey_v3::loan)]
fun cancel_refi_of_an_active_loan_aborts_42001() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    let pass = borrower(&l);
    cancel(&mut sc, &clock, &mut l, pass);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_001, location = essey_v3::loan)]
fun cancel_refi_of_a_bidding_loan_aborts_42001() {
    let (mut sc, clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    let pass = borrower(&l);
    cancel(&mut sc, &clock, &mut l, pass);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_001, location = essey_v3::loan)]
fun cancel_refi_of_a_bidding_loan_without_a_pass_after_the_window_aborts_42001() {
    let (mut sc, mut clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    clock.set_for_testing(settle_by(&l) + 1);
    cancel(&mut sc, &clock, &mut l, option::none());
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_001, location = essey_v3::loan)]
fun cancel_refi_of_a_repaid_loan_aborts_42001() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    l.set_state(loan::state_repaid());
    let pass = borrower(&l);
    cancel(&mut sc, &clock, &mut l, pass);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_020, location = essey_v3::loan)]
fun cancel_refi_on_another_version_aborts_42020() {
    let (mut sc, clock) = kit::begin();
    let mut l = refi_bidding(&mut sc, &clock);
    l.set_version_for_testing(1);
    let pass = borrower(&l);
    cancel(&mut sc, &clock, &mut l, pass);
    done(sc, clock, l);
}

/// Z1: the cancel touches no pool, so a paused loan pool does not block it.
#[test]
fun cancel_refi_on_a_paused_pool_lands() {
    let (mut sc, clock) = kit::begin();
    let mut l = refi_bidding(&mut sc, &clock);
    let cap = sc.take_from_sender<PoolAdminCap>();
    let mut pool_l = sc.take_shared_by_id<Pool<TLOAN>>(l.pool_l());
    pool::set_paused(&cap, &mut pool_l, true);
    ts::return_shared(pool_l);
    sc.return_to_sender(cap);
    let pass = borrower(&l);
    cancel(&mut sc, &clock, &mut l, pass);
    assert_eq!(l.state(), loan::state_active());
    done(sc, clock, l);
}

#[test]
fun open_refi_after_cancel_refi_opens_round_2() {
    let (mut sc, clock) = kit::begin();
    let mut l = refi_bidding(&mut sc, &clock);
    let held = reserved(&mut sc, &l);
    let pass = borrower(&l);
    cancel(&mut sc, &clock, &mut l, pass);
    kit::refi(&mut sc, &clock, &mut l, kit::req() + 1);
    assert_eq!(l.state(), loan::state_refi_bidding());
    assert_eq!(l.round(), 2);
    assert_eq!(l.round_status_for_testing(1), ROUND_CANCELLED);
    assert_eq!(l.round_status_for_testing(2), ROUND_OPEN);
    assert_eq!(l.req_commit(), kit::req() + 1);
    assert_eq!(reserved(&mut sc, &l), held);
    done(sc, clock, l);
}

#[test]
fun cancel_refi_args_are_the_two_ids_in_declaration_order() {
    let (mut sc, clock) = kit::begin();
    let l = refi_bidding(&mut sc, &clock);
    let args = refi::cancel_refi_args(l.id(), l.pool_l());
    assert_eq!(args.length(), 64);
    assert_eq!(
        loan::action_hash(kit::key(), REFI_NONCE, b"cancel_refi", args),
        action(b"cancel_refi", l.id(), l.pool_l(), REFI_NONCE),
    );
    assert!(args != refi::cancel_refi_args(l.pool_l(), l.id()));
    done(sc, clock, l);
}

#[test]
fun the_settle_window_is_the_loan_s() {
    assert_eq!(loan::limits_for_testing()[2], SETTLE_WINDOW_MS);
}
