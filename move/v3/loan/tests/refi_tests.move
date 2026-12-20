/// `refi::open_refi` on a loan taken through the real entries to BIDDING and made ACTIVE through
/// `loan::activate_for_testing`, the state `settle::settle` leaves (settle_tests).
#[test_only]
module essey_v3::refi_tests;

use essey_v3::entry_kit as kit;
use essey_v3::loan::{Self, LoanUpdated, ShieldedLoan};
use essey_v3::refi;
use essey_v3::request;
use essey_v3::tcoll::TCOLL;
use essey_v3::tloan::TLOAN;
use essey_v3_config::domains;
use essey_v3_config::fee_config::FeeConfig;
use privacy_v3::membership::Membership;
use privacy_v3::pool::{Self, Pool, PoolAdminCap};
use std::unit_test::assert_eq;
use sui::bcs;
use sui::clock::Clock;
use sui::event;
use sui::test_scenario::{Self as ts, Scenario};

const SUBMITTER: address = @0x5B;
const TERMS: u256 = 31;
const REQ: u256 = 777;
const STEP_MS: u64 = 300_000;
const SETTLE_WINDOW_MS: u64 = 86_400_000;
const ROUND_OPEN: u8 = 0;
const ROUND_SETTLED: u8 = 1;

fun sealed(): vector<u8> { b"refi-sealed" }

/// Six close steps after `kit::now()`, which is on the grid (PRV-27 b).
fun close(): u64 { kit::now() + 6 * STEP_MS }

/// What one `open_refi` call takes after the pass.
public struct Call has copy, drop {
    req_commit: u256,
    req_sealed: vector<u8>,
    memo: vector<u8>,
    close_ms: u64,
}

/// The request memo of round 1: a fill no other test memo uses, so a test that reads it back knows its round.
fun refi_memo(): vector<u8> { loan::memo_for_testing(0x52) }

fun main(): Call { Call { req_commit: REQ, req_sealed: sealed(), memo: refi_memo(), close_ms: close() } }

/// 0033 Q2, built here from the call's arguments, not from `refi::open_refi_args`.
fun refi_preimage(l: &ShieldedLoan<TCOLL, TLOAN>, pool_l: ID, c: &Call): vector<u8> {
    let mut b = l.id().to_bytes();
    b.append(pool_l.to_bytes());
    b.append(bcs::to_bytes(&c.req_commit));
    b.append(bcs::to_bytes(&c.req_sealed));
    b.append(bcs::to_bytes(&c.memo));
    b.append(bcs::to_bytes(&c.close_ms));
    b
}

fun refi_action(l: &ShieldedLoan<TCOLL, TLOAN>, pool_l: ID, nonce: u64, c: &Call): u256 {
    loan::action_hash(kit::key(), nonce, b"refi", refi_preimage(l, pool_l, c))
}

fun refi_pass(l: &ShieldedLoan<TCOLL, TLOAN>, nonce: u64, c: &Call): Membership {
    kit::pass(kit::tag(), kit::key(), refi_action(l, l.pool_l(), nonce, c))
}

fun active(sc: &mut Scenario, clock: &Clock): ShieldedLoan<TCOLL, TLOAN> {
    let mut l = kit::bidding(sc, clock, kit::key());
    l.activate_for_testing(TERMS);
    l
}

fun call_with(l: &mut ShieldedLoan<TCOLL, TLOAN>, pass: Membership, c: Call, clock: &Clock) {
    refi::open_refi(l, pass, c.req_commit, c.req_sealed, c.memo, c.close_ms, clock);
}

fun refi_with(sc: &mut Scenario, clock: &Clock, l: &mut ShieldedLoan<TCOLL, TLOAN>, pass: Membership, c: Call) {
    sc.next_tx(SUBMITTER);
    call_with(l, pass, c, clock);
}

/// The borrower's pass for exactly `c` at the loan's current nonce.
fun refi_call(sc: &mut Scenario, clock: &Clock, l: &mut ShieldedLoan<TCOLL, TLOAN>, c: Call) {
    let pass = refi_pass(l, l.nonce_for_testing(), &c);
    refi_with(sc, clock, l, pass, c);
}

fun done(sc: Scenario, clock: Clock, l: ShieldedLoan<TCOLL, TLOAN>) {
    ts::return_shared(l);
    kit::finish(sc, clock);
}

macro fun with_pool($sc: &mut Scenario, $pool_l: ID, $f: |&mut Pool<TLOAN>|) {
    let sc = $sc;
    let mut pool_l = sc.take_shared_by_id<Pool<TLOAN>>($pool_l);
    $f(&mut pool_l);
    ts::return_shared(pool_l);
    sc.next_tx(kit::admin());
}

/// Z1: no pool pair is reserved (`settle_refi` inserts through `pool::room_apply`).
#[test]
fun open_refi_opens_round_1_and_reserves_no_pair() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    let id = l.id();
    let mut before = vector[];
    with_pool!(&mut sc, l.pool_l(), |p| before = vector[pool::room_reserved(p, id), pool::reserved_pairs(p)]);
    refi_call(&mut sc, &clock, &mut l, main());
    let events = event::events_by_type<LoanUpdated>();
    assert_eq!(events.length(), 1);
    assert_eq!(bcs::to_bytes(&events[0]), id.to_bytes());
    assert_eq!(l.state(), loan::state_refi_bidding());
    assert_eq!(l.round(), 1);
    assert_eq!(l.round_status_for_testing(0), ROUND_SETTLED);
    assert_eq!(l.round_status_for_testing(1), ROUND_OPEN);
    assert_eq!(l.req_commit(), REQ);
    assert_eq!(l.req_sealed_for_testing(1), sealed());
    assert_eq!(l.opened_ms_for_testing(1), kit::now());
    assert_eq!(l.close_ms(), close());
    assert_eq!(l.settle_by_ms(), close() + SETTLE_WINDOW_MS);
    assert_eq!(l.terms_commit(), TERMS);
    assert_eq!(l.nonce_for_testing(), 2);
    sc.next_tx(kit::admin());
    with_pool!(&mut sc, l.pool_l(), |p| {
        assert_eq!(pool::room_reserved(p, id), before[0]);
        assert_eq!(pool::reserved_pairs(p), before[1]);
    });
    done(sc, clock, l);
}

/// 1408Z 4c: no refi round is round 0. A second refi after the first settles opens round 2.
#[test]
fun a_second_refi_opens_round_2() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    refi_call(&mut sc, &clock, &mut l, main());
    l.settle_round_for_testing();
    l.set_state(loan::state_active());
    let mut c = main();
    c.req_commit = REQ + 1;
    refi_call(&mut sc, &clock, &mut l, c);
    assert_eq!(l.round(), 2);
    assert_eq!(l.req_commit(), REQ + 1);
    assert_eq!(l.round_status_for_testing(1), ROUND_SETTLED);
    assert_eq!(l.round_status_for_testing(2), ROUND_OPEN);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_001, location = essey_v3::loan)]
fun open_refi_of_a_bidding_loan_aborts_42001() {
    let (mut sc, clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    refi_call(&mut sc, &clock, &mut l, main());
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_001, location = essey_v3::loan)]
fun a_second_open_refi_in_refi_bidding_aborts_42001() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    refi_call(&mut sc, &clock, &mut l, main());
    refi_call(&mut sc, &clock, &mut l, main());
    done(sc, clock, l);
}

fun refi_after(path: vector<u8>) {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    path.do!(|s| l.set_state(s));
    refi_call(&mut sc, &clock, &mut l, main());
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_001, location = essey_v3::loan)]
fun open_refi_of_a_repaid_loan_aborts_42001() { refi_after(vector[loan::state_repaid()]) }

#[test, expected_failure(abort_code = 42_001, location = essey_v3::loan)]
fun open_refi_of_a_liquidated_loan_aborts_42001() { refi_after(vector[loan::state_liquidated()]) }

#[test, expected_failure(abort_code = 42_001, location = essey_v3::loan)]
fun open_refi_of_a_defaulted_loan_aborts_42001() { refi_after(vector[loan::state_defaulted()]) }

/// DRAFT, CANCELLED and CLOSED on a request never shared, as the kit opens it (collateral unlocked).
fun refi_of_draft(path: vector<u8>) {
    let (mut sc, clock) = kit::begin();
    let mut s = kit::take(&sc);
    let mut l = kit::open(&mut s, &clock, kit::key(), sc.ctx());
    path.do!(|st| l.set_state(st));
    let c = main();
    let pass = kit::pass(kit::tag(), kit::key(), refi_action(&l, l.pool_l(), 1, &c));
    call_with(&mut l, pass, c, &clock);
    kit::give(s);
    abort
}

#[test, expected_failure(abort_code = 42_001, location = essey_v3::loan)]
fun open_refi_of_a_draft_aborts_42001() { refi_of_draft(vector[]) }

#[test, expected_failure(abort_code = 42_001, location = essey_v3::loan)]
fun open_refi_of_a_cancelled_loan_aborts_42001() { refi_of_draft(vector[loan::state_cancelled()]) }

#[test, expected_failure(abort_code = 42_001, location = essey_v3::loan)]
fun open_refi_of_a_closed_loan_aborts_42001() {
    refi_of_draft(vector[loan::state_cancelled(), loan::state_closed()])
}

#[test, expected_failure(abort_code = 42_020, location = essey_v3::loan)]
fun open_refi_on_another_version_aborts_42020() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    l.set_version_for_testing(1);
    refi_call(&mut sc, &clock, &mut l, main());
    done(sc, clock, l);
}

/// Z1: `open_refi` touches no pool, so neither a paused loan pool nor a full tree blocks it.
#[test]
fun open_refi_on_a_paused_full_pool_lands() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    let cap = sc.take_from_sender<PoolAdminCap>();
    with_pool!(&mut sc, l.pool_l(), |p| {
        pool::set_paused(&cap, p, true);
        pool::set_next_index_for_testing(p, pool::cap_leaves());
    });
    sc.return_to_sender(cap);
    refi_call(&mut sc, &clock, &mut l, main());
    assert_eq!(l.state(), loan::state_refi_bidding());
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_003, location = essey_v3::refi)]
fun open_refi_with_another_members_pass_aborts_42003() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    let c = main();
    let pass = kit::pass(kit::tag() + 1, kit::key(), refi_action(&l, l.pool_l(), 1, &c));
    refi_with(&mut sc, &clock, &mut l, pass, c);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_002, location = essey_v3::request)]
fun open_refi_with_a_pass_for_another_room_aborts_42002() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    let c = main();
    let pass = kit::pass(kit::tag(), kit::key() + 1, refi_action(&l, l.pool_l(), 1, &c));
    refi_with(&mut sc, &clock, &mut l, pass, c);
    done(sc, clock, l);
}

/// 0033 Q2 (T-A11): the pass signed `signed`; the relayer submits `main()`.
fun relayed(signed: Call) {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    let pass = refi_pass(&l, 1, &signed);
    refi_with(&mut sc, &clock, &mut l, pass, main());
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun a_pass_for_another_req_commit_aborts_41105() {
    let mut c = main();
    c.req_commit = REQ + 1;
    relayed(c)
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun a_pass_for_another_req_sealed_aborts_41105() {
    let mut c = main();
    c.req_sealed = b"refi-sealeD";
    relayed(c)
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun a_pass_for_another_close_ms_aborts_41105() {
    let mut c = main();
    c.close_ms = c.close_ms + 1;
    relayed(c)
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun a_pass_for_another_pool_id_aborts_41105() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    let c = main();
    let pass = kit::pass(kit::tag(), kit::key(), refi_action(&l, l.id(), 1, &c));
    refi_with(&mut sc, &clock, &mut l, pass, c);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun a_pass_for_another_nonce_aborts_41105() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    let c = main();
    let pass = refi_pass(&l, 0, &c);
    refi_with(&mut sc, &clock, &mut l, pass, c);
    done(sc, clock, l);
}

/// A pass signed for another action of this loan, at the right nonce, is no "refi" pass.
fun replayed_as_refi(kind: vector<u8>) {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    let c = main();
    let b = refi_preimage(&l, l.pool_l(), &c);
    let pass = kit::pass(kit::tag(), kit::key(), loan::action_hash(kit::key(), 1, kind, b));
    refi_with(&mut sc, &clock, &mut l, pass, c);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun a_settle_pass_replayed_as_refi_aborts_41105() { replayed_as_refi(b"settle") }

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun a_cancel_pass_replayed_as_refi_aborts_41105() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    let pass = kit::pass(kit::tag(), kit::key(), loan::action_hash(kit::key(), 1, b"cancel", vector[]));
    refi_with(&mut sc, &clock, &mut l, pass, main());
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun a_cancel_refi_pass_replayed_as_refi_aborts_41105() { replayed_as_refi(b"cancel_refi") }

/// The nonce advanced: the pass that opened round 1 does not open another after it is cancelled.
#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun the_same_pass_does_not_open_a_second_round_aborts_41105() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    refi_call(&mut sc, &clock, &mut l, main());
    sc.next_tx(kit::admin());
    l.cancel_open_round();
    l.set_state(loan::state_active());
    let pass = refi_pass(&l, 1, &main());
    refi_with(&mut sc, &clock, &mut l, pass, main());
    done(sc, clock, l);
}

fun refi_closing(close_ms: u64) {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    let mut c = main();
    c.close_ms = close_ms;
    refi_call(&mut sc, &clock, &mut l, c);
    assert_eq!(l.close_ms(), close_ms);
    done(sc, clock, l);
}

#[test]
fun a_close_one_step_out_lands() { refi_closing(kit::now() + STEP_MS) }

#[test]
fun a_close_72_steps_out_lands() { refi_closing(kit::now() + 72 * STEP_MS) }

#[test, expected_failure(abort_code = 42_046, location = essey_v3::loan)]
fun a_close_one_ms_before_the_first_step_aborts_42046() { refi_closing(kit::now() + STEP_MS - 1) }

#[test, expected_failure(abort_code = 42_046, location = essey_v3::loan)]
fun a_close_73_steps_out_aborts_42046() { refi_closing(kit::now() + 73 * STEP_MS) }

fun refi_sealed(len: u64) {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    let mut c = main();
    c.req_sealed = vector::tabulate!(len, |_| 0x5e);
    refi_call(&mut sc, &clock, &mut l, c);
    done(sc, clock, l);
}

#[test]
fun a_sealed_request_of_1024_bytes_lands() { refi_sealed(1024) }

#[test, expected_failure(abort_code = 42_014, location = essey_v3::refi)]
fun a_sealed_request_of_1025_bytes_aborts_42014() { refi_sealed(1025) }

fun refi_req(req_commit: u256) {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    let mut c = main();
    c.req_commit = req_commit;
    refi_call(&mut sc, &clock, &mut l, c);
    done(sc, clock, l);
}

#[test]
fun req_commit_r_minus_1_lands() { refi_req(domains::r() - 1) }

#[test, expected_failure(abort_code = 42_018, location = essey_v3::refi)]
fun req_commit_r_aborts_42018() { refi_req(domains::r()) }

/// The limits these tests use are the module's.
#[test]
fun the_bidding_limits_are_the_loan_s() {
    let limits = loan::limits_for_testing();
    assert_eq!(limits[0], STEP_MS);
    assert_eq!(limits[2], SETTLE_WINDOW_MS);
    assert_eq!(limits[5], 1024);
}

/// The encoding `open_refi` hashes is the one these tests rebuild.
#[test]
fun open_refi_args_are_the_declaration_order_bytes() {
    let (mut sc, clock) = kit::begin();
    let l = active(&mut sc, &clock);
    let c = main();
    let args = refi::open_refi_args(l.id(), l.pool_l(), c.req_commit, &c.req_sealed, &c.memo, c.close_ms);
    assert_eq!(loan::action_hash(kit::key(), 1, b"refi", args), refi_action(&l, l.pool_l(), 1, &c));
    assert_eq!(args.length(), 32 + 32 + 32 + 1 + sealed().length() + 2 + 384 + 8);
    done(sc, clock, l);
}

/// K1: round 1 keeps its request memo next to round 0's, which stays as `new_request` stored it.
#[test]
fun open_refi_stores_the_round_s_request_memo() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    refi_call(&mut sc, &clock, &mut l, main());
    assert_eq!(l.memos_for_testing(1)[0], refi_memo());
    assert_eq!(l.memos_for_testing(1)[1], vector[]);
    assert_eq!(l.memos_for_testing(0)[0], kit::memo());
    done(sc, clock, l);
}

fun refi_memo_of(len: u64) {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    let mut c = main();
    c.memo = vector::tabulate!(len, |_| 0x52);
    refi_call(&mut sc, &clock, &mut l, c);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_045, location = essey_v3::loan)]
fun a_memo_of_385_bytes_aborts_42045() { refi_memo_of(385) }

#[test, expected_failure(abort_code = 42_045, location = essey_v3::loan)]
fun a_memo_of_383_bytes_aborts_42045() { refi_memo_of(383) }

#[test, expected_failure(abort_code = 42_045, location = essey_v3::loan)]
fun an_empty_memo_aborts_42045() { refi_memo_of(0) }

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun a_pass_for_another_memo_aborts_41105() {
    let mut c = main();
    c.memo = loan::memo_for_testing(0x53);
    relayed(c)
}
