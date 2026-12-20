/// Z1 collateral entries through their `_unverified_for_testing` twins (the CollLock and Health checks replaced by
/// "accept"; no proof under the Z1 kind-16 and kind-20 keys exists before the ceremony). Per transaction exactly 2
/// nullifiers and 4 leaves, in the order of `/root/scopes/V3-PRIVACY-CYCLE3/Z1-LEAF-MAP.md`. Also the heartbeat floor
/// rungs, carried over from the R1 suite, and keeper plaintext layout 2 (Z1 scope §9).
#[test_only]
module essey_v3::z1_liquidation_tests;

use essey_v3::collateral;
use essey_v3::collateral_tests::good_ct;
use essey_v3::entry_kit::{Self as kit, Shared};
use essey_v3::keeper;
use essey_v3::liquidation;
use essey_v3::loan::{Self, ShieldedLoan};
use essey_v3::rows;
use essey_v3::tcoll::TCOLL;
use essey_v3::tloan::TLOAN;
use essey_v3_config::domains;
use essey_v3_market::price::Reading;
use privacy_v3::pool::{Self, NewCommitment, NewNullifier, Pool};
use std::unit_test::assert_eq;
use sui::bcs;
use sui::clock::{Self, Clock};
use sui::event;
use sui::poseidon::poseidon_bn254;
use sui::test_scenario::{Self as ts, Scenario};

const PX: u64 = 6_000_000_000_000;
const EXPO: u64 = 8;
const N0: u256 = 5_001;
const N1: u256 = 5_002;
const CHANGE: u256 = 5_003;
const FEE_NOTE: u256 = 5_004;
const PAD0: u256 = 5_005;
const PAD1: u256 = 5_006;
const D6: u256 = 5_106;
const D7: u256 = 5_107;

fun outs(): vector<u256> { vector[6_000, 6_001, 6_002, 6_003] }

fun delivery(): vector<u256> { vector[21, 22, 23, 24, 25, 26, D6, D7] }

fun reading(clock: &Clock): Reading { kit::reading(PX, PX, EXPO, clock) }

fun nullifiers(): vector<u256> {
    event::events_by_type<NewNullifier>().map!(|e| bcs::new(bcs::to_bytes(&e)).peel_u256())
}

fun commitments(): vector<u256> {
    event::events_by_type<NewCommitment>().map!(|e| {
        let mut b = bcs::new(bcs::to_bytes(&e));
        b.peel_u64();
        b.peel_u256()
    })
}

/// The kit's shared objects in a fresh transaction, so objects returned in this one can be taken again.
fun take(sc: &mut Scenario): Shared {
    sc.next_tx(kit::admin());
    kit::take(sc)
}

fun spent(sc: &mut Scenario, n: u256): bool {
    sc.next_tx(kit::admin());
    let pool = sc.take_shared<Pool<TCOLL>>();
    let s = pool::is_spent(&pool, n);
    ts::return_shared(pool);
    s
}

// ==== lock_collateral ====

/// Locks a fresh DRAFT through the entry. Returns the CollLock publics and the Health digests.
fun lock_draft(sc: &mut Scenario, clock: &Clock, l: &mut ShieldedLoan<TCOLL, TLOAN>): (vector<u8>, vector<u256>) {
    let mut s = take(sc);
    let r = reading(clock);
    let (pool_c, m) = kit::coll_side(&mut s);
    let root = pool::root(pool_c);
    let (lock, health) = liquidation::lock_collateral_unverified_for_testing(
        l, pool_c, m, &r, root, N0, N1, kit::coll_commit(), CHANGE, FEE_NOTE, PAD0, PAD1, 31, 32, 33, kit::encs4(),
        good_ct(kit::key(), 0), PX, outs(), delivery(), @0x0, 0, sc.ctx(),
    );
    kit::give(s);
    (lock, health)
}

fun draft(sc: &mut Scenario, clock: &Clock): ShieldedLoan<TCOLL, TLOAN> {
    let mut s = take(sc);
    let l = kit::open(&mut s, clock, kit::key(), sc.ctx());
    kit::give(s);
    l
}

#[test]
fun lock_collateral_publishes_coll_lock_s_pair_and_inserts_its_four_leaves() {
    let (mut sc, clock) = kit::begin();
    let mut l = draft(&mut sc, &clock);
    lock_draft(&mut sc, &clock, &mut l);
    assert_eq!(nullifiers(), vector[N0, N1]);
    assert_eq!(commitments(), vector[CHANGE, FEE_NOTE, PAD0, PAD1]);
    sc.next_tx(kit::admin());
    assert!(!spent(&mut sc, D6) && !spent(&mut sc, D7));
    assert!(collateral::is_locked(l.coll_for_testing()));
    assert_eq!(collateral::coll_note(l.coll_for_testing()), kit::coll_commit());
    assert_eq!(collateral::nonce(l.coll_for_testing()), 1);
    std::unit_test::destroy(l);
    kit::finish(sc, clock);
}

/// Ruling Q1: `[lock, hOut, hCtx, root, n0, n1]`, `hOut = Poseidon5(DOM_CL, change, fee_note, pad0, pad1)`.
#[test]
fun lock_collateral_coll_lock_publics_are_the_six_of_ruling_q1() {
    let (mut sc, clock) = kit::begin();
    let mut l = draft(&mut sc, &clock);
    sc.next_tx(kit::admin());
    let pool_c = sc.take_shared<Pool<TCOLL>>();
    let root = pool::root(&pool_c);
    ts::return_shared(pool_c);
    let (publics, _) = lock_draft(&mut sc, &clock, &mut l);
    let key_id = loan::id_of_key(kit::key());
    let lock_ext = liquidation::open_lock_ext(key_id, l.pool_c(), l.market_id(), @0x0);
    let h_ctx = rows::fold_coll_lock_ctx(kit::key(), l.coll_fee_commit(), 31, 32, 33, lock_ext, 0);
    let h_out = rows::fold_coll_lock_out(CHANGE, FEE_NOTE, PAD0, PAD1);
    assert_eq!(publics, rows::public_inputs_bytes(vector[kit::coll_commit(), h_out, h_ctx, root, N0, N1]));
    std::unit_test::destroy(l);
    kit::finish(sc, clock);
}

#[test, expected_failure(abort_code = 41_007, location = privacy_v3::pool)]
fun lock_collateral_needs_room_for_new_business() {
    let (mut sc, clock) = kit::begin();
    let mut l = draft(&mut sc, &clock);
    leave_only_the_reserve(&mut sc);
    lock_draft(&mut sc, &clock, &mut l);
    abort
}

#[test, expected_failure(abort_code = 41_017, location = privacy_v3::pool)]
fun lock_collateral_with_two_ciphertexts_as_r1_sent_aborts_41017() {
    let (mut sc, clock) = kit::begin();
    let mut l = draft(&mut sc, &clock);
    let mut s = take(&mut sc);
    let r = reading(&clock);
    let (pool_c, m) = kit::coll_side(&mut s);
    let root = pool::root(pool_c);
    liquidation::lock_collateral_unverified_for_testing(
        &mut l, pool_c, m, &r, root, N0, N1, kit::coll_commit(), CHANGE, FEE_NOTE, PAD0, PAD1, 31, 32, 33,
        vector[kit::enc(), kit::fee_enc()], good_ct(kit::key(), 0), PX, outs(), delivery(), @0x0, 0, sc.ctx(),
    );
    abort
}

#[test, expected_failure(abort_code = 43_102, location = essey_v3::health)]
fun lock_collateral_with_r1_s_six_delivery_values_aborts_43102() {
    let (mut sc, clock) = kit::begin();
    let mut l = draft(&mut sc, &clock);
    let mut s = take(&mut sc);
    let r = reading(&clock);
    let (pool_c, m) = kit::coll_side(&mut s);
    let root = pool::root(pool_c);
    liquidation::lock_collateral_unverified_for_testing(
        &mut l, pool_c, m, &r, root, N0, N1, kit::coll_commit(), CHANGE, FEE_NOTE, PAD0, PAD1, 31, 32, 33,
        kit::encs4(), good_ct(kit::key(), 0), PX, outs(), vector[21, 22, 23, 24, 25, 26], @0x0, 0, sc.ctx(),
    );
    abort
}

// ==== the active loan entries ====

/// A shared loan, ACTIVE under terms 31, its collateral locked through the hook.
fun active(sc: &mut Scenario, clock: &Clock): ShieldedLoan<TCOLL, TLOAN> {
    let mut l = kit::bidding(sc, clock, kit::key());
    l.activate_for_testing(31);
    l
}

fun topup_now(sc: &mut Scenario, l: &mut ShieldedLoan<TCOLL, TLOAN>): (vector<u8>, vector<u256>) {
    let mut s = take(sc);
    let (pool_c, m) = kit::coll_side(&mut s);
    let root = pool::root(pool_c);
    let (lock, health) = liquidation::topup_unverified_for_testing(
        l, pool_c, m, root, N0, N1, 7_777, CHANGE, FEE_NOTE, PAD0, PAD1, 31, 32, 33, good_ct(kit::key(), 1), outs(),
        delivery(), kit::encs4(),
    );
    kit::give(s);
    (lock, health)
}

/// Z1-LEAF-MAP topup row: `[change, outs[0], pad0, pad1]` under CollLock's pair; the zero-value fee notes and
/// Health's pads are folded but not inserted, and Health's dummies are not published.
#[test]
fun topup_inserts_change_the_relock_and_two_pads_under_coll_lock_s_pair() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    let (publics, _) = topup_now(&mut sc, &mut l);
    assert_eq!(nullifiers(), vector[N0, N1]);
    assert_eq!(commitments(), vector[CHANGE, outs()[0], PAD0, PAD1]);
    sc.next_tx(kit::admin());
    assert!(!spent(&mut sc, D6) && !spent(&mut sc, D7));
    assert_eq!(collateral::coll_note(l.coll_for_testing()), outs()[0]);
    let mut b = bcs::new(publics);
    assert_eq!(b.peel_u256(), 7_777);
    assert_eq!(b.peel_u256(), rows::fold_coll_lock_out(CHANGE, FEE_NOTE, PAD0, PAD1));
    ts::return_shared(l);
    kit::finish(sc, clock);
}

/// Only the heartbeat reserve left: an exit lands there, new value does not (`pool::assert_new_business_room`).
fun leave_only_the_reserve(sc: &mut Scenario) {
    sc.next_tx(kit::admin());
    let mut pool_c = sc.take_shared<Pool<TCOLL>>();
    pool::set_next_index_for_testing(&mut pool_c, pool::cap_leaves() - pool::heartbeat_reserve());
    ts::return_shared(pool_c);
}

#[test, expected_failure(abort_code = 41_007, location = privacy_v3::pool)]
fun topup_needs_room_for_new_business() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    leave_only_the_reserve(&mut sc);
    topup_now(&mut sc, &mut l);
    abort
}

#[test, expected_failure(abort_code = 41_007, location = privacy_v3::pool)]
fun topup_by_borrower_needs_room_for_new_business() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    leave_only_the_reserve(&mut sc);
    let mut s = take(&mut sc);
    let (pool_c, m) = kit::coll_side(&mut s);
    let root = pool::root(pool_c);
    let args = liquidation::topup_args(
        l.id(), l.pool_c(), l.market_id(), &vector[], root, N0, N1, 7_777, CHANGE, FEE_NOTE, PAD0, PAD1, 31, 32, 33,
        &good_ct(kit::key(), 1), &vector[], &outs(), &delivery(), &kit::encs4(),
    );
    let pass = kit::pass(kit::tag(), kit::key(), loan::action_hash(kit::key(), l.nonce_for_testing(), b"topup", args));
    liquidation::topup_by_borrower_unverified_for_testing(
        &mut l, pool_c, m, pass, root, N0, N1, 7_777, CHANGE, FEE_NOTE, PAD0, PAD1, 31, 32, 33, good_ct(kit::key(), 1),
        outs(), delivery(), kit::encs4(),
    );
    abort
}

/// The heartbeat, an exit, still lands in the reserve that refuses new value.
#[test]
fun a_heartbeat_lands_in_the_reserve_new_value_cannot_use() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    leave_only_the_reserve(&mut sc);
    beat(&mut sc, &clock, &mut l, kit::now() + 3_000_000);
    assert_eq!(nullifiers(), vector[D6, D7]);
    ts::return_shared(l);
    kit::finish(sc, clock);
}

/// The ciphertext a third party's top-up writes is not the borrower's (design decision 0205).
#[test]
fun a_topup_without_a_pass_does_not_replace_the_borrower_ciphertext() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    topup_now(&mut sc, &mut l);
    assert!(!collateral::ct_by_borrower(l.coll_for_testing()));
    ts::return_shared(l);
    kit::finish(sc, clock);
}

#[test]
fun topup_by_borrower_writes_the_borrower_ciphertext_and_inserts_the_same_four() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    let mut s = take(&mut sc);
    let (pool_c, m) = kit::coll_side(&mut s);
    let root = pool::root(pool_c);
    let args = liquidation::topup_args(
        l.id(), l.pool_c(), l.market_id(), &vector[], root, N0, N1, 7_777, CHANGE, FEE_NOTE, PAD0, PAD1, 31, 32, 33,
        &good_ct(kit::key(), 1), &vector[], &outs(), &delivery(), &kit::encs4(),
    );
    let pass = kit::pass(kit::tag(), kit::key(), loan::action_hash(kit::key(), l.nonce_for_testing(), b"topup", args));
    liquidation::topup_by_borrower_unverified_for_testing(
        &mut l, pool_c, m, pass, root, N0, N1, 7_777, CHANGE, FEE_NOTE, PAD0, PAD1, 31, 32, 33, good_ct(kit::key(), 1),
        outs(), delivery(), kit::encs4(),
    );
    kit::give(s);
    assert_eq!(commitments(), vector[CHANGE, outs()[0], PAD0, PAD1]);
    assert!(collateral::ct_by_borrower(l.coll_for_testing()));
    ts::return_shared(l);
    kit::finish(sc, clock);
}

fun beat(sc: &mut Scenario, clock: &Clock, l: &mut ShieldedLoan<TCOLL, TLOAN>, expiry_ms: u64): vector<u256> {
    let mut s = take(sc);
    let r = reading(clock);
    let (pool_c, m) = kit::coll_side(&mut s);
    let out = liquidation::heartbeat_unverified_for_testing(l, pool_c, m, &r, clock, expiry_ms, outs(), delivery(), kit::encs4());
    kit::give(s);
    out
}

/// Z1-LEAF-MAP heartbeat row: `[out0, fee_note, out1, out2]` under the two dummy nullifiers.
#[test]
fun heartbeat_publishes_the_dummies_and_inserts_the_four_outputs_in_the_seize_order() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    let expiry = kit::now() + 3_000_000;
    beat(&mut sc, &clock, &mut l, expiry);
    assert_eq!(nullifiers(), vector[D6, D7]);
    let o = outs();
    assert_eq!(commitments(), vector[o[0], o[3], o[1], o[2]]);
    assert_eq!(collateral::coll_note(l.coll_for_testing()), o[0]);
    assert_eq!(collateral::hb_expiry_ms(l.coll_for_testing()), expiry);
    ts::return_shared(l);
    kit::finish(sc, clock);
}

/// A repeated dummy aborts like a spent note (scope §7.5).
#[test, expected_failure(abort_code = 41_004, location = privacy_v3::pool)]
fun a_second_heartbeat_with_the_same_dummies_aborts_41004() {
    let (mut sc, mut clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    beat(&mut sc, &clock, &mut l, kit::now() + 3_000_000);
    clock.set_for_testing(kit::now() + 3_000_000);
    beat(&mut sc, &clock, &mut l, kit::now() + 6_000_000);
    abort
}

#[test]
fun the_heartbeat_digests_fold_both_dummies() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    let digests = beat(&mut sc, &clock, &mut l, kit::now() + 3_000_000);
    let d = delivery();
    assert_eq!(digests[2], poseidon_bn254(&d));
    ts::return_shared(l);
    kit::finish(sc, clock);
}

#[test]
fun release_closes_the_loan_and_inserts_the_four_outputs_under_the_dummies() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    l.set_repaid(vector[1, 2]);
    let mut s = take(&mut sc);
    let (pool_c, m) = kit::coll_side(&mut s);
    liquidation::release_unverified_for_testing(&mut l, pool_c, m, outs(), delivery(), kit::encs4());
    kit::give(s);
    let o = outs();
    assert_eq!(nullifiers(), vector[D6, D7]);
    assert_eq!(commitments(), vector[o[0], o[3], o[1], o[2]]);
    assert_eq!(l.state(), loan::state_closed());
    assert!(!collateral::is_locked(l.coll_for_testing()));
    ts::return_shared(l);
    kit::finish(sc, clock);
}

fun liquidate_now(sc: &mut Scenario, clock: &Clock, l: &mut ShieldedLoan<TCOLL, TLOAN>) {
    let mut s = take(sc);
    let r = reading(clock);
    let (pool_c, m) = kit::coll_side(&mut s);
    liquidation::liquidate_unverified_for_testing(l, pool_c, m, &r, PX, PX, outs(), delivery(), kit::encs4());
    kit::give(s);
}

/// Z1-LEAF-MAP seizure row; the seizure takes no loan pool (Z1: no pair to release).
#[test]
fun liquidate_inserts_lender_fee_borrower_keeper_under_the_dummies() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    liquidate_now(&mut sc, &clock, &mut l);
    let o = outs();
    assert_eq!(nullifiers(), vector[D6, D7]);
    assert_eq!(commitments(), vector[o[0], o[3], o[1], o[2]]);
    assert_eq!(l.state(), loan::state_liquidated());
    ts::return_shared(l);
    kit::finish(sc, clock);
}

#[test]
fun liquidate_during_a_refi_round_cancels_the_round_first() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    kit::refi(&mut sc, &clock, &mut l, kit::req() + 1);
    liquidate_now(&mut sc, &clock, &mut l);
    assert_eq!(l.round_status_for_testing(1), 2);
    assert_eq!(l.state(), loan::state_liquidated());
    ts::return_shared(l);
    kit::finish(sc, clock);
}

#[test, expected_failure(abort_code = 43_016, location = essey_v3::liquidation)]
fun claim_default_with_now_s_off_the_grid_aborts_43016() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    let mut s = take(&mut sc);
    let r = reading(&clock);
    let (pool_c, m) = kit::coll_side(&mut s);
    liquidation::claim_default_unverified_for_testing(
        &mut l, pool_c, m, &r, &clock, kit::now() / 1000 - 1, PX, PX, outs(), delivery(), kit::encs4(),
    );
    abort
}

#[test]
fun claim_default_ends_defaulted_with_the_seize_order() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    let mut s = take(&mut sc);
    let r = reading(&clock);
    let (pool_c, m) = kit::coll_side(&mut s);
    liquidation::claim_default_unverified_for_testing(
        &mut l, pool_c, m, &r, &clock, kit::now() / 1000, PX, PX, outs(), delivery(), kit::encs4(),
    );
    kit::give(s);
    let o = outs();
    assert_eq!(commitments(), vector[o[0], o[3], o[1], o[2]]);
    assert_eq!(l.state(), loan::state_defaulted());
    ts::return_shared(l);
    kit::finish(sc, clock);
}

#[test, expected_failure(abort_code = 43_011, location = essey_v3::liquidation)]
fun fault_liquidate_of_an_unfaulted_loan_aborts_43011() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    let mut s = take(&mut sc);
    let r = reading(&clock);
    let (pool_c, m) = kit::coll_side(&mut s);
    liquidation::fault_liquidate_unverified_for_testing(&mut l, pool_c, m, &r, PX, PX, outs(), delivery(), kit::encs4());
    abort
}

#[test, expected_failure(abort_code = 43_001, location = essey_v3::liquidation)]
fun liquidate_of_a_repaid_loan_aborts_43001() {
    let (mut sc, clock) = kit::begin();
    let mut l = active(&mut sc, &clock);
    l.set_repaid(vector[1, 2]);
    liquidate_now(&mut sc, &clock, &mut l);
    abort
}

// ==== the heartbeat floor (PRV-26 b), from the R1 suite ====

fun floor_at(spot: u64, ema: u64): u64 {
    let clock = clock::create_for_testing(&mut tx_context::dummy());
    let floor = liquidation::heartbeat_floor(&kit::reading(spot, ema, EXPO, &clock));
    clock.destroy_for_testing();
    floor
}

#[test]
fun every_price_inside_one_rung_gives_one_floor() {
    let floor = floor_at(6_000_000_000_000, 6_000_000_000_000);
    assert_eq!(floor_at(6_000_000_000_001, 6_100_000_000_000), floor);
    assert_eq!(floor_at(6_299_999_999_999, 6_299_999_999_999), floor);
    assert_eq!(floor, 5_700_000_000_000);
}

#[test]
fun the_next_rung_up_and_down_give_other_floors() {
    assert_eq!(floor_at(6_300_000_000_000, 6_300_000_000_000), 5_985_000_000_000);
    assert_eq!(floor_at(5_999_999_999_999, 5_999_999_999_999), 5_320_000_000_000);
}

#[test]
fun the_rungs_hold_at_the_ends_of_a_decade_and_under_100() {
    assert_eq!(floor_at(1_000, 1_000), 950);
    assert_eq!(floor_at(999, 999), 902);
    assert_eq!(floor_at(1_059, 1_059), 950);
    assert_eq!(floor_at(1_060, 1_060), 1_007);
    assert_eq!(floor_at(99, 99), 94);
    assert_eq!(floor_at(1, 1), 0);
}

// ==== keeper plaintext layout 2 (Z1 scope §9) ====

const BORROWER_PK: u256 = 1_001;
const LENDER_PK: u256 = 1_002;
const H_REST: u256 = 1_003;
const OWED: u256 = 1_050_000;
const MATURITY_S: u256 = 1_800_000_000;
const COLL_AMT: u256 = 100_000_000;
const BLIND: u256 = 301;
/// `termsOuter` of `circuits/v3/ref/terms2.mjs` over the five values above (lane L scratch `vectors.mjs`).
const TERMS_REF: u256 = 21332746960224452638730056619383144546142585621069951856339565078915503835919;

fun put(b: &mut vector<u8>, x: u256, len: u64) {
    len.do!(|i| b.push_back(((x >> ((8 * (len - 1 - i)) as u8)) & 0xff) as u8));
}

/// The 288 bytes of layout 2: version 2, flags, loan key, borrowerPk, collAmt, collBlind, nonce_at_ct, owed,
/// maturity_s, lenderPk, hRest, zeros.
fun plain_v2(h_rest: u256, nonce_at_ct: u64): vector<u8> {
    let mut b = vector[2, 1];
    put(&mut b, kit::key(), 32);
    put(&mut b, BORROWER_PK, 32);
    put(&mut b, COLL_AMT, 8);
    put(&mut b, BLIND, 32);
    put(&mut b, nonce_at_ct as u256, 8);
    put(&mut b, OWED, 8);
    put(&mut b, MATURITY_S, 8);
    put(&mut b, LENDER_PK, 32);
    put(&mut b, h_rest, 32);
    assert_eq!(b.length(), 194);
    94u64.do!(|_| b.push_back(0));
    b
}

fun coll_note(): u256 {
    let lock_pk = poseidon_bn254(&vector[domains::dom_lock_coll(), kit::key(), BORROWER_PK, 0]);
    poseidon_bn254(&vector[COLL_AMT, lock_pk, BLIND])
}

fun opens(p: vector<u8>, terms: u256): bool {
    keeper::opens_for_testing(&option::some(p), kit::key(), coll_note(), 1, terms)
}

fun with_byte(p: vector<u8>, at: u64, v: u8): vector<u8> {
    let mut p = p;
    *&mut p[at] = v;
    p
}

#[test]
fun an_honest_v2_plaintext_opens_the_reference_terms() {
    assert!(opens(plain_v2(H_REST, 1), TERMS_REF));
}

#[test]
fun a_v2_plaintext_with_another_h_rest_does_not_open() {
    assert!(!opens(plain_v2(H_REST + 1, 1), TERMS_REF));
}

#[test]
fun a_layout_1_version_byte_does_not_open() {
    assert!(!opens(with_byte(plain_v2(H_REST, 1), 0, 1), TERMS_REF));
}

#[test]
fun a_non_zero_byte_in_the_pad_does_not_open() {
    assert!(!opens(with_byte(plain_v2(H_REST, 1), 194, 1), TERMS_REF));
    assert!(!opens(with_byte(plain_v2(H_REST, 1), 287, 1), TERMS_REF));
}

#[test]
fun an_h_rest_at_r_does_not_open() {
    assert!(!opens(plain_v2(domains::r(), 1), TERMS_REF));
}

/// OPEN-time plaintext: flags 0 and a zero terms block open a commit over zero terms; a set terms byte does not.
#[test]
fun flags_0_needs_the_whole_80_byte_terms_block_zero() {
    let mut p = vector[2, 0];
    put(&mut p, kit::key(), 32);
    put(&mut p, BORROWER_PK, 32);
    put(&mut p, COLL_AMT, 8);
    put(&mut p, BLIND, 32);
    put(&mut p, 1, 8);
    174u64.do!(|_| p.push_back(0));
    let zero_terms = poseidon_bn254(&vector[479088691369025903684979, 0, 0, BORROWER_PK, 0, 0]);
    assert!(opens(p, zero_terms));
    assert!(!opens(with_byte(p, 114, 1), zero_terms));
    assert!(!opens(with_byte(p, 193, 1), zero_terms));
}

/// The lock's blind is rolled from `nonce_at_ct` to the retained nonce, one DOM_BLIND step per heartbeat.
#[test]
fun the_blind_rolls_forward_from_nonce_at_ct() {
    let rolled = poseidon_bn254(&vector[domains::dom_blind(), BLIND, 0, 1]);
    let lock_pk = poseidon_bn254(&vector[domains::dom_lock_coll(), kit::key(), BORROWER_PK, 0]);
    let note_at_2 = poseidon_bn254(&vector[COLL_AMT, lock_pk, rolled]);
    assert!(keeper::opens_for_testing(&option::some(plain_v2(H_REST, 1)), kit::key(), note_at_2, 2, TERMS_REF));
    assert!(!keeper::opens_for_testing(&option::some(plain_v2(H_REST, 3)), kit::key(), note_at_2, 2, TERMS_REF));
}

/// The fault seam on a loan whose lock is the plaintext's note: honest aborts 43_212, a wrong `hRest` faults.
fun faultable(sc: &mut Scenario, clock: &Clock): ShieldedLoan<TCOLL, TLOAN> {
    let mut s = take(sc);
    let note = coll_note();
    let action = kit::open_action(kit::key(), kit::req(), kit::sealed(), kit::close_ms(), kit::market_id(&s), note);
    let pass = kit::pass(kit::tag(), kit::key(), action);
    let mut l = kit::open_with(&mut s, clock, pass, kit::key(), kit::req(), kit::sealed(), kit::close_ms(), note, sc.ctx());
    l.lock_collateral(note, good_ct(kit::key(), 0));
    kit::give(s);
    l.set_state(loan::state_bidding());
    l.activate_for_testing(TERMS_REF);
    l
}

#[test, expected_failure(abort_code = 43_212, location = essey_v3::keeper)]
fun an_honest_v2_ciphertext_cannot_be_faulted() {
    let (mut sc, clock) = kit::begin();
    let mut l = faultable(&mut sc, &clock);
    keeper::ct_fault_plain_for_testing(&mut l, option::some(plain_v2(H_REST, 1)));
    abort
}

#[test]
fun a_v2_ciphertext_with_a_wrong_h_rest_faults_the_loan() {
    let (mut sc, clock) = kit::begin();
    let mut l = faultable(&mut sc, &clock);
    keeper::ct_fault_plain_for_testing(&mut l, option::some(plain_v2(H_REST + 1, 1)));
    assert!(l.coll_for_testing().faulted());
    l.share_for_testing();
    kit::finish(sc, clock);
}

fun opens_after(nonce_at_ct: u64, gap: u64): bool {
    let mut blind = BLIND;
    gap.do!(|i| blind = poseidon_bn254(&vector[domains::dom_blind(), blind, 0, (nonce_at_ct + i) as u256]));
    let lock_pk = poseidon_bn254(&vector[domains::dom_lock_coll(), kit::key(), BORROWER_PK, 0]);
    let note = poseidon_bn254(&vector[COLL_AMT, lock_pk, blind]);
    keeper::opens_for_testing(&option::some(plain_v2(H_REST, nonce_at_ct)), kit::key(), note, nonce_at_ct + gap, TERMS_REF)
}

#[test]
fun a_valid_roll_opens_up_to_eight_re_locks_and_not_nine() {
    assert!(opens_after(5_000, 0));
    assert!(opens_after(1, 8));
    assert!(!opens_after(1, 9));
}

#[test]
fun a_gap_of_u64_max_is_judged_without_rolling() {
    let max = 18_446_744_073_709_551_615;
    assert!(!keeper::opens_for_testing(&option::some(plain_v2(H_REST, 0)), kit::key(), coll_note(), max, TERMS_REF));
}

/// X-kgap: before `MAX_CT_ROLL` this gap ran the fault out of the 5,000,000-unit computation bucket.
#[test]
fun a_retained_ciphertext_2_144_re_locks_behind_faults_the_loan() {
    let (mut sc, clock) = kit::begin();
    let mut l = faultable(&mut sc, &clock);
    2_144u64.do!(|_| l.coll_mut().next_nonce());
    collateral::write_ct(l.coll_mut(), good_ct(kit::key(), 1), true);
    keeper::ct_fault_plain_for_testing(&mut l, option::some(plain_v2(H_REST, 0)));
    assert!(l.coll_for_testing().faulted());
    l.share_for_testing();
    kit::finish(sc, clock);
}
