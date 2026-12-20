/// Z1 settle, refi settle, repay, reclaim and reclaim_coll through their `_unverified_for_testing` twins: every line
/// of the published entry runs except the Groth16 check, which no proof under the Z1 keys can pass before the
/// ceremony. What each entry hands `pool::room_apply` is read back from the pool's events and nullifier table.
#[test_only]
module essey_v3::z1_entry_tests;

use essey_v3::collateral;
use essey_v3::collateral_tests::good_ct;
use essey_v3::entry_kit as kit;
use essey_v3::loan::{Self, ShieldedLoan};
use essey_v3::reclaim;
use essey_v3::reclaim_coll;
use essey_v3::refi;
use essey_v3::repay;
use essey_v3::request;
use essey_v3::rows;
use essey_v3::settle;
use essey_v3::tcoll::TCOLL;
use essey_v3::tloan::TLOAN;
use essey_v3_config::domains;
use essey_v3_config::fee_config::{Self, FeeAdminCap, FeeConfig};
use essey_v3_market::market::{Self, Market, MarketAdminCap};
use essey_v3_market::price::Reading;
use privacy_v3::membership::Membership;
use privacy_v3::pool::{Self, NewCommitment, NewNullifier, Pool};
use std::unit_test::assert_eq;
use sui::bcs;
use sui::clock::Clock;
use sui::event;
use sui::hash::blake2b256;
use sui::test_scenario::{Self as ts, Scenario};

const PX: u64 = 6_000_000_000_000;
const EXPO: u64 = 8;
/// A lock nullifier with no zero byte, so a search for its BCS in the loan's bytes cannot match padding.
const N_LOCK: u256 = 0x1d2c3b4a5968778695a4b3c2d1e0f1e2d3c4b5a69788796a5b4c3d2e1f102132;
const N_DUMMY: u256 = 7_002;
const TERMS: u256 = 7_003;
const CURRENT_ROOT: u256 = 0;

/// What a caller hands `settle::settle` (or `refi::settle_refi`) after the pass. `root` 0 means the pool's root.
public struct Call has copy, drop {
    root: u256,
    n_lock: u256,
    n_dummy: u256,
    terms: u256,
    leaves: vector<u256>,
    d: vector<u256>,
    eph: vector<u256>,
    eph_p: vector<u256>,
    p_claim: u64,
    now_s: u64,
    memo: vector<u8>,
    tag: u256,
}

fun call(): Call {
    Call {
        root: CURRENT_ROOT,
        n_lock: N_LOCK,
        n_dummy: N_DUMMY,
        terms: TERMS,
        leaves: vector[7_004, 7_005, 7_006, 7_007],
        d: vector[11, 12, 13, 14],
        eph: vector[21, 22, 23],
        eph_p: vector[31, 32],
        p_claim: PX,
        now_s: kit::close_ms() / 1000,
        memo: kit::memo(),
        tag: kit::tag(),
    }
}

fun with_n_lock(c: Call, n: u256): Call { let mut c = c; c.n_lock = n; c }

fun done(sc: Scenario, clock: Clock, l: ShieldedLoan<TCOLL, TLOAN>) {
    ts::return_shared(l);
    kit::finish(sc, clock);
}

fun reading(clock: &Clock): Reading { kit::reading(PX, PX, EXPO, clock) }

/// The kit feed refreshed: spot, EMA and publish time all moved, the claim `PX` still inside the 50 bps slack.
fun refreshed(clock: &Clock): Reading {
    kit::reading_published(PX + 1_000, PX + 2_000, EXPO, clock.timestamp_ms() / 1000 - 3, clock)
}

/// The kit's reading from another feed of the same oracle.
fun other_feed(clock: &Clock): Reading {
    kit::reading_of(object::id_from_address(@0xBEEF), PX, PX, EXPO, clock.timestamp_ms() / 1000, clock)
}

/// A shared BIDDING loan at its close, the clock on the close.
fun bidding_at_close(): (Scenario, Clock, ShieldedLoan<TCOLL, TLOAN>) {
    let (mut sc, mut clock) = kit::begin();
    let l = kit::bidding(&mut sc, &clock, kit::key());
    clock.set_for_testing(kit::close_ms());
    (sc, clock, l)
}

fun settle_args(l: &ShieldedLoan<TCOLL, TLOAN>, m: ID, r: &Reading, root: u256, c: &Call): vector<u8> {
    settle::settle_args(
        l.id(), l.pool_l(), m, r, &vector[], root, c.n_lock, c.n_dummy, c.terms, c.leaves[0], c.leaves[1],
        c.leaves[2], c.leaves[3], &c.d, c.eph[0], c.eph[1], c.eph[2], c.p_claim, &good_ct(kit::key(), 1),
        &kit::encs4(), c.now_s, &c.memo,
    )
}

fun pass_for(l: &ShieldedLoan<TCOLL, TLOAN>, tag: u256, kind: vector<u8>, args: vector<u8>): Membership {
    kit::pass(tag, kit::key(), loan::action_hash(kit::key(), l.nonce_for_testing(), kind, args))
}

/// `settle` with the borrower's pass over exactly `c`. Returns the publics the proof would have been checked on.
fun settle_with(sc: &mut Scenario, clock: &Clock, l: &mut ShieldedLoan<TCOLL, TLOAN>, c: Call): vector<u8> {
    settle_over(sc, clock, l, c, reading(clock), reading(clock))
}

/// `settle_with`, the pass made over reading `pass_r` and the call sending reading `r`.
fun settle_over(
    sc: &mut Scenario,
    clock: &Clock,
    l: &mut ShieldedLoan<TCOLL, TLOAN>,
    c: Call,
    pass_r: Reading,
    r: Reading,
): vector<u8> {
    sc.next_tx(kit::admin());
    let mut pool_l = sc.take_shared_by_id<Pool<TLOAN>>(l.pool_l());
    let m = sc.take_shared<Market<TCOLL, TLOAN>>();
    let root = if (c.root == CURRENT_ROOT) pool::root(&pool_l) else c.root;
    let pass = pass_for(l, c.tag, b"settle", settle_args(l, object::id(&m), &pass_r, root, &c));
    let publics = settle::settle_unverified_for_testing(
        l, &mut pool_l, &m, &r, pass, vector[], root, c.n_lock, c.n_dummy, c.terms, c.leaves[0], c.leaves[1],
        c.leaves[2], c.leaves[3], c.d, c.eph[0], c.eph[1], c.eph[2], c.p_claim, good_ct(kit::key(), 1),
        kit::encs4(), c.now_s, c.memo, clock,
    );
    ts::return_shared(pool_l);
    ts::return_shared(m);
    publics
}

fun refi_args(l: &ShieldedLoan<TCOLL, TLOAN>, m: ID, r: &Reading, root: u256, c: &Call): vector<u8> {
    refi::settle_refi_args(
        l.id(), l.pool_l(), m, r, &vector[], root, c.n_lock, c.n_dummy, c.terms, c.leaves[0], c.leaves[1], &c.d,
        c.eph[0], c.eph[1], c.eph[2], c.leaves[2], c.leaves[3], &c.eph_p, c.p_claim, &good_ct(kit::key(), 1),
        &kit::encs4(), c.now_s, &c.memo,
    )
}

/// `settle_refi` with the borrower's pass over `c`; the leaves are `[borrower, fee, payoff, pad]`.
fun refi_with(sc: &mut Scenario, clock: &Clock, l: &mut ShieldedLoan<TCOLL, TLOAN>, c: Call): vector<u8> {
    refi_over(sc, clock, l, c, reading(clock), reading(clock))
}

/// `refi_with`, the pass made over reading `pass_r` and the call sending reading `r`.
fun refi_over(
    sc: &mut Scenario,
    clock: &Clock,
    l: &mut ShieldedLoan<TCOLL, TLOAN>,
    c: Call,
    pass_r: Reading,
    r: Reading,
): vector<u8> {
    sc.next_tx(kit::admin());
    let mut pool_l = sc.take_shared_by_id<Pool<TLOAN>>(l.pool_l());
    let m = sc.take_shared<Market<TCOLL, TLOAN>>();
    let root = if (c.root == CURRENT_ROOT) pool::root(&pool_l) else c.root;
    let pass = pass_for(l, c.tag, b"settle_refi", refi_args(l, object::id(&m), &pass_r, root, &c));
    let publics = refi::settle_refi_unverified_for_testing(
        l, &mut pool_l, &m, &r, pass, vector[], root, c.n_lock, c.n_dummy, c.terms, c.leaves[0], c.leaves[1], c.d,
        c.eph[0], c.eph[1], c.eph[2], c.leaves[2], c.leaves[3], c.eph_p, c.p_claim, good_ct(kit::key(), 1),
        kit::encs4(), c.now_s, c.memo, clock,
    );
    ts::return_shared(pool_l);
    ts::return_shared(m);
    publics
}

/// `reclaim` of the lock `n_lock` from the pool of `T` at `now_s`, direct (no relayer). Returns the publics.
fun reclaim_on<T>(sc: &mut Scenario, clock: &Clock, n_lock: u256, n_dummy: u256, now_s: u64): vector<u8> {
    sc.next_tx(kit::admin());
    let mut pool = sc.take_shared<Pool<T>>();
    let cfg = sc.take_shared_by_id<FeeConfig<T>>(pool::fee_cfg_id(&pool));
    let root = pool::root(&pool);
    let publics = reclaim::reclaim_unverified_for_testing(
        &mut pool, &cfg, vector[], root, n_lock, n_dummy, 8_001, 8_002, 8_003, 8_004, 21, 22, 23, cfg.commit(),
        now_s, @0x0, 0, kit::encs4(), clock, sc.ctx(),
    );
    ts::return_shared(pool);
    ts::return_shared(cfg);
    publics
}

/// The nullifiers of this transaction's `NewNullifier` events, in emit order.
fun nullifiers(): vector<u256> {
    event::events_by_type<NewNullifier>().map!(|e| bcs::new(bcs::to_bytes(&e)).peel_u256())
}

/// The commitments of this transaction's `NewCommitment` events, in emit order.
fun commitments(): vector<u256> {
    event::events_by_type<NewCommitment>().map!(|e| {
        let mut b = bcs::new(bcs::to_bytes(&e));
        b.peel_u64();
        b.peel_u256()
    })
}

fun spent<T>(sc: &mut Scenario, n: u256): bool {
    sc.next_tx(kit::admin());
    let pool = sc.take_shared<Pool<T>>();
    let s = pool::is_spent(&pool, n);
    ts::return_shared(pool);
    s
}

fun contains_bytes(hay: &vector<u8>, needle: &vector<u8>): bool {
    let (h, n) = (hay.length(), needle.length());
    if (h < n) return false;
    let mut i = 0;
    while (i + n <= h) {
        let mut j = 0;
        while (j < n && hay[i + j] == needle[j]) j = j + 1;
        if (j == n) return true;
        i = i + 1;
    };
    false
}

// ==== settle ====

#[test]
fun settle_publishes_the_lock_and_dummy_nullifiers_and_inserts_four_leaves_in_order() {
    let (mut sc, clock, mut l) = bidding_at_close();
    let c = call();
    settle_with(&mut sc, &clock, &mut l, c);
    assert_eq!(nullifiers(), vector[N_LOCK, N_DUMMY]);
    assert_eq!(commitments(), c.leaves);
    let encs = event::events_by_type<NewCommitment>().map!(|e| {
        let mut b = bcs::new(bcs::to_bytes(&e));
        b.peel_u64();
        b.peel_u256();
        b.peel_vec_u8()
    });
    assert_eq!(encs, kit::encs4());
    sc.next_tx(kit::admin());
    assert!(spent<TLOAN>(&mut sc, N_LOCK) && spent<TLOAN>(&mut sc, N_DUMMY));
    assert_eq!(l.state(), loan::state_active());
    assert_eq!(l.terms_commit(), TERMS);
    assert_eq!(l.delivery_for_testing(), c.d);
    assert_eq!(l.round_status_for_testing(0), 1);
    done(sc, clock, l);
}

#[test]
fun settle_writes_the_borrower_ciphertext_v1_and_starts_the_grace() {
    let (mut sc, clock, mut l) = bidding_at_close();
    settle_with(&mut sc, &clock, &mut l, call());
    let c = l.coll_for_testing();
    assert_eq!(collateral::keeper_ct_version(c), 1);
    assert!(collateral::ct_by_borrower(c));
    assert_eq!(collateral::hb_expiry_ms(c), kit::close_ms() + 600_000);
    done(sc, clock, l);
}

/// Freeze D17: `[root, n_lock, n_dummy, hCtx, hOut, hDel]`, `hCtx` over the request, round 0's field, `now_s`,
/// the stored fee commit and version, the ext and the price digest at the lower ltv.
#[test]
fun settle_publics_are_the_freeze_s_six_in_order() {
    let (mut sc, clock, mut l) = bidding_at_close();
    l.set_ltv_bps_for_testing(5_000);
    sc.next_tx(kit::admin());
    let pool_l = sc.take_shared_by_id<Pool<TLOAN>>(l.pool_l());
    let root = pool::root(&pool_l);
    ts::return_shared(pool_l);
    let c = call();
    let publics = settle_with(&mut sc, &clock, &mut l, c);
    let ext = rows::loan_ext(13, l.id(), l.pool_l(), 0, @0x0, &kit::encs4(), blake2b256(&good_ct(kit::key(), 1)));
    let price = rows::price_digest(PX, EXPO as u8, 8, 6, 5_000);
    let h_ctx = rows::fold_a2_ctx(
        l.req_commit(), loan::lock_field(kit::key(), 0), c.now_s, l.fee_commit(), l.cfg_version(), ext, price,
    );
    let expected = rows::public_inputs_bytes(vector[
        root,
        N_LOCK,
        N_DUMMY,
        h_ctx,
        rows::fold_a2_out(TERMS, c.leaves[0], c.leaves[1], c.leaves[2], c.leaves[3]),
        rows::fold_a2_del(&c.d, c.eph[0], c.eph[1], c.eph[2]),
    ]);
    assert_eq!(publics, expected);
    done(sc, clock, l);
}

/// The live market ltv binds when it is the lower one (7_000 at the kit's market, the loan stores 8_000 here).
#[test]
fun settle_folds_the_market_ltv_when_it_is_lower_than_the_stored_one() {
    let (mut sc, clock, mut l) = bidding_at_close();
    l.set_ltv_bps_for_testing(8_000);
    let publics = settle_with(&mut sc, &clock, &mut l, call());
    let ext = rows::loan_ext(13, l.id(), l.pool_l(), 0, @0x0, &kit::encs4(), blake2b256(&good_ct(kit::key(), 1)));
    let price = rows::price_digest(PX, EXPO as u8, 8, 6, 7_000);
    let c = call();
    let h_ctx = rows::fold_a2_ctx(
        l.req_commit(), loan::lock_field(kit::key(), 0), c.now_s, l.fee_commit(), l.cfg_version(), ext, price,
    );
    let mut b = bcs::new(publics);
    b.peel_u256();
    b.peel_u256();
    b.peel_u256();
    assert_eq!(b.peel_u256(), h_ctx);
    done(sc, clock, l);
}

/// The market lowers its ltv while round 0 is open (proposed before open, committed after the timelock, before
/// close). Settle proves at the live 6_000 and stores it, so later Health proofs do not use the 7_000 of open.
#[test]
fun settle_stores_the_live_ltv_when_the_market_lowered_it_during_the_round() {
    let (mut sc, mut clock) = kit::begin();
    let cap = sc.take_from_sender<MarketAdminCap>();
    let mut s = kit::take(&sc);
    market::propose(&cap, s.market_mut(), 6_000, 9_000, 500, 100, 50, &clock);
    let opened = kit::now() + market::timelock_ms() - 3_600_000;
    clock.set_for_testing(opened);
    let close = loan::close_after_for_testing(opened, 24);
    let action = kit::open_action(kit::key(), kit::req(), kit::sealed(), close, kit::market_id(&s), kit::coll_commit());
    let pass = kit::pass(kit::tag(), kit::key(), action);
    let mut l = kit::open_with(
        &mut s, &clock, pass, kit::key(), kit::req(), kit::sealed(), close, kit::coll_commit(), sc.ctx(),
    );
    l.lock_collateral(kit::coll_commit(), good_ct(kit::key(), 0));
    assert_eq!(l.ltv_bps(), 7_000);
    clock.set_for_testing(kit::now() + market::timelock_ms());
    market::commit(&cap, s.market_mut(), &clock);
    assert_eq!(kit::market(&s).ltv_limit(), 6_000);
    request::share_request(l);
    kit::give(s);
    sc.return_to_sender(cap);
    sc.next_tx(kit::admin());
    let mut l = sc.take_shared<ShieldedLoan<TCOLL, TLOAN>>();
    clock.set_for_testing(close);
    let mut c = call();
    c.now_s = close / 1000;
    settle_with(&mut sc, &clock, &mut l, c);
    assert_eq!(l.ltv_bps(), 6_000);
    done(sc, clock, l);
}

/// PRV-28 condition 6: nothing on the loan or its round names the lock the settle spent.
#[test]
fun after_settle_no_byte_of_the_loan_or_its_round_is_the_lock_nullifier() {
    let (mut sc, clock, mut l) = bidding_at_close();
    settle_with(&mut sc, &clock, &mut l, call());
    let (bytes, terms, n_lock) = (l.bytes_for_testing(0), TERMS, N_LOCK);
    assert!(contains_bytes(&bytes, &bcs::to_bytes(&terms)));
    assert!(!contains_bytes(&bytes, &bcs::to_bytes(&n_lock)));
    done(sc, clock, l);
}

/// PRV-28 condition 5, settle first: the reclaim of the same lock aborts in the pool's one table.
#[test, expected_failure(abort_code = 41_004, location = privacy_v3::pool)]
fun a_reclaim_after_a_settle_on_the_same_lock_aborts_41004() {
    let (mut sc, clock, mut l) = bidding_at_close();
    settle_with(&mut sc, &clock, &mut l, call());
    reclaim_on<TLOAN>(&mut sc, &clock, N_LOCK, 9_999, kit::close_ms() / 1000);
    done(sc, clock, l);
}

/// PRV-28 condition 5, reclaim first: the settle on the reclaimed lock aborts in the pool's one table.
#[test, expected_failure(abort_code = 41_004, location = privacy_v3::pool)]
fun a_settle_after_a_reclaim_of_its_lock_aborts_41004() {
    let (mut sc, clock, mut l) = bidding_at_close();
    reclaim_on<TLOAN>(&mut sc, &clock, N_LOCK, 9_999, kit::close_ms() / 1000);
    settle_with(&mut sc, &clock, &mut l, call());
    done(sc, clock, l);
}

/// The other lock of the same round settles after a reclaim of a losing one.
#[test]
fun a_settle_on_another_lock_after_a_reclaim_lands() {
    let (mut sc, clock, mut l) = bidding_at_close();
    reclaim_on<TLOAN>(&mut sc, &clock, N_LOCK, 9_999, kit::close_ms() / 1000);
    settle_with(&mut sc, &clock, &mut l, with_n_lock(call(), N_LOCK + 1));
    assert_eq!(l.state(), loan::state_active());
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 41_002, location = privacy_v3::pool)]
fun settle_against_a_root_the_pool_never_had_aborts_41002() {
    let (mut sc, clock, mut l) = bidding_at_close();
    let mut c = call();
    c.root = 12_345;
    settle_with(&mut sc, &clock, &mut l, c);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 41_003, location = privacy_v3::pool)]
fun settle_with_the_dummy_equal_to_the_lock_nullifier_aborts_41003() {
    let (mut sc, clock, mut l) = bidding_at_close();
    let mut c = call();
    c.n_dummy = N_LOCK;
    settle_with(&mut sc, &clock, &mut l, c);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_018, location = essey_v3::settle)]
fun settle_with_a_dummy_nullifier_at_r_aborts_42018() {
    let (mut sc, clock, mut l) = bidding_at_close();
    let mut c = call();
    c.n_dummy = domains::r();
    settle_with(&mut sc, &clock, &mut l, c);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_018, location = essey_v3::settle)]
fun settle_with_a_pad_at_r_aborts_42018() {
    let (mut sc, clock, mut l) = bidding_at_close();
    let mut c = call();
    *&mut c.leaves[3] = domains::r();
    settle_with(&mut sc, &clock, &mut l, c);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_018, location = essey_v3::settle)]
fun settle_with_three_delivery_values_aborts_42018() {
    let (mut sc, clock, mut l) = bidding_at_close();
    let mut c = call();
    c.d.pop_back();
    settle_with(&mut sc, &clock, &mut l, c);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_035, location = essey_v3::settle)]
fun settle_with_a_claim_above_the_reading_aborts_42035() {
    let (mut sc, clock, mut l) = bidding_at_close();
    let mut c = call();
    c.p_claim = PX + 1;
    settle_with(&mut sc, &clock, &mut l, c);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_035, location = essey_v3::settle)]
fun settle_with_a_claim_more_than_50_bps_under_the_reading_aborts_42035() {
    let (mut sc, clock, mut l) = bidding_at_close();
    let mut c = call();
    c.p_claim = PX / 10_000 * 9_949;
    settle_with(&mut sc, &clock, &mut l, c);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_037, location = essey_v3::settle)]
fun settle_of_a_loan_with_ltv_0_aborts_42037() {
    let (mut sc, clock, mut l) = bidding_at_close();
    l.set_ltv_bps_for_testing(0);
    settle_with(&mut sc, &clock, &mut l, call());
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_036, location = essey_v3::settle)]
fun settle_with_another_market_aborts_42036() {
    let (mut sc, clock, mut l) = bidding_at_close();
    sc.next_tx(kit::admin());
    market::init_for_testing(sc.ctx());
    sc.next_tx(kit::admin());
    let cap = sc.take_from_sender<MarketAdminCap>();
    kit::new_market(&mut sc, &cap, object::id_from_address(@0xC0), object::id_from_address(@0xC1));
    sc.return_to_sender(cap);
    sc.next_tx(kit::admin());
    let other = sc.take_shared<Market<TCOLL, TLOAN>>();
    assert!(object::id(&other) != l.market_id());
    let mut pool_l = sc.take_shared_by_id<Pool<TLOAN>>(l.pool_l());
    let r = reading(&clock);
    let c = call();
    let pass = pass_for(&l, kit::tag(), b"settle", vector[]);
    settle::settle_unverified_for_testing(
        &mut l, &mut pool_l, &other, &r, pass, vector[], 0, c.n_lock, c.n_dummy, c.terms, c.leaves[0], c.leaves[1],
        c.leaves[2], c.leaves[3], c.d, 21, 22, 23, c.p_claim, good_ct(kit::key(), 1), kit::encs4(), c.now_s, c.memo,
        &clock,
    );
    abort
}

#[test, expected_failure(abort_code = 42_003, location = essey_v3::settle)]
fun settle_with_another_member_s_pass_aborts_42003() {
    let (mut sc, clock, mut l) = bidding_at_close();
    let mut c = call();
    c.tag = kit::tag() + 1;
    settle_with(&mut sc, &clock, &mut l, c);
    done(sc, clock, l);
}

/// The pass binds `n_lock`: a pass made for one lock does not settle on another.
#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun a_pass_for_another_lock_aborts_41105() {
    let (mut sc, clock, mut l) = bidding_at_close();
    sc.next_tx(kit::admin());
    let mut pool_l = sc.take_shared_by_id<Pool<TLOAN>>(l.pool_l());
    let m = sc.take_shared<Market<TCOLL, TLOAN>>();
    let r = reading(&clock);
    let root = pool::root(&pool_l);
    let c = call();
    let pass = pass_for(&l, kit::tag(), b"settle", settle_args(&l, object::id(&m), &r, root, &with_n_lock(c, 5)));
    settle::settle_unverified_for_testing(
        &mut l, &mut pool_l, &m, &r, pass, vector[], root, c.n_lock, c.n_dummy, c.terms, c.leaves[0], c.leaves[1],
        c.leaves[2], c.leaves[3], c.d, 21, 22, 23, c.p_claim, good_ct(kit::key(), 1), kit::encs4(), c.now_s, c.memo,
        &clock,
    );
    abort
}

// F-B (Dec 1): the pass binds the reading by its feed id only, so a feed refresh between proving and sending
// does not move the binding, and `open_price_ok` stays the only freshness gate.

#[test]
fun a_pass_made_before_a_feed_refresh_still_settles() {
    let (mut sc, clock, mut l) = bidding_at_close();
    settle_over(&mut sc, &clock, &mut l, call(), reading(&clock), refreshed(&clock));
    assert_eq!(l.state(), loan::state_active());
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun a_pass_made_over_another_feed_aborts_41105() {
    let (mut sc, clock, mut l) = bidding_at_close();
    settle_over(&mut sc, &clock, &mut l, call(), other_feed(&clock), reading(&clock));
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 45_009, location = essey_v3_market::market)]
fun settle_with_a_reading_of_another_feed_aborts_45009() {
    let (mut sc, clock, mut l) = bidding_at_close();
    settle_over(&mut sc, &clock, &mut l, call(), other_feed(&clock), other_feed(&clock));
    done(sc, clock, l);
}

/// No cross-loan replay: a settle pass made for loan `a` does not settle loan `b` at the same nonce.
#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun a_settle_pass_for_another_loan_aborts_41105() {
    let (mut sc, mut clock) = kit::begin();
    let a = kit::bidding(&mut sc, &clock, kit::key());
    let mut b = kit::bidding(&mut sc, &clock, kit::key() + 1);
    clock.set_for_testing(kit::close_ms());
    assert!(a.id() != b.id() && a.nonce_for_testing() == b.nonce_for_testing());
    sc.next_tx(kit::admin());
    let mut pool_l = sc.take_shared_by_id<Pool<TLOAN>>(b.pool_l());
    let m = sc.take_shared<Market<TCOLL, TLOAN>>();
    let r = reading(&clock);
    let root = pool::root(&pool_l);
    let c = call();
    let pass = pass_for(&a, kit::tag(), b"settle", settle_args(&a, object::id(&m), &r, root, &c));
    settle::settle_unverified_for_testing(
        &mut b, &mut pool_l, &m, &r, pass, vector[], root, c.n_lock, c.n_dummy, c.terms, c.leaves[0], c.leaves[1],
        c.leaves[2], c.leaves[3], c.d, 21, 22, 23, c.p_claim, good_ct(kit::key(), 1), kit::encs4(), c.now_s, c.memo,
        &clock,
    );
    abort
}

#[test, expected_failure(abort_code = 42_001, location = essey_v3::settle)]
fun a_second_settle_aborts_42001() {
    let (mut sc, clock, mut l) = bidding_at_close();
    settle_with(&mut sc, &clock, &mut l, call());
    settle_with(&mut sc, &clock, &mut l, with_n_lock(call(), N_LOCK + 1));
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_007, location = essey_v3::settle)]
fun settle_before_close_aborts_42007() {
    let (mut sc, mut clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    clock.set_for_testing(kit::close_ms() - 15_000);
    let mut c = call();
    c.now_s = (kit::close_ms() - 15_000) / 1000;
    settle_with(&mut sc, &clock, &mut l, c);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_047, location = essey_v3::settle)]
fun settle_off_the_15_s_grid_aborts_42047() {
    let (mut sc, mut clock, mut l) = bidding_at_close();
    clock.set_for_testing(kit::close_ms() + 20_000);
    let mut c = call();
    c.now_s = kit::close_ms() / 1000 + 1;
    settle_with(&mut sc, &clock, &mut l, c);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_045, location = essey_v3::loan)]
fun settle_with_a_short_memo_aborts_42045() {
    let (mut sc, clock, mut l) = bidding_at_close();
    let mut c = call();
    c.memo = b"short";
    settle_with(&mut sc, &clock, &mut l, c);
    done(sc, clock, l);
}

// ==== refi settle ====

/// An ACTIVE loan taken into refi round 1 by `open_refi`, the clock on that round's close.
fun refi_at_close(): (Scenario, Clock, ShieldedLoan<TCOLL, TLOAN>) {
    let (mut sc, mut clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    l.activate_for_testing(TERMS - 1);
    kit::refi(&mut sc, &clock, &mut l, kit::req() + 1);
    clock.set_for_testing(l.close_ms());
    (sc, clock, l)
}

fun refi_call(l: &ShieldedLoan<TCOLL, TLOAN>): Call {
    let mut c = call();
    c.now_s = l.close_ms() / 1000;
    c
}

#[test]
fun settle_refi_publishes_two_nullifiers_inserts_four_leaves_and_reserves_nothing() {
    let (mut sc, clock, mut l) = refi_at_close();
    let c = refi_call(&l);
    settle_refi_lands(&mut sc, &clock, &mut l, c);
    assert_eq!(nullifiers(), vector[N_LOCK, N_DUMMY]);
    assert_eq!(commitments(), c.leaves);
    sc.next_tx(kit::admin());
    let pool_l = sc.take_shared_by_id<Pool<TLOAN>>(l.pool_l());
    assert_eq!(pool::reserved_pairs(&pool_l), 0);
    ts::return_shared(pool_l);
    assert_eq!(l.state(), loan::state_active());
    assert_eq!(l.terms_commit(), TERMS);
    assert_eq!(l.payoff_eph_for_testing(), vector[c.eph_p]);
    done(sc, clock, l);
}

fun settle_refi_lands(sc: &mut Scenario, clock: &Clock, l: &mut ShieldedLoan<TCOLL, TLOAN>, c: Call) {
    refi_with(sc, clock, l, c);
}

/// Freeze D18: `[root, n_lock, n_dummy, hCtx, hOut, hDel, hOld]`.
#[test]
fun settle_refi_publics_are_the_freeze_s_seven_in_order() {
    let (mut sc, clock, mut l) = refi_at_close();
    sc.next_tx(kit::admin());
    let pool_l = sc.take_shared_by_id<Pool<TLOAN>>(l.pool_l());
    let root = pool::root(&pool_l);
    ts::return_shared(pool_l);
    let c = refi_call(&l);
    let (req, old_terms) = (l.req_commit(), l.terms_commit());
    let publics = refi_with(&mut sc, &clock, &mut l, c);
    let ext = rows::loan_ext(15, l.id(), l.pool_l(), 1, @0x0, &kit::encs4(), blake2b256(&good_ct(kit::key(), 1)));
    let h_ctx = rows::fold_a6_ctx(req, loan::lock_field(kit::key(), 1), c.now_s, l.fee_commit(), l.cfg_version(), ext);
    let price = rows::price_digest(PX, EXPO as u8, 8, 6, 7_000);
    let expected = rows::public_inputs_bytes(vector[
        root,
        N_LOCK,
        N_DUMMY,
        h_ctx,
        rows::fold_a6_out(TERMS, c.leaves[0], c.leaves[1], c.leaves[2], c.leaves[3]),
        rows::fold_a6_del(&c.d, c.eph[0], c.eph[1], c.eph[2], &c.eph_p),
        rows::fold_a6_old(old_terms, kit::coll_commit(), price),
    ]);
    assert_eq!(publics, expected);
    done(sc, clock, l);
}

#[test]
fun after_settle_refi_no_byte_of_the_loan_or_its_round_is_the_lock_nullifier() {
    let (mut sc, clock, mut l) = refi_at_close();
    let c = refi_call(&l);
    refi_with(&mut sc, &clock, &mut l, c);
    let n_lock = bcs::to_bytes(&c.n_lock);
    assert!(!contains_bytes(&l.bytes_for_testing(1), &n_lock));
    assert!(!contains_bytes(&l.bytes_for_testing(0), &n_lock));
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 41_004, location = privacy_v3::pool)]
fun a_reclaim_after_a_refi_settle_on_the_same_lock_aborts_41004() {
    let (mut sc, clock, mut l) = refi_at_close();
    let c = refi_call(&l);
    refi_with(&mut sc, &clock, &mut l, c);
    reclaim_on<TLOAN>(&mut sc, &clock, N_LOCK, 9_999, c.now_s);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 41_004, location = privacy_v3::pool)]
fun a_refi_settle_after_a_reclaim_of_its_lock_aborts_41004() {
    let (mut sc, clock, mut l) = refi_at_close();
    let c = refi_call(&l);
    reclaim_on<TLOAN>(&mut sc, &clock, N_LOCK, 9_999, c.now_s);
    refi_with(&mut sc, &clock, &mut l, c);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_018, location = essey_v3::refi)]
fun settle_refi_with_a_dummy_at_r_aborts_42018() {
    let (mut sc, clock, mut l) = refi_at_close();
    let mut c = refi_call(&l);
    c.n_dummy = domains::r();
    refi_with(&mut sc, &clock, &mut l, c);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_035, location = essey_v3::refi)]
fun settle_refi_with_a_claim_above_the_reading_aborts_42035() {
    let (mut sc, clock, mut l) = refi_at_close();
    let mut c = refi_call(&l);
    c.p_claim = PX + 1;
    refi_with(&mut sc, &clock, &mut l, c);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_035, location = essey_v3::refi)]
fun settle_refi_with_a_claim_more_than_50_bps_under_the_reading_aborts_42035() {
    let (mut sc, clock, mut l) = refi_at_close();
    let mut c = refi_call(&l);
    c.p_claim = PX / 10_000 * 9_949;
    refi_with(&mut sc, &clock, &mut l, c);
    done(sc, clock, l);
}

#[test]
fun a_refi_pass_made_before_a_feed_refresh_still_settles() {
    let (mut sc, clock, mut l) = refi_at_close();
    let c = refi_call(&l);
    refi_over(&mut sc, &clock, &mut l, c, reading(&clock), refreshed(&clock));
    assert_eq!(l.state(), loan::state_active());
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun a_refi_pass_made_over_another_feed_aborts_41105() {
    let (mut sc, clock, mut l) = refi_at_close();
    let c = refi_call(&l);
    refi_over(&mut sc, &clock, &mut l, c, other_feed(&clock), reading(&clock));
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 45_009, location = essey_v3_market::market)]
fun settle_refi_with_a_reading_of_another_feed_aborts_45009() {
    let (mut sc, clock, mut l) = refi_at_close();
    let c = refi_call(&l);
    refi_over(&mut sc, &clock, &mut l, c, other_feed(&clock), other_feed(&clock));
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun a_refi_settle_pass_for_another_loan_aborts_41105() {
    let (mut sc, mut clock) = kit::begin();
    let mut a = kit::bidding(&mut sc, &clock, kit::key());
    a.activate_for_testing(TERMS - 1);
    kit::refi(&mut sc, &clock, &mut a, kit::req() + 1);
    let mut b = kit::bidding(&mut sc, &clock, kit::key() + 1);
    b.activate_for_testing(TERMS - 1);
    kit::refi(&mut sc, &clock, &mut b, kit::req() + 2);
    clock.set_for_testing(b.close_ms());
    assert!(a.id() != b.id() && a.nonce_for_testing() == b.nonce_for_testing());
    sc.next_tx(kit::admin());
    let mut pool_l = sc.take_shared_by_id<Pool<TLOAN>>(b.pool_l());
    let m = sc.take_shared<Market<TCOLL, TLOAN>>();
    let r = reading(&clock);
    let root = pool::root(&pool_l);
    let c = refi_call(&b);
    let pass = pass_for(&a, kit::tag(), b"settle_refi", refi_args(&a, object::id(&m), &r, root, &c));
    refi::settle_refi_unverified_for_testing(
        &mut b, &mut pool_l, &m, &r, pass, vector[], root, c.n_lock, c.n_dummy, c.terms, c.leaves[0], c.leaves[1], c.d,
        c.eph[0], c.eph[1], c.eph[2], c.leaves[2], c.leaves[3], c.eph_p, c.p_claim, good_ct(kit::key(), 1),
        kit::encs4(), c.now_s, c.memo, &clock,
    );
    abort
}

#[test]
fun open_refi_reserves_no_pool_pair() {
    let (mut sc, clock, l) = refi_at_close();
    sc.next_tx(kit::admin());
    let pool_l = sc.take_shared_by_id<Pool<TLOAN>>(l.pool_l());
    assert_eq!(pool::room_reserved(&pool_l, l.id()), 0);
    ts::return_shared(pool_l);
    done(sc, clock, l);
}

// ==== repay ====

fun repay_now(sc: &mut Scenario, l: &mut ShieldedLoan<TCOLL, TLOAN>): vector<u8> {
    sc.next_tx(kit::admin());
    let mut pool_l = sc.take_shared_by_id<Pool<TLOAN>>(l.pool_l());
    let root = pool::root(&pool_l);
    let publics = repay::repay_unverified_for_testing(
        l, &mut pool_l, vector[], root, 9_101, 9_102, 9_103, 9_104, 9_105, 9_106, vector[41, 42], 21, 22, 23, @0x0, 0,
        kit::encs4(), sc.ctx(),
    );
    ts::return_shared(pool_l);
    publics
}

#[test]
fun repay_spends_two_notes_and_inserts_the_four_leaves_in_order() {
    let (mut sc, clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    l.activate_for_testing(TERMS);
    repay_now(&mut sc, &mut l);
    assert_eq!(nullifiers(), vector[9_101, 9_102]);
    assert_eq!(commitments(), vector[9_103, 9_104, 9_105, 9_106]);
    assert_eq!(l.state(), loan::state_repaid());
    assert_eq!(l.repay_eph_for_testing(), option::some(vector[41, 42]));
    done(sc, clock, l);
}

#[test]
fun repay_publics_are_today_s_eight() {
    let (mut sc, clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    l.activate_for_testing(TERMS);
    sc.next_tx(kit::admin());
    let pool_l = sc.take_shared_by_id<Pool<TLOAN>>(l.pool_l());
    let root = pool::root(&pool_l);
    ts::return_shared(pool_l);
    let publics = repay_now(&mut sc, &mut l);
    let ext = rows::loan_ext(14, l.id(), l.pool_l(), 0, @0x0, &kit::encs4(), vector[]);
    let h_ctx = rows::fold_a3_ctx(TERMS, l.fee_commit(), 41, 42, 21, 22, 23, ext, 0);
    let expected = rows::public_inputs_bytes(vector[9_103, 9_104, 9_105, 9_106, h_ctx, root, 9_101, 9_102]);
    assert_eq!(publics, expected);
    done(sc, clock, l);
}

#[test]
fun repay_during_a_refi_round_cancels_the_round_and_touches_no_reservation() {
    let (mut sc, clock, mut l) = refi_at_close();
    repay_now(&mut sc, &mut l);
    assert_eq!(l.round_status_for_testing(1), 2);
    assert_eq!(l.state(), loan::state_repaid());
    done(sc, clock, l);
}

// ==== reclaim ====

#[test]
fun reclaim_takes_no_loan_and_inserts_refund_fee_and_two_pads_under_the_lock_and_dummy() {
    let (mut sc, clock) = kit::begin();
    reclaim_on<TLOAN>(&mut sc, &clock, N_LOCK, N_DUMMY, kit::now() / 1000);
    assert_eq!(nullifiers(), vector[N_LOCK, N_DUMMY]);
    assert_eq!(commitments(), vector[8_001, 8_002, 8_003, 8_004]);
    sc.next_tx(kit::admin());
    assert!(spent<TLOAN>(&mut sc, N_LOCK) && spent<TLOAN>(&mut sc, N_DUMMY));
    kit::finish(sc, clock);
}

/// Coordinator ruling Q2: one entry for offer and bid locks; a bid lock lives in the sale coin's pool.
#[test]
fun reclaim_works_on_any_pool_that_allows_the_loan_witness() {
    let (mut sc, clock) = kit::begin();
    reclaim_on<TCOLL>(&mut sc, &clock, N_LOCK, N_DUMMY, kit::now() / 1000);
    sc.next_tx(kit::admin());
    assert!(spent<TCOLL>(&mut sc, N_LOCK) && !spent<TLOAN>(&mut sc, N_LOCK));
    kit::finish(sc, clock);
}

/// Freeze D21: `[root, n_lock, n_dummy, hCtx, hOut]`; `hCtx` folds the accepted fee commit and `now_s`.
#[test]
fun reclaim_publics_are_the_freeze_s_five_and_fold_now_s() {
    let (mut sc, clock) = kit::begin();
    sc.next_tx(kit::admin());
    let pool_l = sc.take_shared<Pool<TLOAN>>();
    let root = pool::root(&pool_l);
    ts::return_shared(pool_l);
    let now_s = kit::now() / 1000 - 15;
    let publics = reclaim_on<TLOAN>(&mut sc, &clock, N_LOCK, N_DUMMY, now_s);
    let h_ctx = rows::fold_reclaim_ctx(kit::fee_commit(), domains::addr_field(@0x0), 0, now_s, rows::enc_hash(&kit::encs4()));
    let h_out = rows::fold_reclaim_out(8_001, 8_002, 8_003, 8_004, 21, 22, 23);
    assert_eq!(publics, rows::public_inputs_bytes(vector[root, N_LOCK, N_DUMMY, h_ctx, h_out]));
    kit::finish(sc, clock);
}

#[test]
fun reclaim_at_the_oldest_now_s_the_window_allows_lands() {
    let (mut sc, clock) = kit::begin();
    reclaim_on<TLOAN>(&mut sc, &clock, N_LOCK, N_DUMMY, kit::now() / 1000 - 120);
    kit::finish(sc, clock);
}

/// PRV-28 condition 4: Move holds `now_s` to the clock, so the bond switch is proved at the real time.
#[test, expected_failure(abort_code = 42_033, location = essey_v3::settle)]
fun reclaim_with_now_s_ahead_of_the_clock_aborts_42033() {
    let (mut sc, clock) = kit::begin();
    reclaim_on<TLOAN>(&mut sc, &clock, N_LOCK, N_DUMMY, kit::now() / 1000 + 15);
    kit::finish(sc, clock);
}

#[test, expected_failure(abort_code = 42_033, location = essey_v3::settle)]
fun reclaim_with_now_s_135_s_behind_the_clock_aborts_42033() {
    let (mut sc, clock) = kit::begin();
    reclaim_on<TLOAN>(&mut sc, &clock, N_LOCK, N_DUMMY, kit::now() / 1000 - 135);
    kit::finish(sc, clock);
}

#[test, expected_failure(abort_code = 42_047, location = essey_v3::settle)]
fun reclaim_off_the_15_s_grid_aborts_42047() {
    let (mut sc, clock) = kit::begin();
    reclaim_on<TLOAN>(&mut sc, &clock, N_LOCK, N_DUMMY, kit::now() / 1000 - 1);
    kit::finish(sc, clock);
}

#[test, expected_failure(abort_code = 42_018, location = essey_v3::reclaim)]
fun reclaim_with_a_dummy_at_r_aborts_42018() {
    let (mut sc, clock) = kit::begin();
    reclaim_on<TLOAN>(&mut sc, &clock, N_LOCK, domains::r(), kit::now() / 1000);
    kit::finish(sc, clock);
}

#[test, expected_failure(abort_code = 42_027, location = essey_v3::reclaim)]
fun reclaim_with_another_pool_s_fee_config_aborts_42027() {
    let (mut sc, clock) = kit::begin();
    let cap = sc.take_from_sender<FeeAdminCap>();
    let other = fee_config::create<TLOAN>(&cap, kit::fee_commit(), sc.ctx());
    sc.return_to_sender(cap);
    sc.next_tx(kit::admin());
    let mut pool_l = sc.take_shared<Pool<TLOAN>>();
    let cfg = sc.take_shared_by_id<FeeConfig<TLOAN>>(other);
    assert!(other != pool::fee_cfg_id(&pool_l));
    let root = pool::root(&pool_l);
    reclaim::reclaim_unverified_for_testing(
        &mut pool_l, &cfg, vector[], root, N_LOCK, N_DUMMY, 1, 2, 3, 4, 21, 22, 23, cfg.commit(), kit::now() / 1000,
        @0x0, 0, kit::encs4(), &clock, sc.ctx(),
    );
    abort
}

#[test, expected_failure(abort_code = 42_028, location = essey_v3::reclaim)]
fun a_reclaim_fee_to_no_relayer_aborts_42028() {
    let (mut sc, clock) = kit::begin();
    let mut pool_l = sc.take_shared<Pool<TLOAN>>();
    let cfg = sc.take_shared_by_id<FeeConfig<TLOAN>>(pool::fee_cfg_id(&pool_l));
    let root = pool::root(&pool_l);
    reclaim::reclaim_unverified_for_testing(
        &mut pool_l, &cfg, vector[], root, N_LOCK, N_DUMMY, 1, 2, 3, 4, 21, 22, 23, cfg.commit(), kit::now() / 1000,
        @0x0, 1, kit::encs4(), &clock, sc.ctx(),
    );
    abort
}

#[test, expected_failure(abort_code = 42_029, location = essey_v3::reclaim)]
fun a_reclaim_fee_to_a_relayer_that_is_not_the_sender_aborts_42029() {
    let (mut sc, clock) = kit::begin();
    let mut pool_l = sc.take_shared<Pool<TLOAN>>();
    let cfg = sc.take_shared_by_id<FeeConfig<TLOAN>>(pool::fee_cfg_id(&pool_l));
    let root = pool::root(&pool_l);
    reclaim::reclaim_unverified_for_testing(
        &mut pool_l, &cfg, vector[], root, N_LOCK, N_DUMMY, 1, 2, 3, 4, 21, 22, 23, cfg.commit(), kit::now() / 1000,
        kit::relayer(), 1, kit::encs4(), &clock, sc.ctx(),
    );
    abort
}

// ==== reclaim_coll ====

/// A DRAFT with its collateral locked, cancelled in the transaction that opened it.
fun cancelled_locked(sc: &mut Scenario, clock: &Clock): ShieldedLoan<TCOLL, TLOAN> {
    let mut s = kit::take(sc);
    let mut l = kit::open_locked(&mut s, clock, kit::key(), sc.ctx());
    kit::give(s);
    request::cancel(&mut l, kit::cancel_pass(kit::tag(), kit::key()), clock);
    l
}

fun reclaim_coll_now(sc: &mut Scenario, l: &mut ShieldedLoan<TCOLL, TLOAN>): vector<u8> {
    sc.next_tx(kit::admin());
    let mut pool_c = sc.take_shared<Pool<TCOLL>>();
    let publics = reclaim_coll::reclaim_coll_unverified_for_testing(
        l, &mut pool_c, vector[], 9_201, 9_202, 9_203, 9_204, 9_205, 9_206, 21, 22, 23, kit::encs4(),
    );
    ts::return_shared(pool_c);
    publics
}

#[test]
fun reclaim_coll_puts_its_nullifier_and_a_dummy_in_the_pool_and_inserts_four_leaves() {
    let (mut sc, clock) = kit::begin();
    let mut l = cancelled_locked(&mut sc, &clock);
    let publics = reclaim_coll_now(&mut sc, &mut l);
    assert_eq!(nullifiers(), vector[9_201, 9_202]);
    assert_eq!(commitments(), vector[9_203, 9_204, 9_205, 9_206]);
    sc.next_tx(kit::admin());
    assert!(spent<TCOLL>(&mut sc, 9_201) && spent<TCOLL>(&mut sc, 9_202));
    assert!(!collateral::is_locked(l.coll_for_testing()));
    let h_out = rows::fold_reclaim_coll_out(9_203, 9_204, 9_205, 9_206);
    let h_ctx = rows::fold_reclaim_coll_ctx(kit::key(), l.coll_fee_commit(), 21, 22, 23, rows::enc_hash(&kit::encs4()));
    let expected = rows::public_inputs_bytes(vector[kit::coll_commit(), 9_201, 9_202, kit::key(), h_out, h_ctx]);
    assert_eq!(publics, expected);
    std::unit_test::destroy(l);
    kit::finish(sc, clock);
}

#[test, expected_failure(abort_code = 42_016, location = essey_v3::collateral)]
fun a_second_reclaim_coll_aborts_42016() {
    let (mut sc, clock) = kit::begin();
    let mut l = cancelled_locked(&mut sc, &clock);
    reclaim_coll_now(&mut sc, &mut l);
    reclaim_coll_now(&mut sc, &mut l);
    abort
}

#[test, expected_failure(abort_code = 42_001, location = essey_v3::loan)]
fun reclaim_coll_of_a_bidding_loan_aborts_42001() {
    let (mut sc, clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    reclaim_coll_now(&mut sc, &mut l);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_018, location = essey_v3::reclaim_coll)]
fun reclaim_coll_with_a_dummy_at_r_aborts_42018() {
    let (mut sc, clock) = kit::begin();
    let mut l = cancelled_locked(&mut sc, &clock);
    sc.next_tx(kit::admin());
    let mut pool_c = sc.take_shared<Pool<TCOLL>>();
    reclaim_coll::reclaim_coll_unverified_for_testing(
        &mut l, &mut pool_c, vector[], 9_201, domains::r(), 1, 2, 3, 4, 21, 22, 23, kit::encs4(),
    );
    abort
}
