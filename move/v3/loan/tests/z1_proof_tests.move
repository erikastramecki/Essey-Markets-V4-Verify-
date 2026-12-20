/// The Z1 loan entries against real proofs under the TEST-ONLY Z1 keys: reclaim (kind 3), reclaim_coll (17),
/// settle (13), repay (14), settle_refi (15), lock_collateral and topup (16 with 20) and the Health-only
/// entries (20). Each world is built to the values its generator proved for;
/// `z1_entry_tests` covers every other line of the same entries through their unverified twins.
#[test_only]
module essey_v3::z1_proof_tests;

use essey_v3::collateral;
use essey_v3::collateral_tests::good_ct;
use essey_v3::entry_kit as kit;
use essey_v3::keeper;
use essey_v3::liquidation;
use essey_v3::liquidation_fixtures as lqfx;
use essey_v3::loan::{Self, ShieldedLoan};
use essey_v3::loan_refi_fixtures as rffx;
use essey_v3::loan_repay_fixtures as rpfx;
use essey_v3::loan_settle_fixtures as lsfx;
use essey_v3::reclaim;
use essey_v3::reclaim_coll;
use essey_v3::reclaim_coll_fixtures as rcfx;
use essey_v3::reclaim_fixtures as rfx;
use essey_v3::refi;
use essey_v3::repay;
use essey_v3::request;
use essey_v3::settle;
use essey_v3::tcoll::TCOLL;
use essey_v3::tloan::TLOAN;
use essey_v3_config::fee_config::{Self, FeeAdminCap, FeeConfig};
use essey_v3_market::market::Market;
use privacy_v3::membership::Membership;
use privacy_v3::pool::{Self, Pool};
use std::unit_test::{assert_eq, destroy};
use sui::clock::Clock;
use sui::hash::blake2b256;
use sui::test_scenario::{Self as ts, Scenario};

const PX: u64 = 6_000_000_000_000;

/// The four 128-byte ciphertexts the generators hash: 0x11, 0x22, 0x33, 0x44, every byte xor `seed`.
fun fixture_encs(seed: u8): vector<vector<u8>> {
    vector[0x11u8, 0x22, 0x33, 0x44].map!(|b| vector::tabulate!(128, |_| b ^ seed))
}

/// Moves the fee config of `T`'s pool to `commit` with no grace, then starts the next transaction.
fun update_fee<T>(sc: &mut Scenario, clock: &Clock, commit: u256) {
    let cap = sc.take_from_sender<FeeAdminCap>();
    let pool = sc.take_shared<Pool<T>>();
    let mut cfg = sc.take_shared_by_id<FeeConfig<T>>(pool::fee_cfg_id(&pool));
    fee_config::update(&cap, &mut cfg, commit, 0, clock);
    ts::return_shared(cfg);
    ts::return_shared(pool);
    sc.return_to_sender(cap);
    sc.next_tx(kit::admin());
}

/// Appends `leaves` (an even count) to tree 0 of `T`'s pool.
fun insert<T>(sc: &mut Scenario, leaves: vector<u256>) {
    let mut pool = sc.take_shared<Pool<T>>();
    let mut i = 0;
    while (i < leaves.length()) {
        pool::insert_into_tree_0_for_testing(&mut pool, leaves[i], leaves[i + 1]);
        i = i + 2;
    };
    ts::return_shared(pool);
    sc.next_tx(kit::admin());
}

// ==== reclaim, kind 3 ====

/// The kit's loan pool on the reclaim fixture's fee commit and tree, the clock at `now_s`.
fun reclaim_world(now_s: u64): (Scenario, Clock) {
    let (mut sc, mut clock) = kit::begin();
    update_fee<TLOAN>(&mut sc, &clock, rfx::fee_commit());
    insert<TLOAN>(&mut sc, rfx::tree_leaves());
    clock.set_for_testing(now_s * 1000);
    (sc, clock)
}

public struct Reclaim has copy, drop {
    proof: vector<u8>,
    now_s: u64,
    n: u256,
    n_dummy: u256,
    leaves: vector<u256>,
    eph: vector<u256>,
    encs: vector<vector<u8>>,
}

fun offer_on_time(): Reclaim {
    Reclaim {
        proof: rfx::offer_on_time_proof(), now_s: rfx::offer_on_time_now_s(), n: rfx::offer_on_time_n(),
        n_dummy: rfx::offer_on_time_n_dummy(), leaves: rfx::offer_on_time_leaves(), eph: rfx::offer_on_time_eph(),
        encs: fixture_encs(0),
    }
}

fun offer_early(): Reclaim {
    Reclaim {
        proof: rfx::offer_early_proof(), now_s: rfx::offer_early_now_s(), n: rfx::offer_early_n(),
        n_dummy: rfx::offer_early_n_dummy(), leaves: rfx::offer_early_leaves(), eph: rfx::offer_early_eph(),
        encs: fixture_encs(0),
    }
}

fun bid(): Reclaim {
    Reclaim {
        proof: rfx::bid_proof(), now_s: rfx::bid_now_s(), n: rfx::bid_n(), n_dummy: rfx::bid_n_dummy(),
        leaves: rfx::bid_leaves(), eph: rfx::bid_eph(), encs: fixture_encs(0),
    }
}

fun reclaim_with(sc: &mut Scenario, clock: &Clock, c: Reclaim) {
    sc.next_tx(kit::admin());
    let mut pool = sc.take_shared<Pool<TLOAN>>();
    let cfg = sc.take_shared_by_id<FeeConfig<TLOAN>>(pool::fee_cfg_id(&pool));
    reclaim::reclaim(
        &mut pool, &cfg, c.proof, rfx::root(), c.n, c.n_dummy, c.leaves[0], c.leaves[1], c.leaves[2], c.leaves[3],
        c.eph[0], c.eph[1], c.eph[2], rfx::fee_commit(), c.now_s, @0x0, 0, c.encs, clock, sc.ctx(),
    );
    ts::return_shared(pool);
    ts::return_shared(cfg);
}

fun reclaim_one(c: Reclaim) {
    let (mut sc, clock) = reclaim_world(c.now_s);
    reclaim_with(&mut sc, &clock, c);
    sc.next_tx(kit::admin());
    let pool = sc.take_shared<Pool<TLOAN>>();
    assert!(pool.is_spent(c.n) && pool.is_spent(c.n_dummy));
    assert_eq!(pool.next_index(), 8);
    ts::return_shared(pool);
    kit::finish(sc, clock);
}

#[test]
fun reclaim_an_offer_lock_on_time_with_its_real_proof() { reclaim_one(offer_on_time()) }

#[test]
fun reclaim_an_offer_lock_early_with_its_real_proof_pays_the_bond() { reclaim_one(offer_early()) }

#[test]
fun reclaim_a_bid_lock_with_its_real_proof_through_the_same_entry() { reclaim_one(bid()) }

#[test, expected_failure(abort_code = 42_010, location = essey_v3::reclaim)]
fun reclaim_a_proof_made_for_other_ciphertexts_is_refused_42010() {
    let mut c = offer_on_time();
    c.proof = rfx::offer_other_encs_proof();
    reclaim_one(c);
}

#[test, expected_failure(abort_code = 42_010, location = essey_v3::reclaim)]
fun reclaim_the_early_proof_at_the_on_time_second_is_refused_42010() {
    let mut c = offer_early();
    c.now_s = rfx::offer_on_time_now_s();
    reclaim_one(c);
}

// ==== reclaim_coll, kind 17 ====

/// A loan opened after the collateral fee config moved to the fixture's commit, its collateral locked under the
/// fixture's note, then cancelled: what `reclaim_coll_fixtures` proved against.
fun cancelled_on_the_fixture_lock(): (Scenario, Clock, ShieldedLoan<TCOLL, TLOAN>) {
    let (mut sc, clock) = kit::begin();
    update_fee<TCOLL>(&mut sc, &clock, rcfx::fee_commit());
    let lock = rcfx::main_lock();
    let mut s = kit::take(&sc);
    let action = kit::open_action(kit::key(), kit::req(), kit::sealed(), kit::close_ms(), kit::market_id(&s), lock);
    let pass = kit::pass(kit::tag(), kit::key(), action);
    let mut l = kit::open_with(
        &mut s, &clock, pass, kit::key(), kit::req(), kit::sealed(), kit::close_ms(), lock, sc.ctx(),
    );
    l.lock_collateral(lock, good_ct(kit::key(), 0));
    kit::give(s);
    request::cancel(&mut l, kit::cancel_pass(kit::tag(), kit::key()), &clock);
    sc.next_tx(kit::admin());
    (sc, clock, l)
}

fun reclaim_coll_main(sc: &mut Scenario, l: &mut ShieldedLoan<TCOLL, TLOAN>, proof: vector<u8>) {
    let mut pool_c = sc.take_shared<Pool<TCOLL>>();
    let (pads, eph) = (rcfx::main_pads(), rcfx::main_eph());
    reclaim_coll::reclaim_coll(
        l, &mut pool_c, proof, rcfx::main_n(), rcfx::main_n_dummy(), rcfx::main_out_note(), rcfx::main_fee_note(),
        pads[0], pads[1], eph[0], eph[1], eph[2], vector::tabulate!(4, |_| kit::enc()),
    );
    ts::return_shared(pool_c);
}

#[test]
fun reclaim_coll_returns_the_collateral_of_a_cancelled_loan_with_its_real_proof() {
    let (mut sc, clock, mut l) = cancelled_on_the_fixture_lock();
    assert_eq!(l.coll_fee_commit(), rcfx::fee_commit());
    reclaim_coll_main(&mut sc, &mut l, rcfx::main_proof());
    sc.next_tx(kit::admin());
    let pool_c = sc.take_shared<Pool<TCOLL>>();
    assert!(pool_c.is_spent(rcfx::main_n()) && pool_c.is_spent(rcfx::main_n_dummy()));
    ts::return_shared(pool_c);
    assert!(!collateral::is_locked(l.coll_for_testing()));
    destroy(l);
    kit::finish(sc, clock);
}

#[test, expected_failure(abort_code = 42_010, location = essey_v3::reclaim_coll)]
fun reclaim_coll_a_proof_for_another_lock_is_refused_42010() {
    let (mut sc, _clock, mut l) = cancelled_on_the_fixture_lock();
    reclaim_coll_main(&mut sc, &mut l, rcfx::other_lock_proof());
    abort
}

#[test, expected_failure(abort_code = 42_010, location = essey_v3::reclaim_coll)]
fun reclaim_coll_a_proof_for_the_changed_fee_config_is_refused_42010() {
    let (mut sc, _clock, mut l) = cancelled_on_the_fixture_lock();
    reclaim_coll_main(&mut sc, &mut l, rcfx::new_cfg_proof());
    abort
}

// ==== lock_collateral, kind 16 with Health OPEN (kind 20) ====

/// A DRAFT on the fixture request and collateral note, the collateral fee config moved to the fixture's commit
/// (version 2), and the two input notes first in the collateral pool.
fun lock_world(): (Scenario, Clock, ShieldedLoan<TCOLL, TLOAN>) {
    let (mut sc, clock) = kit::begin();
    update_fee<TCOLL>(&mut sc, &clock, lqfx::fee_commit());
    insert<TCOLL>(&mut sc, lqfx::in_notes());
    let mut s = kit::take(&sc);
    let (req, lock) = (lqfx::req_commit(), lqfx::lock());
    let action = kit::open_action(kit::key(), req, kit::sealed(), kit::close_ms(), kit::market_id(&s), lock);
    let pass = kit::pass(kit::tag(), kit::key(), action);
    let l = kit::open_with(&mut s, &clock, pass, kit::key(), req, kit::sealed(), kit::close_ms(), lock, sc.ctx());
    kit::give(s);
    sc.next_tx(kit::admin());
    (sc, clock, l)
}

/// The ciphertexts the lock inserts for `[change, fee_note, pad0, pad1]`, which Health OPEN's ext hashes.
fun lock_encs(): vector<vector<u8>> { vector[0x11u8, 0x33, 0x44, 0x55].map!(|b| vector::tabulate!(128, |_| b)) }

fun lock_main(sc: &mut Scenario, clock: &Clock, l: &mut ShieldedLoan<TCOLL, TLOAN>, lock_proof: vector<u8>) {
    let mut s = kit::take(sc);
    let r = kit::reading(lqfx::spot(), lqfx::ema(), lqfx::expo(), clock);
    let (pool_c, m) = kit::coll_side(&mut s);
    let (pads, eph) = (lqfx::lock_main_pads(), lqfx::lock_main_eph());
    liquidation::lock_collateral(
        l, pool_c, m, &r, lock_proof, lqfx::root(), lqfx::n0(), lqfx::n1(), lqfx::lock(), lqfx::lock_main_change(),
        lqfx::lock_main_fee_note(), pads[0], pads[1], eph[0], eph[1], eph[2], lock_encs(), good_ct(kit::key(), 0),
        lqfx::p_claim(), lqfx::open_main_proof(), lqfx::open_main_outs(), lqfx::open_main_delivery(), @0x0, 0,
        sc.ctx(),
    );
    kit::give(s);
}

#[test]
fun lock_collateral_with_real_coll_lock_and_health_open_proofs() {
    let (mut sc, clock, mut l) = lock_world();
    lock_main(&mut sc, &clock, &mut l, lqfx::lock_main_proof());
    assert!(collateral::is_locked(l.coll_for_testing()));
    assert_eq!(collateral::coll_note(l.coll_for_testing()), lqfx::lock());
    sc.next_tx(kit::admin());
    let pool_c = sc.take_shared<Pool<TCOLL>>();
    assert!(pool_c.is_spent(lqfx::n0()) && pool_c.is_spent(lqfx::n1()));
    ts::return_shared(pool_c);
    destroy(l);
    kit::finish(sc, clock);
}

#[test, expected_failure(abort_code = 43_009, location = essey_v3::liquidation)]
fun lock_collateral_a_coll_lock_proof_for_another_fee_config_is_refused() {
    let (mut sc, clock, mut l) = lock_world();
    lock_main(&mut sc, &clock, &mut l, lqfx::lock_other_cfg_proof());
    destroy(l);
    kit::finish(sc, clock);
}

// ==== Health after the lock (kind 20): release, heartbeat, topup, liquidate, default and fault ====

/// `lock_world` locked through the entry with the real proofs, then ACTIVE under the terms every non-OPEN case of
/// `liquidation_fixtures` folds. The lock stands at nonce 1.
fun locked_active(): (Scenario, Clock, ShieldedLoan<TCOLL, TLOAN>) {
    let (mut sc, clock, mut l) = lock_world();
    lock_main(&mut sc, &clock, &mut l, lqfx::lock_main_proof());
    l.set_state(loan::state_bidding());
    l.activate_for_testing(lqfx::terms_commit());
    sc.next_tx(kit::admin());
    (sc, clock, l)
}

fun dummies_spent(sc: &mut Scenario, delivery: vector<u256>): bool {
    sc.next_tx(kit::admin());
    let pool_c = sc.take_shared<Pool<TCOLL>>();
    let spent = pool_c.is_spent(delivery[6]) && pool_c.is_spent(delivery[7]);
    ts::return_shared(pool_c);
    spent
}

#[test]
fun the_liquidation_generators_kit_values_are_the_locked_loans() {
    let (sc, clock, l) = locked_active();
    assert_eq!(object::id_to_address(&l.id()), lqfx::kit_loan());
    assert_eq!(object::id_to_address(&l.pool_c()), lqfx::kit_pool_c());
    assert_eq!(object::id_to_address(&l.market_id()), lqfx::kit_market());
    assert_eq!(vector[lqfx::keeper_ct(), lqfx::keeper_ct_v1()], vector[good_ct(kit::key(), 0), good_ct(kit::key(), 1)]);
    assert_eq!(collateral::nonce(l.coll_for_testing()), 1);
    destroy(l);
    kit::finish(sc, clock);
}

fun release_with(sc: &mut Scenario, l: &mut ShieldedLoan<TCOLL, TLOAN>, proof: vector<u8>) {
    let mut s = kit::take(sc);
    let (pool_c, m) = kit::coll_side(&mut s);
    liquidation::release(l, pool_c, m, proof, lqfx::release_main_outs(), lqfx::release_main_delivery(), lock_encs());
    kit::give(s);
}

#[test]
fun release_returns_the_lock_with_its_real_health_proof() {
    let (mut sc, clock, mut l) = locked_active();
    l.set_repaid(vector[1, 2]);
    release_with(&mut sc, &mut l, lqfx::release_main_proof());
    assert_eq!(l.state(), loan::state_closed());
    assert!(!collateral::is_locked(l.coll_for_testing()));
    assert!(dummies_spent(&mut sc, lqfx::release_main_delivery()));
    destroy(l);
    kit::finish(sc, clock);
}

#[test, expected_failure(abort_code = 43_101, location = essey_v3::health)]
fun release_a_proof_made_at_nonce_0_is_refused_43101() {
    let (mut sc, clock, mut l) = locked_active();
    l.set_repaid(vector[1, 2]);
    release_with(&mut sc, &mut l, lqfx::release_nonce0_proof());
    destroy(l);
    kit::finish(sc, clock);
}

fun heartbeat_with(sc: &mut Scenario, clock: &Clock, l: &mut ShieldedLoan<TCOLL, TLOAN>, proof: vector<u8>) {
    let mut s = kit::take(sc);
    let r = kit::reading(lqfx::spot(), lqfx::ema(), lqfx::expo(), clock);
    assert_eq!(liquidation::heartbeat_floor(&r), lqfx::hb_floor());
    let (pool_c, m) = kit::coll_side(&mut s);
    liquidation::heartbeat(
        l, pool_c, m, &r, clock, lqfx::hb_expiry_s() * 1000, proof, lqfx::hb_main_outs(), lqfx::hb_main_delivery(),
        lock_encs(),
    );
    kit::give(s);
}

#[test]
fun heartbeat_re_locks_with_its_real_health_proof() {
    let (mut sc, clock, mut l) = locked_active();
    heartbeat_with(&mut sc, &clock, &mut l, lqfx::hb_main_proof());
    assert_eq!(collateral::coll_note(l.coll_for_testing()), lqfx::hb_main_outs()[0]);
    assert_eq!(collateral::nonce(l.coll_for_testing()), 2);
    assert!(dummies_spent(&mut sc, lqfx::hb_main_delivery()));
    destroy(l);
    kit::finish(sc, clock);
}

#[test, expected_failure(abort_code = 43_101, location = essey_v3::health)]
fun heartbeat_a_proof_for_another_loan_key_is_refused_43101() {
    let (mut sc, clock, mut l) = locked_active();
    heartbeat_with(&mut sc, &clock, &mut l, lqfx::hb_other_key_proof());
    destroy(l);
    kit::finish(sc, clock);
}

/// The two top-up notes go in after the lock's four leaves, so the pool root is `top_root`.
fun topup_with(sc: &mut Scenario, l: &mut ShieldedLoan<TCOLL, TLOAN>, proof: vector<u8>) {
    insert<TCOLL>(sc, lqfx::top_in_notes());
    let mut s = kit::take(sc);
    let (pool_c, m) = kit::coll_side(&mut s);
    assert_eq!(pool::root(pool_c), lqfx::top_root());
    let (pads, eph) = (lqfx::tlock_main_pads(), lqfx::tlock_main_eph());
    liquidation::topup(
        l, pool_c, m, lqfx::tlock_main_proof(), lqfx::top_root(), lqfx::top_n0(), lqfx::top_n1(), lqfx::add_note(),
        lqfx::tlock_main_change(), lqfx::tlock_main_fee_note(), pads[0], pads[1], eph[0], eph[1], eph[2],
        lqfx::keeper_ct_v1(), proof, lqfx::top_main_outs(), lqfx::top_main_delivery(), lock_encs(),
    );
    kit::give(s);
}

#[test]
fun topup_adds_the_note_with_its_real_coll_lock_and_health_proofs() {
    let (mut sc, clock, mut l) = locked_active();
    topup_with(&mut sc, &mut l, lqfx::top_main_proof());
    assert_eq!(collateral::coll_note(l.coll_for_testing()), lqfx::top_main_outs()[0]);
    assert_eq!(collateral::nonce(l.coll_for_testing()), 2);
    sc.next_tx(kit::admin());
    let pool_c = sc.take_shared<Pool<TCOLL>>();
    assert!(pool_c.is_spent(lqfx::top_n0()) && pool_c.is_spent(lqfx::top_n1()));
    ts::return_shared(pool_c);
    destroy(l);
    kit::finish(sc, clock);
}

#[test, expected_failure(abort_code = 43_101, location = essey_v3::health)]
fun topup_a_health_proof_binding_keeper_ciphertext_v0_is_refused_43101() {
    let (mut sc, clock, mut l) = locked_active();
    topup_with(&mut sc, &mut l, lqfx::top_keeper_v0_proof());
    destroy(l);
    kit::finish(sc, clock);
}

fun liquidate_with(sc: &mut Scenario, clock: &Clock, l: &mut ShieldedLoan<TCOLL, TLOAN>, proof: vector<u8>) {
    let mut s = kit::take(sc);
    let (spot, ema) = (lqfx::liq_spot(), lqfx::liq_ema());
    let r = kit::reading(spot, ema, lqfx::expo(), clock);
    let (pool_c, m) = kit::coll_side(&mut s);
    liquidation::liquidate(
        l, pool_c, m, &r, spot, ema, proof, lqfx::liq_main_outs(), lqfx::liq_main_delivery(), lock_encs(),
    );
    kit::give(s);
}

#[test]
fun liquidate_splits_the_lock_with_its_real_health_proof() {
    let (mut sc, clock, mut l) = locked_active();
    liquidate_with(&mut sc, &clock, &mut l, lqfx::liq_main_proof());
    assert_eq!(l.state(), loan::state_liquidated());
    assert!(dummies_spent(&mut sc, lqfx::liq_main_delivery()));
    destroy(l);
    kit::finish(sc, clock);
}

#[test, expected_failure(abort_code = 43_101, location = essey_v3::health)]
fun liquidate_a_proof_for_another_loan_key_is_refused_43101() {
    let (mut sc, clock, mut l) = locked_active();
    liquidate_with(&mut sc, &clock, &mut l, lqfx::liq_other_key_proof());
    destroy(l);
    kit::finish(sc, clock);
}

/// DEFAULT at `default_s`, maturity plus grace, with the clock on that second and the kit reading.
fun default_with(sc: &mut Scenario, clock: &mut Clock, l: &mut ShieldedLoan<TCOLL, TLOAN>, proof: vector<u8>) {
    clock.set_for_testing(lqfx::default_s() * 1000);
    let mut s = kit::take(sc);
    let (spot, ema) = (lqfx::spot(), lqfx::ema());
    let r = kit::reading(spot, ema, lqfx::expo(), clock);
    let (pool_c, m) = kit::coll_side(&mut s);
    liquidation::claim_default(
        l, pool_c, m, &r, clock, lqfx::default_s(), spot, ema, proof, lqfx::default_main_outs(),
        lqfx::default_main_delivery(), lock_encs(),
    );
    kit::give(s);
}

#[test]
fun claim_default_seizes_the_lock_with_its_real_health_proof() {
    let (mut sc, mut clock, mut l) = locked_active();
    default_with(&mut sc, &mut clock, &mut l, lqfx::default_main_proof());
    assert_eq!(l.state(), loan::state_defaulted());
    assert!(dummies_spent(&mut sc, lqfx::default_main_delivery()));
    destroy(l);
    kit::finish(sc, clock);
}

#[test, expected_failure(abort_code = 43_101, location = essey_v3::health)]
fun claim_default_with_a_liquidate_proof_is_refused_43101() {
    let (mut sc, mut clock, mut l) = locked_active();
    default_with(&mut sc, &mut clock, &mut l, lqfx::liq_main_proof());
    destroy(l);
    kit::finish(sc, clock);
}

/// The retained borrower ciphertext judged against no plaintext faults the loan, then `fault_liquidate` at the
/// liquidation reading.
fun fault_with(sc: &mut Scenario, clock: &Clock, l: &mut ShieldedLoan<TCOLL, TLOAN>, proof: vector<u8>) {
    keeper::ct_fault_plain_for_testing(l, option::none());
    let mut s = kit::take(sc);
    let (spot, ema) = (lqfx::liq_spot(), lqfx::liq_ema());
    let r = kit::reading(spot, ema, lqfx::expo(), clock);
    let (pool_c, m) = kit::coll_side(&mut s);
    liquidation::fault_liquidate(
        l, pool_c, m, &r, spot, ema, proof, lqfx::fault_main_outs(), lqfx::fault_main_delivery(), lock_encs(),
    );
    kit::give(s);
}

#[test]
fun fault_liquidate_seizes_the_whole_lock_with_its_real_health_proof() {
    let (mut sc, clock, mut l) = locked_active();
    fault_with(&mut sc, &clock, &mut l, lqfx::fault_main_proof());
    assert_eq!(l.state(), loan::state_defaulted());
    assert!(dummies_spent(&mut sc, lqfx::fault_main_delivery()));
    destroy(l);
    kit::finish(sc, clock);
}

#[test, expected_failure(abort_code = 43_101, location = essey_v3::health)]
fun fault_liquidate_with_a_liquidate_proof_is_refused_43101() {
    let (mut sc, clock, mut l) = locked_active();
    fault_with(&mut sc, &clock, &mut l, lqfx::liq_main_proof());
    destroy(l);
    kit::finish(sc, clock);
}

// ==== the loan worlds of kinds 13, 14 and 15 ====

/// The kit world with the loan fee config moved to `fee_commit` (version 2), the kit loan opened on `req` and
/// `coll`, its collateral locked under `coll` with keeper ciphertext v0, shared BIDDING, and `leaves` in the loan
/// pool from index 0. The loan's object id depends only on this order, so every world here makes the same one.
fun bidding_on(fee_commit: u256, req: u256, coll: u256, leaves: vector<u256>): (Scenario, Clock, ShieldedLoan<TCOLL, TLOAN>) {
    let (mut sc, clock) = kit::begin();
    update_fee<TLOAN>(&mut sc, &clock, fee_commit);
    let mut s = kit::take(&sc);
    let action = kit::open_action(kit::key(), req, kit::sealed(), kit::close_ms(), kit::market_id(&s), coll);
    let pass = kit::pass(kit::tag(), kit::key(), action);
    let mut l = kit::open_with(&mut s, &clock, pass, kit::key(), req, kit::sealed(), kit::close_ms(), coll, sc.ctx());
    l.lock_collateral(coll, good_ct(kit::key(), 0));
    request::share_request(l);
    kit::give(s);
    sc.next_tx(kit::admin());
    insert<TLOAN>(&mut sc, leaves);
    let l = sc.take_shared<ShieldedLoan<TCOLL, TLOAN>>();
    (sc, clock, l)
}

fun done(sc: Scenario, clock: Clock, l: ShieldedLoan<TCOLL, TLOAN>) {
    ts::return_shared(l);
    kit::finish(sc, clock);
}

fun borrower_pass(l: &ShieldedLoan<TCOLL, TLOAN>, kind: vector<u8>, args: vector<u8>): Membership {
    kit::pass(kit::tag(), kit::key(), loan::action_hash(kit::key(), l.nonce_for_testing(), kind, args))
}

/// `settle` through its unverified twin at the clock, storing `terms`: an ACTIVE loan for repay and refi worlds.
fun activate_on(sc: &mut Scenario, clock: &Clock, l: &mut ShieldedLoan<TCOLL, TLOAN>, terms: u256, p_claim: u64) {
    sc.next_tx(kit::admin());
    let mut pool_l = sc.take_shared_by_id<Pool<TLOAN>>(l.pool_l());
    let m = sc.take_shared<Market<TCOLL, TLOAN>>();
    let r = kit::reading(p_claim, p_claim, 8, clock);
    let root = pool::root(&pool_l);
    let (d, now_s) = (vector[11, 12, 13, 14], clock.timestamp_ms() / 1000);
    let args = settle::settle_args(
        l.id(), l.pool_l(), object::id(&m), &r, &vector[], root, 7_001, 7_002, terms, 7_004, 7_005, 7_006, 7_007,
        &d, 21, 22, 23, p_claim, &good_ct(kit::key(), 1), &kit::encs4(), now_s, &kit::memo(),
    );
    let pass = borrower_pass(l, b"settle", args);
    settle::settle_unverified_for_testing(
        l, &mut pool_l, &m, &r, pass, vector[], root, 7_001, 7_002, terms, 7_004, 7_005, 7_006, 7_007, d, 21, 22, 23,
        p_claim, good_ct(kit::key(), 1), kit::encs4(), now_s, kit::memo(), clock,
    );
    ts::return_shared(pool_l);
    ts::return_shared(m);
}

#[test]
fun the_generators_kit_values_are_the_kits() {
    let (mut sc, mut clock, mut l) = bidding_on(lsfx::fee_commit(), lsfx::req_commit(), lsfx::coll_note(), vector[]);
    let id = object::id_to_address(&l.id());
    let pool_l = object::id_to_address(&l.pool_l());
    assert_eq!(vector[id, pool_l], vector[lsfx::kit_loan(), lsfx::kit_pool_l()]);
    assert_eq!(vector[id, pool_l], vector[rpfx::kit_loan(), rpfx::kit_pool_l()]);
    assert_eq!(vector[id, pool_l], vector[rffx::kit_loan(), rffx::kit_pool_l()]);
    assert_eq!(vector[l.close_ms(), l.settle_by_ms()], vector[lsfx::now_ms(), lsfx::last_now_ms()]);
    assert_eq!(l.cfg_version(), lsfx::cfg_version());
    let v = vector::tabulate!(3, |i| blake2b256(&good_ct(kit::key(), i)));
    assert_eq!(vector[v[1], v[0]], vector[lsfx::keeper_new_hash(), lsfx::keeper_old_hash()]);
    assert_eq!(vector[v[2], v[1]], vector[rffx::keeper_new_hash(), rffx::keeper_old_hash()]);
    clock.set_for_testing(kit::close_ms());
    activate_on(&mut sc, &clock, &mut l, rffx::terms_old(), rffx::p_claim());
    kit::refi(&mut sc, &clock, &mut l, rffx::req_commit());
    assert_eq!(vector[l.close_ms(), l.settle_by_ms()], vector[rffx::now_ms(), rffx::last_now_ms()]);
    done(sc, clock, l);
}

// ==== settle, kind 13 ====

public struct Settle has copy, drop {
    proof: vector<u8>,
    n_lock: u256,
    n_dummy: u256,
    terms: u256,
    principal_note: u256,
    fee_note: u256,
    pads: vector<u256>,
    d: vector<u256>,
    eph: vector<u256>,
    keeper_ct: vector<u8>,
    now_ms: u64,
}

fun settle_main(): Settle {
    Settle {
        proof: lsfx::main_proof(), n_lock: lsfx::main_n_lock(), n_dummy: lsfx::main_n_dummy(),
        terms: lsfx::main_terms_commit(), principal_note: lsfx::main_principal_note(), fee_note: lsfx::main_fee_note(),
        pads: vector[lsfx::main_pad0(), lsfx::main_pad1()], d: lsfx::main_d(), eph: lsfx::main_eph(),
        keeper_ct: good_ct(kit::key(), 1), now_ms: lsfx::now_ms(),
    }
}

fun settle_last(): Settle {
    Settle {
        proof: lsfx::last_proof(), n_lock: lsfx::last_n_lock(), n_dummy: lsfx::last_n_dummy(),
        terms: lsfx::last_terms_commit(), principal_note: lsfx::last_principal_note(), fee_note: lsfx::last_fee_note(),
        pads: vector[lsfx::last_pad0(), lsfx::last_pad1()], d: lsfx::last_d(), eph: lsfx::last_eph(),
        keeper_ct: good_ct(kit::key(), 1), now_ms: lsfx::last_now_ms(),
    }
}

/// The fixture request BIDDING with both offer locks in the loan pool, the clock at `c.now_ms`, then `settle`.
fun settle_real(c: Settle): (Scenario, Clock, ShieldedLoan<TCOLL, TLOAN>) {
    let (mut sc, mut clock, mut l) = bidding_on(
        lsfx::fee_commit(), lsfx::req_commit(), lsfx::coll_note(), lsfx::tree_leaves(),
    );
    clock.set_for_testing(c.now_ms);
    sc.next_tx(kit::admin());
    let mut pool_l = sc.take_shared_by_id<Pool<TLOAN>>(l.pool_l());
    let m = sc.take_shared<Market<TCOLL, TLOAN>>();
    let p_claim = lsfx::p_claim();
    let r = kit::reading(p_claim, p_claim, lsfx::expo(), &clock);
    let (encs, now_s, root) = (fixture_encs(0), c.now_ms / 1000, lsfx::root());
    let args = settle::settle_args(
        l.id(), l.pool_l(), object::id(&m), &r, &c.proof, root, c.n_lock, c.n_dummy, c.terms, c.principal_note,
        c.fee_note, c.pads[0], c.pads[1], &c.d, c.eph[0], c.eph[1], c.eph[2], p_claim, &c.keeper_ct, &encs, now_s,
        &kit::memo(),
    );
    let pass = borrower_pass(&l, b"settle", args);
    settle::settle(
        &mut l, &mut pool_l, &m, &r, pass, c.proof, root, c.n_lock, c.n_dummy, c.terms, c.principal_note, c.fee_note,
        c.pads[0], c.pads[1], c.d, c.eph[0], c.eph[1], c.eph[2], p_claim, c.keeper_ct, encs, now_s, kit::memo(),
        &clock,
    );
    assert!(pool_l.is_spent(c.n_lock) && pool_l.is_spent(c.n_dummy));
    ts::return_shared(pool_l);
    ts::return_shared(m);
    (sc, clock, l)
}

#[test]
fun settle_on_an_offer_lock_in_the_pool_tree_with_its_real_proof() {
    let (sc, clock, l) = settle_real(settle_main());
    assert_eq!(l.state(), loan::state_active());
    assert_eq!(l.terms_commit(), lsfx::main_terms_commit());
    done(sc, clock, l);
}

#[test]
fun settle_at_the_last_ms_of_the_window_with_its_real_proof() {
    let (sc, clock, l) = settle_real(settle_last());
    assert_eq!(l.state(), loan::state_active());
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_010, location = essey_v3::settle)]
fun settle_the_other_offers_proof_on_the_main_lock_is_refused_42010() {
    let mut c = settle_main();
    c.proof = lsfx::other_lock_proof();
    let (sc, clock, l) = settle_real(c);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_010, location = essey_v3::settle)]
fun settle_the_main_proof_with_keeper_ciphertext_v0_is_refused_42010() {
    let mut c = settle_main();
    c.keeper_ct = good_ct(kit::key(), 0);
    let (sc, clock, l) = settle_real(c);
    done(sc, clock, l);
}

// ==== repay, kind 14 ====

/// An ACTIVE loan on the repay fixture's fee commit and terms, with the two input notes first in the loan pool.
fun repay_world(): (Scenario, Clock, ShieldedLoan<TCOLL, TLOAN>) {
    let (mut sc, mut clock, mut l) = bidding_on(rpfx::fee_commit(), kit::req(), kit::coll_commit(), rpfx::in_notes());
    clock.set_for_testing(kit::close_ms());
    activate_on(&mut sc, &clock, &mut l, rpfx::terms_commit(), PX);
    sc.next_tx(kit::admin());
    (sc, clock, l)
}

/// The four ciphertexts `loan_repay/gen-move-fixtures.mjs` KIT.encs hashes: 0x11, 0x11, 0x33, 0x11.
fun repay_encs(): vector<vector<u8>> {
    vector[0x11u8, 0x11, 0x33, 0x11].map!(|b| vector::tabulate!(128, |_| b))
}

fun repay_main(sc: &mut Scenario, l: &mut ShieldedLoan<TCOLL, TLOAN>, proof: vector<u8>) {
    let mut pool_l = sc.take_shared_by_id<Pool<TLOAN>>(l.pool_l());
    let (eph_l, eph) = (rpfx::main_eph_l(), rpfx::main_eph());
    repay::repay(
        l, &mut pool_l, proof, rpfx::root(), rpfx::n0(), rpfx::n1(), rpfx::main_lender_note(), rpfx::main_change(),
        rpfx::main_fee_note(), rpfx::main_pad(), eph_l, eph[0], eph[1], eph[2], @0x0, 0, repay_encs(), sc.ctx(),
    );
    assert!(pool_l.is_spent(rpfx::n0()) && pool_l.is_spent(rpfx::n1()));
    ts::return_shared(pool_l);
}

#[test]
fun repay_pays_the_lender_with_its_real_proof() {
    let (mut sc, clock, mut l) = repay_world();
    repay_main(&mut sc, &mut l, rpfx::main_proof());
    assert_eq!(l.state(), loan::state_repaid());
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_010, location = essey_v3::repay)]
fun repay_a_proof_for_round_1_is_refused_in_round_0_42010() {
    let (mut sc, clock, mut l) = repay_world();
    repay_main(&mut sc, &mut l, rpfx::round1_proof());
    done(sc, clock, l);
}

// ==== settle_refi, kind 15 ====

public struct Refi has copy, drop {
    proof: vector<u8>,
    n_lock: u256,
    n_dummy: u256,
    terms: u256,
    borrower_note: u256,
    fee_note: u256,
    payoff_note: u256,
    pad: u256,
    d: vector<u256>,
    eph: vector<u256>,
    eph_p: vector<u256>,
}

fun refi_main(): Refi {
    Refi {
        proof: rffx::main_proof(), n_lock: rffx::main_n_lock(), n_dummy: rffx::main_n_dummy(),
        terms: rffx::main_terms_commit(), borrower_note: rffx::main_borrower_note(), fee_note: rffx::main_fee_note(),
        payoff_note: rffx::main_payoff_note(), pad: rffx::main_pad(), d: rffx::main_d(), eph: rffx::main_eph(),
        eph_p: rffx::main_eph_p(),
    }
}

/// ACTIVE on the old terms with the round-1 offer locks in the loan pool, then a refi round on the fixture
/// request, the clock at the round's close, then `settle_refi`.
fun refi_real(c: Refi): (Scenario, Clock, ShieldedLoan<TCOLL, TLOAN>) {
    let (mut sc, mut clock, mut l) = bidding_on(
        rffx::fee_commit(), kit::req(), rffx::coll_note(), rffx::tree_leaves(),
    );
    clock.set_for_testing(kit::close_ms());
    activate_on(&mut sc, &clock, &mut l, rffx::terms_old(), rffx::p_claim());
    kit::refi(&mut sc, &clock, &mut l, rffx::req_commit());
    clock.set_for_testing(rffx::now_ms());
    sc.next_tx(kit::admin());
    let mut pool_l = sc.take_shared_by_id<Pool<TLOAN>>(l.pool_l());
    let m = sc.take_shared<Market<TCOLL, TLOAN>>();
    let p_claim = rffx::p_claim();
    let r = kit::reading(p_claim, p_claim, rffx::expo(), &clock);
    let (encs, keeper_ct, now_s, root) = (fixture_encs(0), good_ct(kit::key(), 2), rffx::now_ms() / 1000, rffx::root());
    let args = refi::settle_refi_args(
        l.id(), l.pool_l(), object::id(&m), &r, &c.proof, root, c.n_lock, c.n_dummy, c.terms, c.borrower_note,
        c.fee_note, &c.d, c.eph[0], c.eph[1], c.eph[2], c.payoff_note, c.pad, &c.eph_p, p_claim, &keeper_ct, &encs,
        now_s, &kit::memo(),
    );
    let pass = borrower_pass(&l, b"settle_refi", args);
    refi::settle_refi(
        &mut l, &mut pool_l, &m, &r, pass, c.proof, root, c.n_lock, c.n_dummy, c.terms, c.borrower_note, c.fee_note,
        c.d, c.eph[0], c.eph[1], c.eph[2], c.payoff_note, c.pad, c.eph_p, p_claim, keeper_ct, encs, now_s,
        kit::memo(), &clock,
    );
    assert!(pool_l.is_spent(c.n_lock) && pool_l.is_spent(c.n_dummy));
    ts::return_shared(pool_l);
    ts::return_shared(m);
    (sc, clock, l)
}

#[test]
fun settle_refi_on_a_round_1_offer_lock_with_its_real_proof() {
    let (sc, clock, l) = refi_real(refi_main());
    assert_eq!(l.state(), loan::state_active());
    assert_eq!(l.terms_commit(), rffx::main_terms_commit());
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_010, location = essey_v3::refi)]
fun settle_refi_the_other_offers_proof_on_the_main_lock_is_refused_42010() {
    let mut c = refi_main();
    c.proof = rffx::other_lock_proof();
    let (sc, clock, l) = refi_real(c);
    done(sc, clock, l);
}
