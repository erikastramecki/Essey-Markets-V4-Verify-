#[test_only]
/// A-D7 `seal_approve_request` with the Z1 proof of funds (freeze D24, PRV-22 a): any member reads a BIDDING loan's
/// `req_sealed` with a pass over `seal_listing` of the loan's scope and a funds proof over the loan pool's root,
/// the fee commit the loan stored and the funds bind of this pass and nonce. Most tests answer the funds check
/// with the seam's `funds_ok`; the `funds_proof_*` tests run the real kind-31 check on `funds_read_fixtures`.
module essey_v3::request_seal_tests;

use essey_v3::entry_kit as kit;
use essey_v3::funds_read_fixtures as ffx;
use essey_v3::loan::{Self, ShieldedLoan};
use essey_v3::rows;
use essey_v3::seal_policy;
use essey_v3::tcoll::TCOLL;
use essey_v3::tloan::TLOAN;
use essey_v3_config::fee_config::FeeConfig;
use privacy_v3::membership::{Self, Membership};
use privacy_v3::pool::{Self, Pool, PoolAdminCap};
use std::unit_test::assert_eq;
use sui::bcs;
use sui::clock::Clock;
use sui::hash::blake2b256;
use sui::test_scenario::{Self as ts, Scenario};

const VIEWER: address = @0xB0B;
const OTHER_KEY: u256 = 424242;
const NONCE: u256 = 7;

fun bidding(): (Scenario, Clock, ShieldedLoan<TCOLL, TLOAN>) {
    let (mut sc, clock) = kit::begin();
    let l = kit::bidding(&mut sc, &clock, kit::key());
    sc.next_tx(VIEWER);
    (sc, clock, l)
}

fun done(sc: Scenario, clock: Clock, l: ShieldedLoan<TCOLL, TLOAN>) {
    ts::return_shared(l);
    kit::finish(sc, clock);
}

fun member_pass(key: u256, viewer: address): Membership {
    let seal = membership::seal_listing(loan::id_of_key(key), viewer);
    membership::mint_seal_for_testing(kit::tag(), seal, membership::role_member())
}

/// The policy run against the loan's own pool at its current root (or `root` when not 0).
fun read(sc: &mut Scenario, l: &ShieldedLoan<TCOLL, TLOAN>, id: vector<u8>, nonce: u256, pass: Membership, root: u256, funds_ok: bool): vector<u8> {
    let pool_l = sc.take_shared_by_id<Pool<TLOAN>>(l.pool_l());
    let r = if (root == 0) pool::root(&pool_l) else root;
    let seen = seal_policy::seal_approve_request_with_pass_for_testing(id, l, &pool_l, nonce, pass, r, funds_ok, sc.ctx());
    ts::return_shared(pool_l);
    seen
}

fun read_ok(sc: &mut Scenario, l: &ShieldedLoan<TCOLL, TLOAN>): vector<u8> {
    read(sc, l, loan::request_key_id(kit::key()), NONCE, member_pass(kit::key(), VIEWER), 0, true)
}

#[test]
fun the_request_key_id_is_the_a_spec_form() {
    let mut b = b"ess3/req";
    b.append(bcs::to_bytes(&kit::key()));
    b.append(b"req");
    assert_eq!(loan::request_key_id(kit::key()), blake2b256(&b));
    assert!(loan::request_key_id(kit::key()) != loan::request_key_id(OTHER_KEY));
}

#[test]
fun a_member_with_funds_reads_a_bidding_request() {
    let (mut sc, clock, l) = bidding();
    read_ok(&mut sc, &l);
    done(sc, clock, l);
}

/// Freeze §3.9 order: `root, fee_commit, bindLo, bindHi`, the fee commit the loan stored at open, the bind of the
/// pass's Seal context and nonce.
#[test]
fun the_funds_publics_are_root_the_stored_fee_commit_and_the_bind_of_this_read() {
    let (mut sc, clock, l) = bidding();
    let pool_l = sc.take_shared_by_id<Pool<TLOAN>>(l.pool_l());
    let root = pool::root(&pool_l);
    ts::return_shared(pool_l);
    sc.next_tx(VIEWER);
    let seen = read_ok(&mut sc, &l);
    let seal = membership::seal_listing(loan::id_of_key(kit::key()), VIEWER);
    let (lo, hi) = membership::funds_bind(&seal, NONCE);
    assert_eq!(seen, rows::public_inputs_bytes(vector[root, kit::fee_commit(), lo, hi]));
    assert_eq!(l.fee_commit(), kit::fee_commit());
    let (lo2, hi2) = membership::funds_bind(&seal, NONCE + 1);
    assert!(lo2 != lo || hi2 != hi);
    done(sc, clock, l);
}

/// The stored commit, not the live config: a fee config update after open does not move the floor.
#[test]
fun a_fee_config_update_after_open_leaves_the_funds_commit_the_stored_one() {
    let (mut sc, clock, l) = bidding();
    sc.next_tx(kit::admin());
    let cap = sc.take_from_sender<essey_v3_config::fee_config::FeeAdminCap>();
    let mut cfg = sc.take_shared<FeeConfig<TLOAN>>();
    essey_v3_config::fee_config::update(&cap, &mut cfg, 999, 0, &clock);
    ts::return_shared(cfg);
    sc.return_to_sender(cap);
    sc.next_tx(VIEWER);
    let seen = read_ok(&mut sc, &l);
    let mut b = bcs::new(seen);
    b.peel_u256();
    assert_eq!(b.peel_u256(), kit::fee_commit());
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_019, location = essey_v3::seal_policy)]
fun a_failed_funds_proof_is_refused() {
    let (mut sc, clock, l) = bidding();
    read(&mut sc, &l, loan::request_key_id(kit::key()), NONCE, member_pass(kit::key(), VIEWER), 0, false);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_019, location = essey_v3::seal_policy)]
fun a_root_the_loan_pool_never_had_is_refused() {
    let (mut sc, clock, l) = bidding();
    read(&mut sc, &l, loan::request_key_id(kit::key()), NONCE, member_pass(kit::key(), VIEWER), 12_345, true);
    done(sc, clock, l);
}

/// A note of the collateral coin does not fund a read: the pool must be the loan's.
#[test, expected_failure(abort_code = 42_019, location = essey_v3::seal_policy)]
fun another_pool_of_the_loan_coin_is_refused() {
    let (mut sc, _clock, l) = bidding();
    sc.next_tx(kit::admin());
    let cap = sc.take_from_sender<PoolAdminCap>();
    let cfg = sc.take_shared<FeeConfig<TLOAN>>();
    pool::new_for_testing<TLOAN>(&cap, &cfg, 0, 9, sc.ctx());
    ts::return_shared(cfg);
    sc.return_to_sender(cap);
    sc.next_tx(VIEWER);
    let other = sc.take_shared<Pool<TLOAN>>();
    assert!(object::id(&other) != l.pool_l());
    let root = pool::root(&other);
    seal_policy::seal_approve_request_with_pass_for_testing(
        loan::request_key_id(kit::key()), &l, &other, NONCE, member_pass(kit::key(), VIEWER), root, true, sc.ctx(),
    );
    abort
}

#[test, expected_failure(abort_code = 42_019, location = essey_v3::seal_policy)]
fun another_key_id_is_refused() {
    let (mut sc, clock, l) = bidding();
    read(&mut sc, &l, loan::request_key_id(OTHER_KEY), NONCE, member_pass(kit::key(), VIEWER), 0, true);
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_019, location = essey_v3::seal_policy)]
fun nonce_zero_is_refused() {
    let (mut sc, clock, l) = bidding();
    read(&mut sc, &l, loan::request_key_id(kit::key()), 0, member_pass(kit::key(), VIEWER), 0, true);
    done(sc, clock, l);
}

#[test, expected_failure]
fun a_pass_for_another_loan_is_refused() {
    let (mut sc, clock, l) = bidding();
    read(&mut sc, &l, loan::request_key_id(kit::key()), NONCE, member_pass(OTHER_KEY, VIEWER), 0, true);
    done(sc, clock, l);
}

#[test]
fun a_member_reads_a_refi_round_request() {
    let (mut sc, clock, mut l) = bidding();
    l.activate_for_testing(31);
    kit::refi(&mut sc, &clock, &mut l, kit::req());
    sc.next_tx(VIEWER);
    read_ok(&mut sc, &l);
    done(sc, clock, l);
}

/// A BIDDING loan opened after its fee config moved to the fixture's flat F commit, with the fixture leaves in its
/// pool, so the loan stores the commit and the pool knows the root `funds_read_fixtures` proved against.
fun funded_bidding(): (Scenario, Clock, ShieldedLoan<TCOLL, TLOAN>) {
    let (sc, clock, l, _) = funded_bidding_and_prior_root();
    (sc, clock, l)
}

fun funded_bidding_and_prior_root(): (Scenario, Clock, ShieldedLoan<TCOLL, TLOAN>, u256) {
    let (mut sc, clock) = kit::begin();
    let cap = sc.take_from_sender<essey_v3_config::fee_config::FeeAdminCap>();
    let mut cfg = sc.take_shared<FeeConfig<TLOAN>>();
    essey_v3_config::fee_config::update(&cap, &mut cfg, ffx::main_fee_commit(), 0, &clock);
    ts::return_shared(cfg);
    sc.return_to_sender(cap);
    sc.next_tx(kit::admin());
    let l = kit::bidding(&mut sc, &clock, kit::key());
    let mut pool_l = sc.take_shared_by_id<Pool<TLOAN>>(l.pool_l());
    let prior = pool::root(&pool_l);
    let leaves = ffx::main_leaves();
    pool::insert_into_tree_0_for_testing(&mut pool_l, leaves[0], leaves[1]);
    assert_eq!(pool::root(&pool_l), ffx::main_root());
    assert!(pool::is_known_root(&pool_l, prior));
    ts::return_shared(pool_l);
    sc.next_tx(VIEWER);
    (sc, clock, l, prior)
}

fun read_funded(sc: &mut Scenario, l: &ShieldedLoan<TCOLL, TLOAN>, root: u256, funds_proof: vector<u8>) {
    let pool_l = sc.take_shared_by_id<Pool<TLOAN>>(l.pool_l());
    seal_policy::seal_approve_request_with_pass_and_funds_for_testing(
        loan::request_key_id(kit::key()), l, &pool_l, ffx::nonce(), member_pass(kit::key(), VIEWER), root,
        funds_proof, sc.ctx(),
    );
    ts::return_shared(pool_l);
}

#[test]
fun funds_proof_a_member_with_a_real_funds_proof_reads_the_request() {
    assert_eq!(object::id_from_address(ffx::kit_room()), loan::id_of_key(kit::key()));
    assert_eq!(ffx::kit_viewer(), VIEWER);
    assert_eq!(ffx::nonce(), NONCE);
    let (mut sc, clock, l) = funded_bidding();
    assert_eq!(l.fee_commit(), ffx::main_fee_commit());
    read_funded(&mut sc, &l, ffx::main_root(), ffx::main_proof());
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_019, location = essey_v3::seal_policy)]
fun funds_proof_made_for_another_nonce_is_refused() {
    let (mut sc, clock, l) = funded_bidding();
    read_funded(&mut sc, &l, ffx::main_root(), ffx::other_nonce_proof());
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_019, location = essey_v3::seal_policy)]
fun funds_proof_against_another_known_root_is_refused() {
    let (mut sc, clock, l, prior) = funded_bidding_and_prior_root();
    read_funded(&mut sc, &l, prior, ffx::main_proof());
    done(sc, clock, l);
}

#[test, expected_failure(abort_code = 42_019, location = essey_v3::seal_policy)]
fun an_active_loan_request_is_refused() {
    let (mut sc, clock, mut l) = bidding();
    l.activate_for_testing(31);
    read_ok(&mut sc, &l);
    done(sc, clock, l);
}
