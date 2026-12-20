/// D16 probes for V-ADV-01 and V-ADV-04 at the pool, stub off, the real JS4 dev key pinned.
/// Every refusal is paired with the same call verifying, so "refused" is not "nothing verifies".
#[test_only]
module essey_v4_pool::d16_adv_tests;

use essey_v3_config::fee_config::{Self, FeeAdminCap, FeeConfig};
use essey_v4_pool::harness;
use essey_v4_pool::js4_fixtures as fx;
use essey_v4_pool::pool::{Self, FaucetCap, Pool, PoolAdminCap};
use essey_v4_pool::pool_vk::{Self, VerifyingKey};
use std::unit_test::assert_eq;
use sui::clock::Clock;
use sui::coin::{Self, Coin};
use sui::sui::SUI;
use sui::test_scenario::{Self as ts, Scenario};

const SUBMITTER: address = @0x5B;
const FUNDED: u64 = 1_000_000;
const OTHER_COMMIT: u256 = 777;

fun stub_deposit(pool: &mut Pool<SUI>, cfg: &FeeConfig<SUI>, clock: &Clock, sc: &mut Scenario, value: u64, a: u256, b: u256) {
    pool::allow_amount_for_testing(pool, value);
    pool::deposit<SUI>(
        pool, cfg, coin::mint_for_testing<SUI>(value, sc.ctx()), vector[1], a, b,
        1, 2, 3, fx::fee_commit(), harness::enc(), harness::enc(), clock, sc.ctx(),
    );
}

/// The two fixture notes at leaves 0 and 1, then the real key pinned and the stub off.
fun funded(sc: &mut Scenario, clock: &Clock): (Pool<SUI>, FeeConfig<SUI>, PoolAdminCap, FaucetCap) {
    sc.next_tx(harness::admin());
    let fee_cap = ts::take_from_address<FeeAdminCap>(sc, harness::admin());
    fee_config::create<SUI>(&fee_cap, fx::fee_commit(), sc.ctx());
    ts::return_to_address(harness::admin(), fee_cap);
    sc.next_tx(harness::admin());
    let cfg = sc.take_shared<FeeConfig<SUI>>();
    let admin = ts::take_from_address<PoolAdminCap>(sc, harness::admin());
    pool::new_for_testing<SUI>(&admin, &cfg, 0, 9, sc.ctx());
    ts::return_shared(cfg);
    ts::return_to_address(harness::admin(), admin);

    let (mut pool, cfg, admin, faucet) = harness::open(sc);
    harness::stub(&mut pool);
    let notes = fx::in_notes();
    stub_deposit(&mut pool, &cfg, clock, sc, FUNDED, notes[0], notes[1]);
    pool::disable_stub_for_testing(&mut pool);
    assert_eq!(pool.root(), fx::root());
    let vk_id = pool::issue_vk(&admin, pool_vk::kind_js4(), fx::vk(), sc.ctx());
    harness::shut(pool, cfg, admin, faucet);
    sc.next_tx(harness::admin());
    let vk = ts::take_shared_by_id<VerifyingKey>(sc, vk_id);
    let (mut pool, cfg, admin, faucet) = harness::open_as(sc, SUBMITTER);
    pool::pin_vk(&admin, &mut pool, &vk);
    ts::return_shared(vk);
    (pool, cfg, admin, faucet)
}

/// The honest self-submitted withdraw of the fixture, with the parts an attacker can swap.
fun withdraw(
    pool: &mut Pool<SUI>,
    cfg: &FeeConfig<SUI>,
    clock: &Clock,
    sc: &mut Scenario,
    proof: vector<u8>,
    n1: u256,
    fee_commit: u256,
) {
    pool::allow_amount_for_testing(pool, fx::amount());
    pool::withdraw<SUI>(
        pool, cfg, proof, fx::root(), fx::n0(), n1, fx::fee0_outs(), fx::eph_x(), fx::eph_y(),
        fx::fee_ct(), fee_commit, fx::amount(), harness::fresh(), @0x0, 0, harness::encs(4), clock, sc.ctx(),
    );
}

fun honest(pool: &mut Pool<SUI>, cfg: &FeeConfig<SUI>, clock: &Clock, sc: &mut Scenario) {
    withdraw(pool, cfg, clock, sc, fx::fee0_proof(), fx::n1(), fx::fee_commit());
}

/// More stubbed deposits move the root `rounds` times; the real key is checking again afterwards.
fun age_the_root(pool: &mut Pool<SUI>, cfg: &FeeConfig<SUI>, clock: &Clock, sc: &mut Scenario, rounds: u64) {
    harness::stub(pool);
    let mut i = 0u64;
    while (i < rounds) {
        stub_deposit(pool, cfg, clock, sc, 10, (i as u256) + 100, (i as u256) + 200);
        i = i + 1;
    };
    pool::disable_stub_for_testing(pool);
}

fun flipped(proof: vector<u8>, at: u64): vector<u8> {
    let mut out = proof;
    *&mut out[at] = out[at] ^ 1;
    out
}

fun zeros(n: u64): vector<u8> {
    let mut out = vector[];
    n.do!(|_| out.push_back(0));
    out
}

/// One refused attempt with a made-up proof. The caller's `expected_failure` names the abort.
fun forged(proof: vector<u8>) {
    let (mut sc, clock) = harness::start();
    let (mut pool, cfg, admin, faucet) = funded(&mut sc, &clock);
    withdraw(&mut pool, &cfg, &clock, &mut sc, proof, fx::n1(), fx::fee_commit());
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

fun update_fee(sc: &mut Scenario, cfg: &mut FeeConfig<SUI>, clock: &Clock) {
    let fee_cap = ts::take_from_address<FeeAdminCap>(sc, harness::admin());
    fee_config::update(&fee_cap, cfg, OTHER_COMMIT, harness::hour(), clock);
    ts::return_to_address(harness::admin(), fee_cap);
}

#[test, expected_failure(abort_code = 41_004, location = essey_v4_pool::pool)]
fun adv01_replay_of_a_real_proof_aborts_41004() {
    let (mut sc, clock) = harness::start();
    let (mut pool, cfg, admin, faucet) = funded(&mut sc, &clock);
    honest(&mut pool, &cfg, &clock, &mut sc);
    assert_eq!(pool.balance(), FUNDED - fx::amount());
    honest(&mut pool, &cfg, &clock, &mut sc);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test]
fun adv01_a_real_proof_still_verifies_while_its_root_is_in_the_ring() {
    let (mut sc, clock) = harness::start();
    let (mut pool, cfg, admin, faucet) = funded(&mut sc, &clock);
    age_the_root(&mut pool, &cfg, &clock, &mut sc, 29);
    assert!(pool.root() != fx::root());
    honest(&mut pool, &cfg, &clock, &mut sc);
    assert!(pool.is_spent(fx::n0()) && pool.is_spent(fx::n1()));
    harness::shut(pool, cfg, admin, faucet);
    sc.next_tx(harness::fresh());
    assert_eq!(harness::burn(sc.take_from_sender<Coin<SUI>>()), fx::amount());
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_002, location = essey_v4_pool::pool)]
fun adv01_a_real_proof_for_a_root_the_ring_forgot_aborts_41002() {
    let (mut sc, clock) = harness::start();
    let (mut pool, cfg, admin, faucet) = funded(&mut sc, &clock);
    age_the_root(&mut pool, &cfg, &clock, &mut sc, 30);
    honest(&mut pool, &cfg, &clock, &mut sc);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_003, location = essey_v4_pool::pool)]
fun adv01_one_nullifier_named_twice_aborts_41003() {
    let (mut sc, clock) = harness::start();
    let (mut pool, cfg, admin, faucet) = funded(&mut sc, &clock);
    withdraw(&mut pool, &cfg, &clock, &mut sc, fx::fee0_proof(), fx::n0(), fx::fee_commit());
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun adv01_forged_proof_one_bit_off_in_a_aborts_41005() { forged(flipped(fx::fee0_proof(), 0)) }

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun adv01_forged_proof_one_bit_off_in_b_aborts_41005() { forged(flipped(fx::fee0_proof(), 40)) }

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun adv01_forged_proof_one_bit_off_in_c_aborts_41005() { forged(flipped(fx::fee0_proof(), 100)) }

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun adv01_forged_proof_of_zeros_aborts_41005() { forged(zeros(128)) }

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun adv01_forged_proof_cut_short_aborts_41005() { forged(zeros(127)) }

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun adv01_forged_proof_left_empty_aborts_41005() { forged(vector[]) }

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun adv01_a_real_proof_of_another_statement_aborts_41005() { forged(fx::fee7_proof()) }

#[test]
fun adv04_the_proved_fee_commit_verifies_inside_the_grace_window() {
    let (mut sc, clock) = harness::start();
    let (mut pool, mut cfg, admin, faucet) = funded(&mut sc, &clock);
    update_fee(&mut sc, &mut cfg, &clock);
    assert!(fee_config::acceptable(&cfg, fx::fee_commit(), &clock));
    honest(&mut pool, &cfg, &clock, &mut sc);
    assert_eq!(pool.balance(), FUNDED - fx::amount());
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

/// Both commits are acceptable here, so 41_006 cannot be what stops the swap: only the proof can.
#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun adv04_fee_commit_swapped_for_the_other_accepted_commit_aborts_41005() {
    let (mut sc, clock) = harness::start();
    let (mut pool, mut cfg, admin, faucet) = funded(&mut sc, &clock);
    update_fee(&mut sc, &mut cfg, &clock);
    assert!(fee_config::acceptable(&cfg, OTHER_COMMIT, &clock));
    withdraw(&mut pool, &cfg, &clock, &mut sc, fx::fee0_proof(), fx::n1(), OTHER_COMMIT);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}
