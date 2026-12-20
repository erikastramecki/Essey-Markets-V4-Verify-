/// V-ADV-04 with the stub off. The pinned kind-10 key is the Echo5 dev key in `ext_fixtures`,
/// so `sui::groth16` really checks the five public inputs `pool::joinsplit` derives.
/// Each proof was made for one `(recipient, relayer, fee)`; any other value moves `hCtx`.
#[test_only]
module essey_v4_pool::ext_proof_tests;

use essey_v3_config::fee_config::FeeConfig;
use essey_v4_pool::ext_fixtures as fx;
use essey_v4_pool::harness;
use essey_v4_pool::pool::{Self, FaucetCap, Pool, PoolAdminCap};
use essey_v4_pool::pool_vk::{Self, VerifyingKey};
use std::unit_test::assert_eq;
use sui::clock::Clock;
use sui::coin::Coin;
use sui::sui::SUI;
use sui::test_scenario::{Self as ts, Scenario};

const ABOVE_R: address = @0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff;
const SUBMITTER: address = @0x5B;

/// 1_000 deposited under the stub, then the stub is switched off and the Echo5 key pinned.
fun funded(sc: &mut Scenario, clock: &Clock): (Pool<SUI>, FeeConfig<SUI>, PoolAdminCap, FaucetCap) {
    harness::boot(sc);
    let (mut pool, cfg, admin, faucet) = harness::open(sc);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, clock, sc.ctx(), 1_000, 2, 3);
    pool::disable_stub_for_testing(&mut pool);
    let vk_id = pool::issue_vk(&admin, pool_vk::kind_js4(), fx::vk_echo5(), sc.ctx());
    harness::shut(pool, cfg, admin, faucet);
    sc.next_tx(harness::admin());
    let vk = ts::take_shared_by_id<VerifyingKey>(sc, vk_id);
    let (mut pool, cfg, admin, faucet) = harness::open_as(sc, SUBMITTER);
    pool::pin_vk(&admin, &mut pool, &vk);
    ts::return_shared(vk);
    (pool, cfg, admin, faucet)
}

fun withdraw(
    sc: &mut Scenario,
    clock: &Clock,
    proof: vector<u8>,
    recipient: address,
    relayer: address,
    relayer_fee: u64,
) {
    let (mut pool, cfg, admin, faucet) = funded(sc, clock);
    let root = pool.root();
    pool::allow_amount_for_testing(&mut pool, 400);
    pool::withdraw<SUI>(
        &mut pool, &cfg, proof, root, 20, 21, vector[4, 5, 6, 7], 1, 2, 3, harness::zero_commit(),
        400, recipient, relayer, relayer_fee, harness::encs(4), clock, sc.ctx(),
    );
    assert_eq!(pool.balance(), 600);
    harness::shut(pool, cfg, admin, faucet);
}

fun transfer(sc: &mut Scenario, clock: &Clock, relayer: address) {
    let (mut pool, cfg, admin, faucet) = funded(sc, clock);
    let root = pool.root();
    pool::transfer<SUI>(
        &mut pool, &cfg, fx::proof_transfer(), root, 10, 11, vector[4, 5, 6, 7], 1, 2, 3,
        harness::zero_commit(), relayer, 0, harness::encs(4), clock, sc.ctx(),
    );
    harness::shut(pool, cfg, admin, faucet);
}

#[test]
fun withdraw_with_the_bound_recipient_and_relayer_verifies() {
    let (mut sc, clock) = harness::start();
    withdraw(&mut sc, &clock, fx::proof_withdraw(), harness::fresh(), harness::relayer(), 0);
    sc.next_tx(harness::fresh());
    assert_eq!(harness::burn(sc.take_from_sender<Coin<SUI>>()), 400);
    assert!(!ts::has_most_recent_for_address<Coin<SUI>>(SUBMITTER));
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun withdraw_changed_recipient_aborts_41005() {
    let (mut sc, clock) = harness::start();
    withdraw(&mut sc, &clock, fx::proof_withdraw(), SUBMITTER, harness::relayer(), 0);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun withdraw_changed_relayer_aborts_41005() {
    let (mut sc, clock) = harness::start();
    withdraw(&mut sc, &clock, fx::proof_withdraw(), harness::fresh(), SUBMITTER, 0);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun withdraw_relayer_cleared_to_zero_aborts_41005() {
    let (mut sc, clock) = harness::start();
    withdraw(&mut sc, &clock, fx::proof_withdraw(), harness::fresh(), @0x0, 0);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun withdraw_recipient_and_relayer_swapped_aborts_41005() {
    let (mut sc, clock) = harness::start();
    withdraw(&mut sc, &clock, fx::proof_withdraw(), harness::relayer(), harness::fresh(), 0);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_015, location = essey_v4_pool::pool)]
fun withdraw_changed_fee_with_a_valid_proof_aborts_41015() {
    let (mut sc, clock) = harness::start();
    withdraw(&mut sc, &clock, fx::proof_withdraw(), harness::fresh(), harness::relayer(), 1);
    harness::end(sc, clock);
}

#[test]
fun withdraw_to_a_recipient_above_r_verifies() {
    let (mut sc, clock) = harness::start();
    withdraw(&mut sc, &clock, fx::proof_withdraw_above_r(), ABOVE_R, harness::relayer(), 0);
    sc.next_tx(ABOVE_R);
    assert_eq!(harness::burn(sc.take_from_sender<Coin<SUI>>()), 400);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun withdraw_proof_for_above_r_does_not_pay_its_reduction() {
    let (mut sc, clock) = harness::start();
    let reduced = sui::address::from_u256(ABOVE_R.to_u256() % essey_v3_config::domains::r());
    withdraw(&mut sc, &clock, fx::proof_withdraw_above_r(), reduced, harness::relayer(), 0);
    harness::end(sc, clock);
}

#[test]
fun transfer_with_the_bound_relayer_verifies() {
    let (mut sc, clock) = harness::start();
    transfer(&mut sc, &clock, harness::relayer());
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun transfer_changed_relayer_aborts_41005() {
    let (mut sc, clock) = harness::start();
    transfer(&mut sc, &clock, SUBMITTER);
    harness::end(sc, clock);
}
