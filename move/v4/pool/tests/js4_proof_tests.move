/// Burst-night rulings 2 and 6, stub off, the real JS4 key pinned: `sui::groth16` checks the five
/// public inputs `pool::joinsplit` packs. The two input notes enter through one stubbed deposit
/// (no DEP proof here), which leaves the tree at the root the proofs were made against.
#[test_only]
module essey_v4_pool::js4_proof_tests;

use essey_v3_config::domains;
use essey_v3_config::fee_config::{Self, FeeAdminCap, FeeConfig};
use essey_v4_pool::harness;
use essey_v4_pool::js4_fixtures as fx;
use essey_v4_pool::pool::{Self, FaucetCap, Pool, PoolAdminCap};
use essey_v4_pool::pool_vk::{Self, VerifyingKey};
use std::unit_test::assert_eq;
use sui::bcs;
use sui::clock::Clock;
use sui::coin::{Self, Coin};
use sui::poseidon::poseidon_bn254;
use sui::sui::SUI;
use sui::test_scenario::{Self as ts, Scenario};

const SUBMITTER: address = @0x5B;
const FUNDED: u64 = 1_000_000;

/// What a caller hands `pool::withdraw` besides the fixture's fixed values.
public struct Call has drop {
    proof: vector<u8>,
    n0: u256,
    n1: u256,
    outs: vector<u256>,
    amount: u64,
    relayer: address,
    relayer_fee: u64,
}

fun fee0(): Call {
    Call {
        proof: fx::fee0_proof(), n0: fx::n0(), n1: fx::n1(), outs: fx::fee0_outs(),
        amount: fx::amount(), relayer: @0x0, relayer_fee: 0,
    }
}

fun fee7(): Call {
    Call {
        proof: fx::fee7_proof(), n0: fx::n0(), n1: fx::n1(), outs: fx::fee7_outs(),
        amount: fx::amount(), relayer: harness::relayer(), relayer_fee: 7,
    }
}

/// The prover told the circuit the relayer fee is 0. The caller still asks Move to pay 7.
fun fee7_witness0(): Call {
    Call {
        proof: fx::fee7_witness0_proof(), n0: fx::n0(), n1: fx::n1(), outs: fx::fee7_witness0_outs(),
        amount: fx::amount(), relayer: harness::relayer(), relayer_fee: 7,
    }
}

fun funded(
    sc: &mut Scenario,
    clock: &Clock,
    pool_fee: u64,
): (Pool<SUI>, FeeConfig<SUI>, PoolAdminCap, FaucetCap) {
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
    pool::allow_amount_for_testing(&mut pool, FUNDED);
    pool::deposit<SUI>(
        &mut pool, &cfg, coin::mint_for_testing<SUI>(FUNDED, sc.ctx()), vector[1], notes[0], notes[1],
        1, 2, 3, fx::fee_commit(), harness::enc(), harness::enc(), clock, sc.ctx(),
    );
    pool::disable_stub_for_testing(&mut pool);
    pool::set_relayer_fee_for_testing(&mut pool, pool_fee);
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

fun withdraw(sc: &mut Scenario, clock: &Clock, pool_fee: u64, c: Call) {
    let (mut pool, cfg, admin, faucet) = funded(sc, clock, pool_fee);
    pool::allow_amount_for_testing(&mut pool, c.amount);
    pool::withdraw<SUI>(
        &mut pool, &cfg, c.proof, fx::root(), c.n0, c.n1, c.outs, fx::eph_x(), fx::eph_y(),
        fx::fee_ct(), fx::fee_commit(), c.amount, harness::fresh(), c.relayer, c.relayer_fee,
        harness::encs(4), clock, sc.ctx(),
    );
    assert_eq!(pool.balance(), FUNDED - c.amount - c.relayer_fee);
    assert!(pool.is_spent(c.n0) && pool.is_spent(c.n1));
    assert_eq!(pool.next_index(), 6);
    harness::shut(pool, cfg, admin, faucet);
}

fun pack(xs: vector<u256>): vector<u8> {
    let mut out = vector[];
    xs.do!(|x| out.append(bcs::to_bytes(&x)));
    out
}

#[test]
fun js4_real_proof_verifies_through_the_pool_packing() {
    let (mut sc, clock) = harness::start();
    withdraw(&mut sc, &clock, 0, fee0());
    sc.next_tx(harness::fresh());
    assert_eq!(harness::burn(sc.take_from_sender<Coin<SUI>>()), fx::amount());
    assert!(!ts::has_most_recent_for_address<Coin<SUI>>(SUBMITTER));
    harness::end(sc, clock);
}

#[test]
fun js4_honest_relayer_fee_7_verifies_and_pays_the_relayer_7() {
    let (mut sc, clock) = harness::start();
    withdraw(&mut sc, &clock, 7, fee7());
    sc.next_tx(harness::relayer());
    assert_eq!(harness::burn(sc.take_from_sender<Coin<SUI>>()), 7);
    sc.next_tx(harness::fresh());
    assert_eq!(harness::burn(sc.take_from_sender<Coin<SUI>>()), fx::amount());
    assert!(!ts::has_most_recent_for_address<Coin<SUI>>(SUBMITTER));
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun js4_witness_fee_0_against_a_payout_of_7_aborts_41005() {
    let (mut sc, clock) = harness::start();
    withdraw(&mut sc, &clock, 7, fee7_witness0());
    harness::end(sc, clock);
}

/// The proof above is a valid JS4 proof. It differs from what Move derives only in hCtx's ninth
/// term: it verifies with 0 there and fails with the 7 that `joinsplit` folds.
#[test]
fun js4_witness_fee_0_proof_differs_from_move_only_in_the_ninth_term() {
    let (mut sc, clock) = harness::start();
    let (pool, cfg, admin, faucet) = funded(&mut sc, &clock, 7);
    let outs = fx::fee7_witness0_outs();
    let h_out = pool::h_out_js(outs[0], outs[1], outs[2], outs[3]);
    let ext = pool::ext_hash(7, harness::fresh(), harness::relayer(), 0, pool::ext_kind_withdraw());
    let amount = pool::public_amount_withdraw(fx::amount());
    let rows = vector[
        domains::dom_js(), amount, ext, fx::fee_commit(), fx::eph_x(), fx::eph_y(), fx::fee_ct(), 1,
    ];
    let mut witness_rows = rows;
    witness_rows.push_back(0);
    let witness_ctx = poseidon_bn254(&witness_rows);
    let move_ctx = pool::h_ctx_js(amount, ext, fx::fee_commit(), fx::eph_x(), fx::eph_y(), fx::fee_ct(), 1, 7);
    let kind = pool_vk::kind_js4();
    let proof = fx::fee7_witness0_proof();
    let as_proved = pack(vector[fx::root(), fx::n0(), fx::n1(), h_out, witness_ctx]);
    let as_move = pack(vector[fx::root(), fx::n0(), fx::n1(), h_out, move_ctx]);
    assert!(pool::verify_pinned_for_testing(&pool, kind, as_proved, proof));
    assert!(!pool::verify_pinned_for_testing(&pool, kind, as_move, proof));
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun js4_honest_fee_7_proof_with_a_payout_of_0_aborts_41005() {
    let (mut sc, clock) = harness::start();
    let mut c = fee7();
    c.relayer_fee = 0;
    withdraw(&mut sc, &clock, 0, c);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun js4_changed_n0_aborts_41005() {
    let (mut sc, clock) = harness::start();
    let mut c = fee0();
    c.n0 = c.n0 + 1;
    withdraw(&mut sc, &clock, 0, c);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun js4_changed_n1_aborts_41005() {
    let (mut sc, clock) = harness::start();
    let mut c = fee0();
    c.n1 = c.n1 + 1;
    withdraw(&mut sc, &clock, 0, c);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun js4_changed_out_leaf_aborts_41005() {
    let (mut sc, clock) = harness::start();
    let mut c = fee0();
    *&mut c.outs[3] = c.outs[3] + 1;
    withdraw(&mut sc, &clock, 0, c);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_005, location = essey_v4_pool::pool)]
fun js4_changed_amount_aborts_41005() {
    let (mut sc, clock) = harness::start();
    let mut c = fee0();
    c.amount = c.amount + 1;
    withdraw(&mut sc, &clock, 0, c);
    harness::end(sc, clock);
}
