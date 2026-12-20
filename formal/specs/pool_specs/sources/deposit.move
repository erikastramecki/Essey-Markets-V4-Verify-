/// L1.1, L1.2 and L1.13 for `deposit` and `faucet_grant`. Each `ensures` holds whenever the entry returns
/// (`ignore_abort`), so a clause over the old state reads "the entry aborts unless it holds".
/// `tree` and `next` are read before the call: `old.next_index()` written after it reads the world the call left.
module essey_v4_pool_specs::deposit;

use essey_v3_config::fee_config::FeeConfig;
use essey_v4_pool::pool::{Self, Pool, FaucetCap};
use sui::clock::Clock;
use sui::coin::Coin;

#[mode(spec), ext(spec_only)]
use prover::prover::{clone, ensures};

const MODE_LIVE: u8 = 0;

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_pool::pool::deposit))]
fun deposit_spec<T>(
    p: &mut Pool<T>,
    cfg: &FeeConfig<T>,
    coin: Coin<T>,
    proof: vector<u8>,
    note: u256,
    fee_note: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    fee_commit: u256,
    enc_note: vector<u8>,
    enc_fee: vector<u8>,
    clock: &Clock,
    ctx: &mut TxContext,
) {
    let old = clone!(p);
    let value = coin.value();
    let denoms = p.denominations();
    let tree = p.tree_no();
    let next = p.next_index();
    pool::deposit(
        p, cfg, coin, proof, note, fee_note, eph_x, eph_y, fee_ct, fee_commit, enc_note, enc_fee, clock, ctx,
    );
    ensures(p.balance_value_for_spec().to_int() == old.balance_value_for_spec().to_int().add(value.to_int()));
    ensures(p.faucet_value_for_spec() == old.faucet_value_for_spec());
    ensures(denoms.contains(&value));
    ensures(old.mode_for_spec() == MODE_LIVE);
    ensures(p.tree_no() == tree);
    ensures(p.next_index().to_int() == next.to_int().add(2u64.to_int()));
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_pool::pool::faucet_grant))]
fun faucet_grant_spec<T>(
    p: &mut Pool<T>,
    cap: &FaucetCap,
    cfg: &FeeConfig<T>,
    proof: vector<u8>,
    note: u256,
    fee_note: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    fee_commit: u256,
    enc_note: vector<u8>,
    enc_fee: vector<u8>,
    clock: &Clock,
) {
    let old = clone!(p);
    let value = p.faucet_grant_value();
    let tree = p.tree_no();
    let next = p.next_index();
    pool::faucet_grant(
        p, cap, cfg, proof, note, fee_note, eph_x, eph_y, fee_ct, fee_commit, enc_note, enc_fee, clock,
    );
    ensures(p.balance_value_for_spec().to_int() == old.balance_value_for_spec().to_int().add(value.to_int()));
    ensures(p.faucet_value_for_spec().to_int() == old.faucet_value_for_spec().to_int().sub(value.to_int()));
    ensures(old.mode_for_spec() == MODE_LIVE);
    ensures(p.tree_no() == tree);
    ensures(p.next_index().to_int() == next.to_int().add(2u64.to_int()));
}
