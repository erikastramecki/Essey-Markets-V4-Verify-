/// L1.3, L1.8, L1.9, L1.13 and L1.27 to L1.30 for `transfer` and `transfer2`. Each `ensures` holds whenever the
/// entry returns (`ignore_abort`), so a clause over the old state reads "the entry aborts unless it holds".
/// `tree` and `next` are read before the call: `old.next_index()` written after it reads the world the call left.
module essey_v4_pool_specs::transfer;

use essey_v3_config::domains;
use essey_v3_config::fee_config::FeeConfig;
use essey_v4_pool::pool::{Self, Pool};
use specs::transfer_spec::{SpecTransferAddress, SpecTransferAddressExists};
use sui::clock::Clock;

#[mode(spec), ext(spec_only)]
use prover::prover::{clone, ensures};
#[mode(spec), ext(spec_only)]
use prover::ghost;

const MODE_LIVE: u8 = 0;
const NOW_STEP_S: u64 = 15;
const NOW_WINDOW_S: u64 = 120;

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_pool::pool::transfer))]
fun transfer_spec<T>(
    p: &mut Pool<T>,
    cfg: &FeeConfig<T>,
    proof: vector<u8>,
    root: u256,
    n0: u256,
    n1: u256,
    outs: vector<u256>,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    fee_commit: u256,
    relayer: address,
    relayer_fee: u64,
    encs: vector<vector<u8>>,
    clock: &Clock,
    ctx: &mut TxContext,
) {
    ghost::declare_global_mut<SpecTransferAddressExists, bool>();
    ghost::declare_global_mut<SpecTransferAddress, address>();
    let old = clone!(p);
    let tree = p.tree_no();
    let next = p.next_index();
    pool::transfer(
        p, cfg, proof, root, n0, n1, outs, eph_x, eph_y, fee_ct, fee_commit, relayer, relayer_fee, encs,
        clock, ctx,
    );
    let fee = old.relayer_fee();
    ensures(p.balance_value_for_spec().to_int() == old.balance_value_for_spec().to_int().sub(fee.to_int()));
    ensures(p.faucet_value_for_spec() == old.faucet_value_for_spec());
    ensures(old.mode_for_spec() == MODE_LIVE);
    ensures(relayer_fee == fee);
    ensures(relayer != @0x0 || relayer_fee == 0);
    ensures(fee == 0 || *ghost::global<SpecTransferAddress, address>() == relayer);
    ensures(outs.length() == 4);
    ensures(!old.is_spent_for_spec(n0) && !old.is_spent_for_spec(n1));
    ensures(p.is_spent_for_spec(n0) && p.is_spent_for_spec(n1));
    ensures(n0 != n1);
    ensures(p.tree_no() == tree);
    ensures(p.next_index().to_int() == next.to_int().add(4u64.to_int()));
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_pool::pool::transfer2))]
fun transfer2_spec<T>(
    p: &mut Pool<T>,
    cfg: &FeeConfig<T>,
    proof: vector<u8>,
    root: u256,
    n0: u256,
    n1: u256,
    outs: vector<u256>,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    fee_commit: u256,
    relayer: address,
    relayer_fee: u64,
    encs: vector<vector<u8>>,
    now_s: u64,
    cap_ct: vector<u256>,
    clock: &Clock,
    ctx: &mut TxContext,
) {
    ghost::declare_global_mut<SpecTransferAddressExists, bool>();
    ghost::declare_global_mut<SpecTransferAddress, address>();
    let old = clone!(p);
    let tree = p.tree_no();
    let next = p.next_index();
    pool::transfer2(
        p, cfg, proof, root, n0, n1, outs, eph_x, eph_y, fee_ct, fee_commit, relayer, relayer_fee, encs,
        now_s, cap_ct, clock, ctx,
    );
    let fee = old.relayer_fee();
    ensures(p.balance_value_for_spec().to_int() == old.balance_value_for_spec().to_int().sub(fee.to_int()));
    ensures(p.faucet_value_for_spec() == old.faucet_value_for_spec());
    ensures(old.mode_for_spec() == MODE_LIVE);
    ensures(relayer_fee == fee);
    ensures(relayer != @0x0 || relayer_fee == 0);
    ensures(fee == 0 || *ghost::global<SpecTransferAddress, address>() == relayer);
    ensures(outs.length() == 4);
    ensures(cap_ct.length() == 2);
    ensures(cap_ct[0] < domains::r() && cap_ct[1] < domains::r());
    let clock_s = clock.timestamp_ms() / 1000;
    ensures(now_s % NOW_STEP_S == 0 && now_s <= clock_s && clock_s - now_s <= NOW_WINDOW_S);
    ensures(!old.is_spent_for_spec(n0) && !old.is_spent_for_spec(n1));
    ensures(p.is_spent_for_spec(n0) && p.is_spent_for_spec(n1));
    ensures(n0 != n1);
    ensures(p.tree_no() == tree);
    ensures(p.next_index().to_int() == next.to_int().add(4u64.to_int()));
}
