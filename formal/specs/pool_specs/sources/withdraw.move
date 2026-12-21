/// L1.3, L1.4, L1.8, L1.9 and L1.13 for `withdraw`. Each `ensures` holds whenever `withdraw` returns
/// (`ignore_abort`), so a clause over the old state reads "`withdraw` aborts unless it holds".
module essey_v4_pool_specs::withdraw;

use essey_v3_config::fee_config::FeeConfig;
use essey_v4_pool::pool::{Self, Pool};
use specs::transfer_spec::{SpecTransferAddress, SpecTransferAddressExists};
use sui::clock::Clock;

#[mode(spec), ext(spec_only)]
use prover::prover::{clone, ensures};
#[mode(spec), ext(spec_only)]
use prover::ghost;

const MODE_CLOSED: u8 = 2;

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_pool::pool::withdraw))]
fun withdraw_spec<T>(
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
    amount: u64,
    recipient: address,
    relayer: address,
    relayer_fee: u64,
    encs: vector<vector<u8>>,
    clock: &Clock,
    ctx: &mut TxContext,
) {
    ghost::declare_global_mut<SpecTransferAddressExists, bool>();
    ghost::declare_global_mut<SpecTransferAddress, address>();
    let old = clone!(p);
    let denoms = p.denominations();
    let tree = p.tree_no();
    let next = p.next_index();
    pool::withdraw(
        p, cfg, proof, root, n0, n1, outs, eph_x, eph_y, fee_ct, fee_commit, amount, recipient, relayer,
        relayer_fee, encs, clock, ctx,
    );
    let fee = old.relayer_fee();
    ensures(
        p.balance_value_for_spec().to_int() ==
            old.balance_value_for_spec().to_int().sub(amount.to_int()).sub(fee.to_int()),
    );
    ensures(p.faucet_value_for_spec() == old.faucet_value_for_spec());
    ensures(denoms.contains(&amount));
    ensures(relayer_fee == fee);
    ensures(relayer != @0x0 || relayer_fee == 0);
    ensures(old.mode_for_spec() != MODE_CLOSED);
    ensures(fee == 0 || *ghost::global<SpecTransferAddress, address>() == relayer);
    ensures(fee != 0 || amount == 0 || *ghost::global<SpecTransferAddress, address>() == recipient);
    ensures(!old.is_spent_for_spec(n0) && !old.is_spent_for_spec(n1));
    ensures(p.is_spent_for_spec(n0) && p.is_spent_for_spec(n1));
    ensures(n0 != n1);
    ensures(p.tree_no() == tree);
    ensures(p.next_index().to_int() == next.to_int().add(4u64.to_int()));
}
