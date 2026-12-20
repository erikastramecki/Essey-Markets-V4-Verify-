/// L1.6 for the two coin-moving entries no other spec covers, and L1.24 totals for `room_reserve` and
/// `room_release`. Each proof is an instance of the Lean ledger (`Proofs/PoolConserve.lean`, `PoolReserve.lean`).
module essey_v4_pool_specs::ledger;

use essey_v4_pool::pool::{Self, Pool, PoolAdminCap};
use specs::transfer_spec::{SpecTransferAddress, SpecTransferAddressExists};
use sui::coin::Coin;

#[mode(spec), ext(spec_only)]
use prover::prover::{clone, ensures};
#[mode(spec), ext(spec_only)]
use prover::ghost;

#[mode(spec), ext(spec(prove, ignore_abort))]
fun fund_faucet_ledger<T>(cap: &PoolAdminCap, p: &mut Pool<T>, c: Coin<T>) {
    let old = clone!(p);
    let value = c.value();
    pool::fund_faucet(cap, p, c);
    ensures(p.faucet_value_for_spec().to_int() == old.faucet_value_for_spec().to_int().add(value.to_int()));
    ensures(p.balance_value_for_spec() == old.balance_value_for_spec());
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun room_pay_relayer_ledger<T, W: drop>(p: &mut Pool<T>, w: W, fee: u64, ctx: &mut TxContext) {
    ghost::declare_global_mut<SpecTransferAddressExists, bool>();
    ghost::declare_global_mut<SpecTransferAddress, address>();
    let old = clone!(p);
    pool::room_pay_relayer(p, w, fee, ctx);
    ensures(p.balance_value_for_spec().to_int() == old.balance_value_for_spec().to_int().sub(fee.to_int()));
    ensures(p.faucet_value_for_spec() == old.faucet_value_for_spec());
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun room_reserve_book<T, W: drop>(p: &mut Pool<T>, w: W, room: ID, pairs: u64) {
    let old = clone!(p);
    pool::room_reserve(p, w, room, pairs);
    ensures(p.reserved_pairs().to_int() == old.reserved_pairs().to_int().add(pairs.to_int()));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun room_release_book<T, W: drop>(p: &mut Pool<T>, w: W, room: ID, pairs: u64) {
    let old = clone!(p);
    pool::room_release(p, w, room, pairs);
    ensures(p.reserved_pairs().to_int() == old.reserved_pairs().to_int().sub(pairs.to_int()));
}
