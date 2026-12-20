/// U-4 (`Balance`): `pay` lowers the pool balance by exactly `amount`.
module essey_v4_pool_specs::conservation;

use essey_v4_pool::pool::{Self, Pool};
use specs::transfer_spec::{SpecTransferAddress, SpecTransferAddressExists};

#[mode(spec), ext(spec_only)]
use prover::prover::{clone, ensures};
#[mode(spec), ext(spec_only)]
use prover::ghost;

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_pool::pool::pay))]
fun pay_spec<T>(p: &mut Pool<T>, amount: u64, to: address, ctx: &mut TxContext) {
    ghost::declare_global_mut<SpecTransferAddressExists, bool>();
    ghost::declare_global_mut<SpecTransferAddress, address>();
    let old = clone!(p);
    pool::pay(p, amount, to, ctx);
    ensures(p.balance_value_for_spec().to_int() == old.balance_value_for_spec().to_int().sub(amount.to_int()));
}
