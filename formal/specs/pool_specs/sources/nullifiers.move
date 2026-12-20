/// U-4 (`Table<u256, bool>`): after `mark_spent` both nullifiers are spent and they differ.
module essey_v4_pool_specs::nullifiers;

use essey_v4_pool::pool::{Self, Pool};

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_pool::pool::mark_spent))]
fun mark_spent_spec<T>(p: &mut Pool<T>, root: u256, n0: u256, n1: u256) {
    pool::mark_spent(p, root, n0, n1);
    ensures(p.is_spent_for_spec(n0));
    ensures(p.is_spent_for_spec(n1));
    ensures(n0 != n1);
}
