/// U-6 (`merkle_tree` insertion loop): `insert_pair` returns the old next index and advances it by two.
module essey_v4_pool_specs::capacity;

use essey_v4_pool::merkle_tree::{Self, Tree};

#[mode(spec), ext(spec_only)]
use prover::prover::{clone, ensures};

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_pool::merkle_tree::insert_pair))]
fun insert_pair_spec(tree: &mut Tree, left: u256, right: u256): u64 {
    let old = clone!(tree);
    let index = merkle_tree::insert_pair(tree, left, right);
    ensures(index == old.next_index());
    ensures(tree.next_index().to_int() == old.next_index().to_int().add(2u64.to_int()));
    index
}
