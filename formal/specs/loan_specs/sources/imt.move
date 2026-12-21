/// Keeper read's spent IMT (`spent_imt.move`). An `insert` that returns found the hint's leaf holding `x` strictly
/// inside its gap (or as a new largest value), relinked that leaf to a new leaf `x` at index `size`, and pushed the
/// root it returns into the ring, where `is_known_root` finds it. `imt_hint` leaves the tree's size and root as they
/// were. The theorems over states and call sequences are in `lean/Proofs/Imt.lean`.
module essey_v4_loan_specs::imt;

use essey_v4::spent_imt;
use essey_v4::state_book::{Self, StateBook};
use seal::bf_hmac_encryption::EncryptedObject;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::spent_imt::insert))]
fun insert_spec(id: &mut UID, x: u256, low: u64): u256 {
    let n = spent_imt::size(id);
    let root = spent_imt::insert(id, x, low);
    ensures(spent_imt::size(id) == n + 1);
    let (low_value, low_next_index, low_next_value) = spent_imt::leaf(id, low);
    ensures(low_value < x && low_next_index == n && low_next_value == x);
    let (value, _, next_value) = spent_imt::leaf(id, n);
    ensures(value == x && (next_value == 0 || x < next_value));
    ensures(spent_imt::root(id) == root);
    ensures(spent_imt::is_known_root(id, root) == (root != 0));
    root
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::state_book::imt_hint))]
fun imt_hint_spec(book: &mut StateBook, low: u64) {
    let size = book.imt_size();
    let root = book.imt_root();
    state_book::imt_hint(book, low);
    ensures(book.imt_size() == size && book.imt_root() == root);
}
