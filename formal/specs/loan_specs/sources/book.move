/// L2.30 for `state_book::apply`: a call that returns found the book not retired, the root known, the nullifier
/// unspent and the leaf new; after it the nullifier is spent, the leaf holds exactly the record passed in, and the
/// spent IMT holds one more leaf, the nullifier, at the index its size had.
module essey_v4_loan_specs::book;

use essey_v4::state_book::{Self, StateBook};
use seal::bf_hmac_encryption::EncryptedObject;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::state_book::apply))]
fun apply_spec(
    book: &mut StateBook,
    root: u256,
    nullifier: u256,
    leaf: u256,
    delivery: vector<u256>,
    h1: u256,
    outer: EncryptedObject,
    ext: u256,
): u64 {
    let was_retired = book.retired();
    let root_known = book.is_known_root(root);
    let was_spent = book.is_spent(nullifier);
    let had_leaf = book.has_leaf(leaf);
    let imt_size = book.imt_size();
    let index = state_book::apply(book, root, nullifier, leaf, delivery, h1, outer, ext);
    ensures(!was_retired);
    ensures(root_known);
    ensures(!was_spent);
    ensures(!had_leaf);
    ensures(book.is_spent(nullifier));
    ensures(book.has_leaf(leaf));
    let (rec_delivery, rec_h1, rec_outer, rec_ext) = book.record(leaf);
    ensures(rec_delivery == delivery && rec_h1 == h1 && rec_outer == outer && rec_ext == ext);
    ensures(!book.is_faulted(leaf));
    ensures(book.imt_size() == imt_size + 1);
    let (imt_value, _, _) = book.imt_leaf(imt_size);
    ensures(imt_value == nullifier);
    index
}
