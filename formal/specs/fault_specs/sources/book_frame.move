/// F2 frame: every function of `state_book.move` that takes `&mut StateBook`, other than `mark_faulted`, leaves the
/// fault root as it was. The Lean proofs show more (`Proofs.FaultFrame`): each keeps the book's id and every field
/// keyed by `FaultTreeKey`, which `Proofs.FaultRing.FaultReach` reads. These specs name no target: each calls its
/// function and the prover renders that function's own body.
module essey_v4_fault_specs::book_frame;

use essey_v4::state_book::{Self, BookAdminCap, StateBook};
use seal::bf_hmac_encryption::EncryptedObject;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

#[mode(spec), ext(spec(prove, ignore_abort))]
fun set_retired_keeps_fault(cap: &BookAdminCap, book: &mut StateBook, retired: bool) {
    let root = book.fault_root();
    state_book::set_retired(cap, book, retired);
    ensures(book.fault_root() == root);
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun migrate_keeps_fault(cap: &BookAdminCap, book: &mut StateBook) {
    let root = book.fault_root();
    state_book::migrate(cap, book);
    ensures(book.fault_root() == root);
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun roll_keeps_fault(book: &mut StateBook) {
    let root = book.fault_root();
    state_book::roll(book);
    ensures(book.fault_root() == root);
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun apply_keeps_fault(
    book: &mut StateBook,
    root: u256,
    nullifier: u256,
    leaf: u256,
    delivery: vector<u256>,
    h1: u256,
    outer: EncryptedObject,
    ext: u256,
) {
    let fault = book.fault_root();
    state_book::apply(book, root, nullifier, leaf, delivery, h1, outer, ext);
    ensures(book.fault_root() == fault);
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun imt_hint_keeps_fault(book: &mut StateBook, low: u64) {
    let root = book.fault_root();
    state_book::imt_hint(book, low);
    ensures(book.fault_root() == root);
}

/// The book's spent-IMT and record reads leave the fault root too. They take `&StateBook`; this spec also has the
/// prover render them, which the shared `Proofs.BookSpend` and `Proofs.ImtFrame` copies read.
#[mode(spec), ext(spec(prove, ignore_abort))]
fun reads_keep_fault(book: &StateBook, root: u256, index: u64, leaf: u256) {
    let fault = book.fault_root();
    book.imt_size();
    book.imt_root();
    book.imt_leaf(index);
    book.is_known_imt_root(root);
    book.record(leaf);
    book.has_leaf(leaf);
    ensures(book.fault_root() == fault);
}
