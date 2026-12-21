/// L2.30 over every function of `state_book.move` that takes `&mut StateBook`: each leaves a spent nullifier spent.
/// `n` is any nullifier, so each clause reads "if `n` was spent before the call and the call returns, `n` is spent
/// after it". These specs name no target: each calls its function and the prover renders that function's own body.
module essey_v4_loan_specs::book_frame;

use essey_v4::state_book::{Self, BookAdminCap, StateBook};
use seal::bf_hmac_encryption::EncryptedObject;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

#[mode(spec), ext(spec(prove, ignore_abort))]
fun set_retired_keeps_spent(cap: &BookAdminCap, book: &mut StateBook, retired: bool, n: u256) {
    let was_spent = book.is_spent(n);
    state_book::set_retired(cap, book, retired);
    ensures(!was_spent || book.is_spent(n));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun migrate_keeps_spent(cap: &BookAdminCap, book: &mut StateBook, n: u256) {
    let was_spent = book.is_spent(n);
    state_book::migrate(cap, book);
    ensures(!was_spent || book.is_spent(n));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun roll_keeps_spent(book: &mut StateBook, n: u256) {
    let was_spent = book.is_spent(n);
    state_book::roll(book);
    ensures(!was_spent || book.is_spent(n));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun apply_keeps_spent(
    book: &mut StateBook,
    root: u256,
    nullifier: u256,
    leaf: u256,
    delivery: vector<u256>,
    h1: u256,
    outer: EncryptedObject,
    ext: u256,
    n: u256,
) {
    let was_spent = book.is_spent(n);
    state_book::apply(book, root, nullifier, leaf, delivery, h1, outer, ext);
    ensures(!was_spent || book.is_spent(n));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun mark_faulted_keeps_spent(book: &mut StateBook, leaf: u256, n: u256) {
    let was_spent = book.is_spent(n);
    state_book::mark_faulted(book, leaf);
    ensures(!was_spent || book.is_spent(n));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun imt_hint_keeps_spent(book: &mut StateBook, low: u64, n: u256) {
    let was_spent = book.is_spent(n);
    state_book::imt_hint(book, low);
    ensures(!was_spent || book.is_spent(n));
}
