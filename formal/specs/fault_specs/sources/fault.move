/// F1, F2: what a returning `outer::fault_inner` checked and left in the book. `fault_inner` is every line of
/// `outer::prove_fault` after the two Seal calls; `plain` stands for what `decrypt` returned. Records are dynamic
/// fields, so each "before" value is read before the call. The last clause is the ring: the mark overwrites no root
/// that was current (`state_tree::is_known_root` refuses 0). On the first mark the book had no fault tree and reported
/// `EMPTY_FAULT_ROOT`, which is `state_tree::new().root()` (`Proofs.FaultEmpty.new_root`), slot 0 of the new ring.
module essey_v4_fault_specs::fault;

use essey_v4::outer;
use essey_v4::state_book::StateBook;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::outer::fault_inner))]
fun fault_inner_spec(book: &mut StateBook, leaf: u256, h1: u256, plain: Option<vector<u8>>) {
    let was_faulted = book.is_faulted(leaf);
    let was_retired = book.retired();
    let tree_no = book.tree_no();
    let root = book.root();
    let next_index = book.next_index();
    let old_fault_root = book.fault_root();
    let honest = outer::matches(&plain, h1);
    outer::fault_inner(book, leaf, h1, plain);
    ensures(!honest);
    ensures(!was_faulted);
    ensures(book.is_faulted(leaf));
    ensures(!was_retired);
    ensures(!book.retired());
    ensures(book.tree_no() == tree_no);
    ensures(book.root() == root);
    ensures(book.next_index() == next_index);
    ensures(old_fault_root == 0 || book.is_known_fault_root(old_fault_root));
}

/// The fault path spends no nullifier and unspends none, and adds or drops no rolled tree's root.
#[mode(spec), ext(spec(prove, ignore_abort))]
fun fault_inner_keeps_book(
    book: &mut StateBook,
    leaf: u256,
    h1: u256,
    plain: Option<vector<u8>>,
    nullifier: u256,
    root: u256,
) {
    let was_spent = book.is_spent(nullifier);
    let was_known = book.is_known_root(root);
    outer::fault_inner(book, leaf, h1, plain);
    ensures(book.is_spent(nullifier) == was_spent);
    ensures(book.is_known_root(root) == was_known);
}
