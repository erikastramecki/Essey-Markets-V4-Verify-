/// F1, F2 on the real path: a returning `outer::prove_fault` found the leaf unmarked and leaves it marked, ran on a
/// book that is not retired, leaves the tree number, root and next index as they were, and keeps the fault root read
/// at the call known (or it was 0). Seal's `decrypt` hands back the world it was given
/// (`Proofs.FaultSeal.decrypt_world`), so both "before" reads are of the world at entry. The rest is Lean-only, in
/// `Proofs.FaultProve`: `prove_fault_returns` (it returns only when `fault_inner` returns on the stored `h1` and on
/// what `decrypt` gave for the stored outer layer under its own pinned set; a spec function cannot rebuild the
/// `map_ref!` argument of `verify_derived_keys`, "calling a function that uses mutable references"),
/// `prove_fault_member` (the leaf is a member under the new fault root) and `prove_fault_other_object`.
module essey_v4_fault_specs::prove;

use essey_v4::outer;
use essey_v4::state_book::StateBook;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::outer::prove_fault))]
fun prove_fault_spec(book: &mut StateBook, leaf: u256, key_indices: vector<u64>, derived_keys: vector<vector<u8>>) {
    let was_faulted = book.is_faulted(leaf);
    let was_retired = book.retired();
    let old_fault_root = book.fault_root();
    let tree_no = book.tree_no();
    let root = book.root();
    let next_index = book.next_index();
    outer::prove_fault(book, leaf, key_indices, derived_keys);
    ensures(!was_faulted);
    ensures(book.is_faulted(leaf));
    ensures(!was_retired);
    ensures(!book.retired());
    ensures(book.tree_no() == tree_no);
    ensures(book.root() == root);
    ensures(book.next_index() == next_index);
    ensures(old_fault_root == 0 || book.is_known_fault_root(old_fault_root));
}
