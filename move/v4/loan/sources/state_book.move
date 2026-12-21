/// Every loan's state is one leaf of this book's tree. An action spends the old leaf's nullifier and appends the new
/// leaf, so a transaction names no loan. Nullifiers and records are dynamic fields: the book has no size readout,
/// and the tree's next index rises by one on every action of every kind. A full tree is rolled (`roll`); nullifiers
/// and records stay on the book, so they span every tree.
module essey_v4::state_book;

use essey_v4::spent_imt;
use essey_v4::state_tree::{Self, Tree};
use seal::bf_hmac_encryption::EncryptedObject;
use sui::dynamic_field as df;
use sui::event;

const E_UNKNOWN_ROOT: u64 = 47_010;
const E_SPENT: u64 = 47_011;
const E_LEAF_EXISTS: u64 = 47_012;
const E_TREE_NOT_FULL: u64 = 47_014;
const E_RETIRED: u64 = 47_015;
const E_VERSION: u64 = 47_016;
const E_NO_IMT_HINT: u64 = 47_017;

/// Code runs only on a book at exactly this version, its Seal policies included, so a deprecated package's calls are
/// refused cleanly (2026-12-19); `migrate` moves an older book here.
const VERSION: u16 = 1;

/// V3's DOS-01 index (`pool.move` `TREE_SHIFT`): a leaf of tree `k` is announced at `k << TREE_SHIFT | position`.
const TREE_SHIFT: u8 = 32;
/// `state_tree::new().root()`: the fault root before any `mark_faulted`, when the tree does not exist yet.
const EMPTY_FAULT_ROOT: u256 = 19476726467694243150694636071195943429153087843379888650723427850220480216251;

public struct StateBook has key {
    id: UID,
    tree: Tree,
    tree_no: u64,
    retired: bool,
    version: u16,
}

/// V4's own shutdown switch for the whole book: a retired book takes no write, so no action, fault or close lands.
public struct BookAdminCap has key, store { id: UID }

public struct NullKey has copy, drop, store { nullifier: u256 }

public struct LeafKey has copy, drop, store { leaf: u256 }

/// The final root of a rolled tree, holding its number. Kept for good: a lookup is one field read however many trees
/// were rolled.
public struct DoneRootKey has copy, drop, store { root: u256 }

public struct TreeRolled has copy, drop { tree: u64, final_root: u256 }

/// The spent IMT's low-leaf index for the `apply` later in the same transaction, which removes it. A separate call so
/// no `act*` signature changes on an upgrade.
public struct ImtHintKey has copy, drop, store {}

/// Every leaf `outer::prove_fault` marked, in marking order. A dynamic field because an upgrade may not add a field
/// to `StateBook`; FAULT proves its old leaf under this tree's root, which every `hCtx` folds.
public struct FaultTreeKey has copy, drop, store {}

/// What the action that wrote a leaf delivered, kept under the leaf so a lender reads it without the transaction
/// (V3 kept a top-up's lender delivery in no object). `ext` binds the action's ciphertexts, the keeper's Seal `outer`
/// layer among them; `h1` is the digest of the inner ciphertext the proof made (`outer.move`).
public struct Record has copy, drop, store {
    delivery: vector<u256>,
    h1: u256,
    outer: EncryptedObject,
    ext: u256,
    faulted: bool,
}

fun init(ctx: &mut TxContext) {
    transfer::share_object(StateBook {
        id: object::new(ctx),
        tree: state_tree::new(),
        tree_no: 0,
        retired: false,
        version: VERSION,
    });
    transfer::public_transfer(BookAdminCap { id: object::new(ctx) }, ctx.sender());
}

public fun set_retired(_cap: &BookAdminCap, book: &mut StateBook, retired: bool) {
    check_version(book);
    book.retired = retired
}

public fun migrate(_cap: &BookAdminCap, book: &mut StateBook) {
    assert!(book.version < VERSION, E_VERSION);
    book.version = VERSION;
}

public fun version(book: &StateBook): u16 { book.version }

public fun check_version(book: &StateBook) { assert!(book.version == VERSION, E_VERSION) }

public fun retired(book: &StateBook): bool { book.retired }

/// M1-cap, permissionless, V3's `pool::roll_tree`: every action appends exactly one leaf, so a full tree is the one
/// state in which no action fits. Leaves of the rolled tree stay spendable against its final root.
public fun roll(book: &mut StateBook) {
    check_version(book);
    assert!(book.tree.is_full(), E_TREE_NOT_FULL);
    let final_root = book.tree.restart();
    df::add(&mut book.id, DoneRootKey { root: final_root }, book.tree_no);
    event::emit(TreeRolled { tree: book.tree_no, final_root });
    book.tree_no = book.tree_no + 1;
}

public(package) fun apply(
    book: &mut StateBook,
    root: u256,
    nullifier: u256,
    leaf: u256,
    delivery: vector<u256>,
    h1: u256,
    outer: EncryptedObject,
    ext: u256,
): u64 {
    check_version(book);
    assert!(!book.retired, E_RETIRED);
    assert!(is_known_root(book, root), E_UNKNOWN_ROOT);
    assert!(!is_spent(book, nullifier), E_SPENT);
    assert!(!df::exists(&book.id, LeafKey { leaf }), E_LEAF_EXISTS);
    assert!(df::exists(&book.id, ImtHintKey {}), E_NO_IMT_HINT);
    let low: u64 = df::remove(&mut book.id, ImtHintKey {});
    df::add(&mut book.id, NullKey { nullifier }, true);
    spent_imt::insert(&mut book.id, nullifier, low);
    df::add(&mut book.id, LeafKey { leaf }, Record { delivery, h1, outer, ext, faulted: false });
    (book.tree_no << TREE_SHIFT) | book.tree.append(leaf)
}

public fun imt_hint(book: &mut StateBook, low: u64) {
    check_version(book);
    if (df::exists(&book.id, ImtHintKey {})) *df::borrow_mut(&mut book.id, ImtHintKey {}) = low
    else df::add(&mut book.id, ImtHintKey {}, low);
}

public fun imt_root(book: &StateBook): u256 { spent_imt::root(&book.id) }

/// KEEPER_READ's IMT root: any of the ring's, so a read proved just before another action still opens.
public fun is_known_imt_root(book: &StateBook, root: u256): bool { spent_imt::is_known_root(&book.id, root) }

public fun imt_size(book: &StateBook): u64 { spent_imt::size(&book.id) }

public fun imt_leaf(book: &StateBook, index: u64): (u256, u64, u256) { spent_imt::leaf(&book.id, index) }

public fun is_spent(book: &StateBook, nullifier: u256): bool { df::exists(&book.id, NullKey { nullifier }) }

public fun has_leaf(book: &StateBook, leaf: u256): bool { df::exists(&book.id, LeafKey { leaf }) }

public fun record(book: &StateBook, leaf: u256): (vector<u256>, u256, EncryptedObject, u256) {
    let r: &Record = df::borrow(&book.id, LeafKey { leaf });
    (r.delivery, r.h1, r.outer, r.ext)
}

public fun is_faulted(book: &StateBook, leaf: u256): bool {
    let r: &Record = df::borrow(&book.id, LeafKey { leaf });
    r.faulted
}

public(package) fun mark_faulted(book: &mut StateBook, leaf: u256) {
    check_version(book);
    assert!(!book.retired, E_RETIRED);
    let r: &mut Record = df::borrow_mut(&mut book.id, LeafKey { leaf });
    r.faulted = true;
    if (!df::exists(&book.id, FaultTreeKey {})) df::add(&mut book.id, FaultTreeKey {}, state_tree::new());
    let tree: &mut Tree = df::borrow_mut(&mut book.id, FaultTreeKey {});
    tree.append(leaf);
}

public fun fault_root(book: &StateBook): u256 {
    if (!df::exists(&book.id, FaultTreeKey {})) return EMPTY_FAULT_ROOT;
    let tree: &Tree = df::borrow(&book.id, FaultTreeKey {});
    tree.root()
}

/// The root the one-market entries and the Seal read fold: no leaf proves into it, so no FAULT verifies there.
public(package) fun no_fault_root(): u256 { EMPTY_FAULT_ROOT }

/// The fault tree's recent-root ring: `act_pair` takes any of them, so a later mark stales no proof.
public fun is_known_fault_root(book: &StateBook, root: u256): bool {
    if (!df::exists(&book.id, FaultTreeKey {})) return root == EMPTY_FAULT_ROOT;
    let tree: &Tree = df::borrow(&book.id, FaultTreeKey {});
    tree.is_known_root(root)
}

public fun root(book: &StateBook): u256 { book.tree.root() }

/// The current tree's ring, or the final root of any rolled tree.
public fun is_known_root(book: &StateBook, root: u256): bool {
    book.tree.is_known_root(root) || df::exists(&book.id, DoneRootKey { root })
}

/// The next position in the current tree.
public fun next_index(book: &StateBook): u64 { book.tree.next_index() }

public fun tree_no(book: &StateBook): u64 { book.tree_no }

#[test_only]
public fun init_for_testing(ctx: &mut TxContext) { init(ctx) }

/// A leaf an earlier action wrote, without that action's nullifier or record.
#[test_only]
public fun append_for_testing(book: &mut StateBook, leaf: u256) { book.tree.append(leaf); }

/// `imt_hint` with the low leaf a client finds by walking the list.
#[test_only]
public fun imt_hint_for_testing(book: &mut StateBook, nullifier: u256) {
    let low = spent_imt::low_for_testing(&book.id, nullifier);
    book.imt_hint(low);
}

/// Spends `x` into the IMT alone, as an action's `apply` does, with no nullifier or leaf of the book.
#[test_only]
public fun imt_insert_for_testing(book: &mut StateBook, x: u256) {
    let low = spent_imt::low_for_testing(&book.id, x);
    spent_imt::insert(&mut book.id, x, low);
}

#[test_only]
public fun imt_node_for_testing(book: &StateBook, level: u8, index: u64): u256 {
    spent_imt::node_for_testing(&book.id, level, index)
}

#[test_only]
public fun code_no_imt_hint_for_testing(): u64 { E_NO_IMT_HINT }

#[test_only]
public fun codes_for_testing(): (u64, u64, u64) { (E_UNKNOWN_ROOT, E_SPENT, E_LEAF_EXISTS) }

#[test_only]
public fun code_retired_for_testing(): u64 { E_RETIRED }

#[test_only]
public fun set_version_for_testing(book: &mut StateBook, version: u16) { book.version = version }

#[test_only]
public fun set_next_index_for_testing(book: &mut StateBook, n: u64) { book.tree.set_next_index_for_testing(n) }

#[test_only]
public fun rolled_parts(e: &TreeRolled): (u64, u256) { (e.tree, e.final_root) }