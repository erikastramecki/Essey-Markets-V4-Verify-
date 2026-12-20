/// Depth-20 Poseidon tree with a ring of 30 roots (A §7.1).
/// The zero leaf is keccak256("tornado") mod R, the same empty leaf `privacy::merkle_tree` uses.
/// INFERRED: A07 has not pinned a different zero, and the Merkle circuit checks a supplied path.
module essey_v4_pool::merkle_tree;

use sui::{address, hash::keccak256, poseidon::poseidon_bn254};

const R: u256 = 21888242871839275222246405745257275088548364400416034343698204186575808495617;
const ROOT_HISTORY: u64 = 30;
const MAX_LEVELS: u64 = 32;

const E_BAD_LEVELS: u64 = 1;
const E_TREE_FULL: u64 = 2;

public struct Tree has drop, store {
    levels: u64,
    zeros: vector<u256>,
    filled: vector<u256>,
    root: u256,
    /// Slot `root_at` holds `root`. Older slots fall out after `ROOT_HISTORY` inserts.
    roots: vector<u256>,
    root_at: u64,
    next_index: u64,
}

public(package) fun new(levels: u64): Tree {
    assert!(levels > 0 && levels <= MAX_LEVELS, E_BAD_LEVELS);
    let mut zeros = vector[zero_leaf()];
    let mut i = 0;
    while (i + 1 < levels) {
        let z = zeros[i];
        zeros.push_back(hash_pair(z, z));
        i = i + 1;
    };
    let root = hash_pair(zeros[levels - 1], zeros[levels - 1]);
    let mut filled = vector[];
    i = 0;
    while (i < zeros.length()) {
        filled.push_back(zeros[i]);
        i = i + 1;
    };
    let mut roots = vector[];
    i = 0;
    while (i < ROOT_HISTORY) {
        roots.push_back(if (i == 0) root else 0);
        i = i + 1;
    };
    Tree { levels, zeros, filled, root, roots, root_at: 0, next_index: 0 }
}

/// Inserts `left` at `next_index` and `right` at `next_index + 1`. Returns the left index.
public(package) fun insert_pair(tree: &mut Tree, left: u256, right: u256): u64 {
    let index = tree.next_index;
    assert!(index < 1u64 << (tree.levels as u8), E_TREE_FULL);
    let mut node = hash_pair(left, right);
    let mut position = index / 2;
    let mut i = 0;
    while (i + 1 < tree.levels) {
        let level = i + 1;
        node = if (position % 2 == 0) {
            *&mut tree.filled[level] = node;
            hash_pair(node, tree.zeros[level])
        } else {
            hash_pair(tree.filled[level], node)
        };
        position = position / 2;
        i = i + 1;
    };
    let at = (tree.root_at + 1) % ROOT_HISTORY;
    *&mut tree.roots[at] = node;
    tree.root_at = at;
    tree.root = node;
    tree.next_index = index + 2;
    index
}

public fun is_known_root(tree: &Tree, root: u256): bool {
    if (root == 0) return false;
    let mut i = 0;
    while (i < ROOT_HISTORY) {
        if (tree.roots[i] == root) return true;
        i = i + 1;
    };
    false
}

public fun root(tree: &Tree): u256 { tree.root }

public(package) fun roots(tree: &Tree): &vector<u256> { &tree.roots }

public fun next_index(tree: &Tree): u64 { tree.next_index }

public fun levels(tree: &Tree): u64 { tree.levels }

public fun root_history(): u64 { ROOT_HISTORY }

public fun field_modulus(): u256 { R }

fun hash_pair(left: u256, right: u256): u256 {
    poseidon_bn254(&vector[left, right])
}

fun zero_leaf(): u256 {
    address::from_bytes(keccak256(&b"tornado")).to_u256() % R
}

#[test_only]
public fun new_for_testing(levels: u64, _ctx: &mut TxContext): Tree { new(levels) }

#[test_only]
public fun set_next_index_for_testing(tree: &mut Tree, next_index: u64) {
    tree.next_index = next_index
}

#[test_only]
public fun zero_leaf_for_testing(): u256 { zero_leaf() }
