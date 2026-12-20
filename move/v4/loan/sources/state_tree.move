/// Depth-20 Poseidon tree of loan state leaves, one leaf per action. Same empty leaf and pair hash as
/// `essey_v4_pool::merkle_tree`, whose constructors are `public(package)` and insert pairs.
module essey_v4::state_tree;

use sui::{address, hash::keccak256, poseidon::poseidon_bn254};

const R: u256 = 21888242871839275222246405745257275088548364400416034343698204186575808495617;
const LEVELS: u64 = 20;
const ROOT_HISTORY: u64 = 30;

const E_TREE_FULL: u64 = 47_001;

public struct Tree has store {
    zeros: vector<u256>,
    filled: vector<u256>,
    roots: vector<u256>,
    root_at: u64,
    next_index: u64,
}

public(package) fun new(): Tree {
    let mut zeros = vector[zero_leaf()];
    (LEVELS - 1).do!(|i| {
        let z = zeros[i];
        zeros.push_back(hash_pair(z, z));
    });
    Tree { roots: empty_roots(&zeros), filled: zeros, zeros, root_at: 0, next_index: 0 }
}

/// Empties the tree in place and returns the root it had.
public(package) fun restart(tree: &mut Tree): u256 {
    let last = tree.root();
    tree.filled = tree.zeros;
    tree.roots = empty_roots(&tree.zeros);
    tree.root_at = 0;
    tree.next_index = 0;
    last
}

/// Appends `leaf` and returns its index.
public(package) fun append(tree: &mut Tree, leaf: u256): u64 {
    let index = tree.next_index;
    assert!(index < 1 << (LEVELS as u8), E_TREE_FULL);
    let (mut node, mut position) = (leaf, index);
    LEVELS.do!(|level| {
        node = if (position % 2 == 0) {
            *&mut tree.filled[level] = node;
            hash_pair(node, tree.zeros[level])
        } else hash_pair(tree.filled[level], node);
        position = position / 2;
    });
    tree.root_at = (tree.root_at + 1) % ROOT_HISTORY;
    *&mut tree.roots[tree.root_at] = node;
    tree.next_index = index + 1;
    index
}

public fun is_known_root(tree: &Tree, root: u256): bool { root != 0 && tree.roots.contains(&root) }

public fun root(tree: &Tree): u256 { tree.roots[tree.root_at] }

public fun next_index(tree: &Tree): u64 { tree.next_index }

public fun is_full(tree: &Tree): bool { tree.next_index == 1 << (LEVELS as u8) }

public fun levels(): u64 { LEVELS }

public fun root_history(): u64 { ROOT_HISTORY }

fun empty_roots(zeros: &vector<u256>): vector<u256> {
    let top = zeros[LEVELS - 1];
    vector::tabulate!(ROOT_HISTORY, |i| if (i == 0) hash_pair(top, top) else 0)
}

fun hash_pair(left: u256, right: u256): u256 { poseidon_bn254(&vector[left, right]) }

fun zero_leaf(): u256 { address::from_bytes(keccak256(&b"tornado")).to_u256() % R }

#[test_only]
public fun zero_leaf_for_testing(): u256 { zero_leaf() }

#[test_only]
public fun set_next_index_for_testing(tree: &mut Tree, next_index: u64) { tree.next_index = next_index }

#[test_only]
public fun code_tree_full(): u64 { E_TREE_FULL }
