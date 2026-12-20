#[test_only]
module essey_v4::layout_tests;

use essey_v4::action;
use essey_v4::digests;
use essey_v4::domains;
use essey_v4::floor;
use essey_v4::state_tree;
use essey_v4_pool::merkle_tree;
use std::unit_test::{assert_eq, destroy};
use sui::bcs;
use sui::poseidon::poseidon_bn254;

fun tag(text: vector<u8>): u256 { text.fold!(0u256, |acc, byte| acc * 256 + (byte as u256)) }

fun pair(l: u256, r: u256): u256 { poseidon_bn254(&vector[l, r]) }

/// The root of a depth-20 tree whose only leaf is `leaf` at index 0.
fun lone_root(leaf: u256): u256 {
    let (mut node, mut zero) = (leaf, state_tree::zero_leaf_for_testing());
    state_tree::levels().do!(|_| {
        node = pair(node, zero);
        zero = pair(zero, zero);
    });
    node
}

#[test]
fun tags_are_their_ascii_text() {
    assert_eq!(domains::dom_v4l(), tag(b"ess4/v4l"));
    assert_eq!(domains::dom_v4c(), tag(b"ess4/v4c"));
    assert_eq!(domains::dom_v4d(), tag(b"ess4/v4d"));
    assert_eq!(domains::dom_v4k(), tag(b"ess4/v4k"));
    assert_eq!(domains::dom_v4ctx(), tag(b"ess4/v4ctx"));
    assert_eq!(domains::dom_v4ctx2(), tag(b"ess4/v4ctx2"));
    assert_eq!(domains::dom_v4dir(), tag(b"ess4/v4dir"));
    assert_eq!(domains::dom_v4px(), tag(b"ess4/v4px"));
    assert_eq!(domains::dom_stcfg(), tag(b"ess4/stcfg"));
    assert_eq!(domains::dom_v4kread(), tag(b"ess4/kread"));
    assert_eq!(domains::dom_v4krnull(), tag(b"ess4/krnull"));
    assert_eq!(domains::dom_v4fault(), tag(b"ess4/fault"));
    assert_eq!(domains::dom_venue(), tag(b"ess4/venue"));
    assert_eq!(domains::agent_limits_digest(), 0);
}

/// The bytes an indexer reads: `Acted` keeps its V4-2 fields in order (P2.2 adds `Acted2` beside it, never a field).
#[test]
fun acted_layout_is_unchanged() {
    let (pool_l, pool_c) = (object::id_from_address(@0x11), object::id_from_address(@0x22));
    let e = action::acted_for_testing(1, 2, 3, pool_l, pool_c, vector[4, 5], 6, vector[b"x", b"yz"]);
    assert_eq!(bcs::to_bytes(&e), event_bytes(pool_l, pool_c));
}

/// `Acted2` is `Acted` with the pools in canonical type order: the same bytes for the same values.
#[test]
fun acted2_layout_is_acteds() {
    let (pool_a, pool_b) = (object::id_from_address(@0x11), object::id_from_address(@0x22));
    let e = action::acted2_for_testing(1, 2, 3, pool_a, pool_b, vector[4, 5], 6, vector[b"x", b"yz"]);
    assert_eq!(bcs::to_bytes(&e), event_bytes(pool_a, pool_b));
}

fun event_bytes(first: ID, second: ID): vector<u8> {
    let mut b = bcs::to_bytes(&1u256);
    b.append(bcs::to_bytes(&2u256));
    b.append(bcs::to_bytes(&3u64));
    b.append(bcs::to_bytes(&first));
    b.append(bcs::to_bytes(&second));
    b.append(bcs::to_bytes(&vector[4u256, 5]));
    b.append(bcs::to_bytes(&6u256));
    b.append(bcs::to_bytes(&vector[b"x", b"yz"]));
    b
}

#[test]
fun empty_tree_is_the_pool_trees_empty_tree() {
    let ctx = &mut tx_context::dummy();
    let tree = state_tree::new();
    assert_eq!(state_tree::levels(), 20);
    assert_eq!(tree.root(), merkle_tree::new_for_testing(20, ctx).root());
    assert_eq!(tree.next_index(), 0);
    assert!(!tree.is_known_root(0));
    destroy(tree);
}

#[test]
fun append_puts_one_leaf_at_the_next_index() {
    let mut tree = state_tree::new();
    let empty = tree.root();
    assert_eq!(tree.append(7), 0);
    assert_eq!(tree.root(), lone_root(7));
    assert_eq!(tree.append(8), 1);
    let mut want = pair(7, 8);
    let mut zero = pair(state_tree::zero_leaf_for_testing(), state_tree::zero_leaf_for_testing());
    19u64.do!(|_| {
        want = pair(want, zero);
        zero = pair(zero, zero);
    });
    assert_eq!(tree.root(), want);
    assert_eq!(tree.next_index(), 2);
    assert!(tree.is_known_root(empty) && tree.is_known_root(lone_root(7)));
    destroy(tree);
}

#[test]
fun a_root_leaves_the_ring_after_thirty_appends() {
    let mut tree = state_tree::new();
    tree.append(1);
    let first = tree.root();
    (state_tree::root_history() - 1).do!(|i| {
        tree.append(2 + (i as u256));
    });
    assert!(tree.is_known_root(first));
    tree.append(99);
    assert!(!tree.is_known_root(first));
    destroy(tree);
}

#[test, expected_failure(abort_code = 47_001, location = essey_v4::state_tree)]
fun full_tree_refuses_a_leaf() {
    let mut tree = state_tree::new();
    tree.set_next_index_for_testing(1 << 20);
    tree.append(1);
    destroy(tree);
}

#[test]
fun floors_step_down_from_the_rung() {
    assert_eq!(floor::heartbeat_floor(200_000_000, 1), 190_000_000);
    assert_eq!(floor::heartbeat_floor(211_999_999, 1), 190_000_000);
    assert_eq!(floor::heartbeat_floor(200_000_000, 4), 160_000_000);
    assert_eq!(floor::heartbeat_floor(200_000_000, 8), 120_000_000);
    assert_eq!(floor::heartbeat_floor(99, 1), 94);
    assert_eq!(floor::heartbeat_floor(18_446_744_073_709_551_615, 8), 10_800_000_000_000_000_000);
}

#[test, expected_failure(abort_code = 47_020, location = essey_v4::floor)]
fun a_step_outside_the_set_aborts() {
    floor::heartbeat_floor(200_000_000, 2);
}

#[test]
fun digests_separate_pools_and_ciphertexts() {
    let (a, b, c) = (object::id_from_address(@0x1), object::id_from_address(@0x2), object::id_from_address(@0x3));
    assert!(digests::venue(a, b, c) != digests::venue(a, c, b));
    let (nulls, leaves) = (vector[1, 2], vector[3, 4, 5, 6]);
    assert!(
        digests::pool_rows(domains::dom_v4l(), 9, &nulls, &leaves)
            != digests::pool_rows(domains::dom_v4c(), 9, &nulls, &leaves),
    );
    assert_eq!(
        digests::pool_rows(domains::dom_v4l(), 9, &nulls, &leaves),
        poseidon_bn254(&vector[domains::dom_v4l(), 9, 1, 2, 3, 4, 5, 6]),
    );
    let (x, y) = (vector[b"a"], vector[b"b"]);
    assert!(digests::ext(&x, &y, &x) != digests::ext(&y, &x, &x));
    assert!(digests::ext(&x, &y, &x) != digests::ext(&x, &y, &y));
}
