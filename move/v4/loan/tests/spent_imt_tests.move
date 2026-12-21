#[test_only]
module essey_v4::spent_imt_tests;

use essey_v4::domains;
use essey_v4::spent_imt;
use std::unit_test::assert_eq;
use sui::poseidon::poseidon_bn254;

/// circuits/v4/loan_action/imt.mjs `spentImt()`, and after inserting 5, 3, 9, 7 in that order.
const JS_EMPTY_ROOT: u256 = 19842515817185155949993655501796272925218084710205513840126340611447451951753;
const JS_ROOT_5397: u256 = 17991470435391072446561499094123907576419902389375859956460609926698086243115;

fun fresh(): UID {
    let mut ctx = tx_context::dummy();
    object::new(&mut ctx)
}

fun put(id: &mut UID, x: u256) {
    let low = spent_imt::low_for_testing(id, x);
    spent_imt::insert(id, x, low);
}

fun h2(l: u256, r: u256): u256 { poseidon_bn254(&vector[l, r]) }

/// The root of a tree holding `id`'s leaves from index 0, hashed level by level over the whole width.
fun dense_root(id: &UID): u256 {
    let mut level = vector::tabulate!(spent_imt::size(id), |i| {
        let (v, ni, nv) = spent_imt::leaf(id, i);
        poseidon_bn254(&vector[domains::dom_v4imt(), v, ni as u256, nv])
    });
    let mut zero = 0;
    spent_imt::levels().do!(|_| {
        if (level.length() % 2 == 1) level.push_back(zero);
        level = vector::tabulate!(level.length() / 2, |i| h2(level[2 * i], level[2 * i + 1]));
        zero = h2(zero, zero);
    });
    level[0]
}

#[test]
fun the_empty_tree_is_the_zero_leaf_alone() {
    let mut id = fresh();
    assert_eq!(spent_imt::root(&id), JS_EMPTY_ROOT);
    assert!(spent_imt::is_known_root(&id, JS_EMPTY_ROOT) && !spent_imt::is_known_root(&id, 0));
    put(&mut id, 5);
    assert!(spent_imt::is_known_root(&id, JS_EMPTY_ROOT));
    id.delete();
}

#[test]
fun inserts_keep_the_list_sorted_and_match_the_js_tree() {
    let mut id = fresh();
    put(&mut id, 5);
    put(&mut id, 3);
    put(&mut id, 9);
    put(&mut id, 7);
    assert_eq!(spent_imt::size(&id), 5);
    let (v0, n0, nv0) = spent_imt::leaf(&id, 0);
    assert!(v0 == 0 && n0 == 2 && nv0 == 3);
    let (v1, n1, nv1) = spent_imt::leaf(&id, 1);
    assert!(v1 == 5 && n1 == 4 && nv1 == 7);
    let (v3, n3, nv3) = spent_imt::leaf(&id, 3);
    assert!(v3 == 9 && n3 == 0 && nv3 == 0);
    assert_eq!(spent_imt::root(&id), JS_ROOT_5397);
    assert_eq!(spent_imt::root(&id), dense_root(&id));
    id.delete();
}

#[test]
fun the_incremental_root_is_the_dense_root_at_every_size() {
    let mut id = fresh();
    let xs = vector[77, 12, 1000, 13, 500, 2, 999, 14, 15, 1, 600];
    xs.do!(|x| {
        put(&mut id, x);
        assert_eq!(spent_imt::root(&id), dense_root(&id));
    });
    id.delete();
}

#[test]
fun the_ring_keeps_the_last_eight_roots() {
    let mut id = fresh();
    let mut roots = vector[spent_imt::root(&id)];
    9u64.do!(|i| {
        put(&mut id, 100 + (i as u256));
        roots.push_back(spent_imt::root(&id));
    });
    assert!(!spent_imt::is_known_root(&id, roots[0]) && !spent_imt::is_known_root(&id, roots[1]));
    8u64.do!(|i| assert!(spent_imt::is_known_root(&id, roots[2 + i])));
    assert_eq!(spent_imt::root_ring(), 8);
    id.delete();
}

#[test, expected_failure(abort_code = 47_016, location = essey_v4::spent_imt)]
fun a_value_already_in_the_set_aborts() {
    let mut id = fresh();
    put(&mut id, 5);
    spent_imt::insert(&mut id, 5, 1);
    id.delete();
}

#[test, expected_failure(abort_code = 47_016, location = essey_v4::spent_imt)]
fun a_low_leaf_whose_gap_ends_below_the_value_aborts() {
    let mut id = fresh();
    put(&mut id, 5);
    spent_imt::insert(&mut id, 9, 0);
    id.delete();
}

#[test, expected_failure(abort_code = 47_016, location = essey_v4::spent_imt)]
fun a_low_leaf_above_the_value_aborts() {
    let mut id = fresh();
    put(&mut id, 5);
    put(&mut id, 9);
    spent_imt::insert(&mut id, 7, 2);
    id.delete();
}

#[test, expected_failure(abort_code = 47_016, location = essey_v4::spent_imt)]
fun a_missing_low_leaf_aborts() {
    let mut id = fresh();
    put(&mut id, 5);
    spent_imt::insert(&mut id, 9, 7);
    id.delete();
}
