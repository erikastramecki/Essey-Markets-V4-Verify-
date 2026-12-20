#[test_only]
module essey_v4_pool::merkle_tree_tests;

use essey_v3_config::domains;
use essey_v4_pool::merkle_tree;
use std::unit_test::assert_eq;
use sui::test_scenario;

#[test]
fun the_zero_leaf_matches_the_v2_tornado_constant() {
    let mut sc = test_scenario::begin(@0xA);
    let z = merkle_tree::zero_leaf_for_testing();
    assert_eq!(z, 21663839004416932945382355908790599225266501822907911457504978515578255421292u256);
    assert_eq!(merkle_tree::field_modulus(), domains::r());
    assert_eq!(merkle_tree::root_history(), 30);
    let tree = merkle_tree::new_for_testing(4, sc.ctx());
    assert!(merkle_tree::is_known_root(&tree, merkle_tree::root(&tree)));
    test_scenario::end(sc);
}

#[test]
fun the_root_ring_forgets_the_oldest_after_thirty_inserts() {
    let mut sc = test_scenario::begin(@0xA);
    let mut tree = merkle_tree::new_for_testing(6, sc.ctx());
    let root0 = merkle_tree::root(&tree);
    merkle_tree::insert_pair(&mut tree, 1, 2);
    let root1 = merkle_tree::root(&tree);
    let mut i = 1u64;
    while (i < 30) {
        merkle_tree::insert_pair(&mut tree, (i as u256) + 3, (i as u256) + 4);
        i = i + 1;
    };
    assert!(!merkle_tree::is_known_root(&tree, root0));
    assert!(merkle_tree::is_known_root(&tree, root1));
    assert!(merkle_tree::is_known_root(&tree, merkle_tree::root(&tree)));
    merkle_tree::insert_pair(&mut tree, 90, 91);
    assert!(!merkle_tree::is_known_root(&tree, root1));
    test_scenario::end(sc);
}

#[test]
fun a_zero_root_is_not_known() {
    let mut sc = test_scenario::begin(@0xA);
    let tree = merkle_tree::new_for_testing(4, sc.ctx());
    assert!(!merkle_tree::is_known_root(&tree, 0));
    test_scenario::end(sc);
}
