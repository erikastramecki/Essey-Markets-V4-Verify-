#[test_only]
module essey_v3_config::keys_tests;

use essey_v3_config::domains;
use essey_v3_config::fee_config::FeeAdminCap;
use essey_v3_config::keys::{Self, KeyAdminCap, KeyRegistry};
use essey_v3_config::vk_pin::VkAdminCap;
use sui::address;
use sui::coin::Coin;
use sui::sui::SUI;
use std::unit_test::{assert_eq, destroy};
use sui::test_scenario::{Self as ts, Scenario};

/// Witnesses this module can pack. `LoanW` and `SaleW` are the allow-list. `OtherW` is not.
public struct LoanW has drop {}
public struct SaleW has drop {}
public struct OtherW has drop {}

public struct Item has key { id: UID }

/// Sale item types. `Box<X>` is one type per `X`.
public struct Art has key, store { id: UID }
public struct Deed has key, store { id: UID }
public struct Box<phantom X> has key, store { id: UID }

const ADMIN: address = @0xA;

fun open(): (Scenario, KeyRegistry) {
    let mut sc = ts::begin(ADMIN);
    keys::init_for_testing(sc.ctx());
    sc.next_tx(ADMIN);
    let mut reg = sc.take_shared<KeyRegistry>();
    let cap = sc.take_from_sender<KeyAdminCap>();
    keys::allow<LoanW>(&cap, &mut reg);
    keys::allow<SaleW>(&cap, &mut reg);
    sc.return_to_sender(cap);
    (sc, reg)
}

fun shut(sc: Scenario, reg: KeyRegistry) {
    ts::return_shared(reg);
    sc.end();
}

fun item(sc: &mut Scenario): Item {
    Item { id: object::new(sc.ctx()) }
}

#[test]
fun the_abort_codes_are_40021_40022_and_40023() {
    let (used, field, witness, system) = keys::codes_for_testing();
    assert_eq!(used, 40_021);
    assert_eq!(field, 40_022);
    assert_eq!(witness, 40_023);
    assert_eq!(system, 40_024);
    assert_eq!(keys::kind_loan(), 1);
    assert_eq!(keys::kind_sale(), 2);
}

#[test]
fun f06_a_fresh_loan_key_registers_and_reads_back() {
    let (mut sc, mut reg) = open();
    let obj = item(&mut sc);
    let key: u256 = 7;
    keys::register_loan(&mut reg, key, &obj.id, LoanW {});
    assert!(keys::contains(&reg, key));
    let (kind, object) = keys::bound(&reg, key);
    assert_eq!(kind, keys::kind_loan());
    assert_eq!(object, object::id(&obj));
    assert_eq!(keys::id_of_key(key), object::id_from_address(address::from_u256(key)));
    destroy(obj);
    shut(sc, reg);
}

#[test, expected_failure(abort_code = keys::E_KEY_USED)]
fun loan_key_reuse_aborts_40021() {
    let (mut sc, mut reg) = open();
    let first = item(&mut sc);
    let second = item(&mut sc);
    keys::register_loan(&mut reg, 7, &first.id, LoanW {});
    keys::register_loan(&mut reg, 7, &second.id, LoanW {});
    destroy(first);
    destroy(second);
    shut(sc, reg);
}

#[test, expected_failure(abort_code = keys::E_FIELD)]
fun f06_a_loan_key_at_the_field_modulus_aborts_40022() {
    let (mut sc, mut reg) = open();
    let obj = item(&mut sc);
    keys::register_loan(&mut reg, domains::r(), &obj.id, LoanW {});
    destroy(obj);
    shut(sc, reg);
}

#[test, expected_failure(abort_code = keys::E_FIELD)]
fun f06_a_loan_key_above_the_field_modulus_aborts_40022() {
    let (mut sc, mut reg) = open();
    let obj = item(&mut sc);
    keys::register_loan(&mut reg, domains::r() + 1, &obj.id, LoanW {});
    destroy(obj);
    shut(sc, reg);
}

#[test]
fun f18_a_fresh_sale_key_registers_and_reads_back() {
    let (mut sc, mut reg) = open();
    let obj = item(&mut sc);
    let key: u256 = 9;
    keys::register_sale(&mut reg, key, &obj.id, SaleW {});
    let (kind, object) = keys::bound(&reg, key);
    assert_eq!(kind, keys::kind_sale());
    assert_eq!(object, object::id(&obj));
    assert_eq!(keys::id_of_key(key), object::id_from_address(address::from_u256(key)));
    destroy(obj);
    shut(sc, reg);
}

#[test, expected_failure(abort_code = keys::E_KEY_USED)]
fun sale_key_reuse_aborts_40021() {
    let (mut sc, mut reg) = open();
    let first = item(&mut sc);
    let second = item(&mut sc);
    keys::register_sale(&mut reg, 9, &first.id, SaleW {});
    keys::register_sale(&mut reg, 9, &second.id, SaleW {});
    destroy(first);
    destroy(second);
    shut(sc, reg);
}

#[test, expected_failure(abort_code = keys::E_FIELD)]
fun f18_a_sale_key_at_the_field_modulus_aborts_40022() {
    let (mut sc, mut reg) = open();
    let obj = item(&mut sc);
    keys::register_sale(&mut reg, domains::r(), &obj.id, SaleW {});
    destroy(obj);
    shut(sc, reg);
}

#[test, expected_failure(abort_code = keys::E_KEY_USED)]
fun a_loan_key_cannot_be_reused_as_a_sale_key() {
    let (mut sc, mut reg) = open();
    let loan = item(&mut sc);
    let room = item(&mut sc);
    keys::register_loan(&mut reg, 11, &loan.id, LoanW {});
    keys::register_sale(&mut reg, 11, &room.id, SaleW {});
    destroy(loan);
    destroy(room);
    shut(sc, reg);
}

#[test, expected_failure(abort_code = keys::E_KEY_USED)]
fun a_sale_key_cannot_be_reused_as_a_loan_key() {
    let (mut sc, mut reg) = open();
    let room = item(&mut sc);
    let loan = item(&mut sc);
    keys::register_sale(&mut reg, 11, &room.id, SaleW {});
    keys::register_loan(&mut reg, 11, &loan.id, LoanW {});
    destroy(room);
    destroy(loan);
    shut(sc, reg);
}

#[test]
fun the_field_element_just_under_r_registers_for_either_kind() {
    let (mut sc, mut reg) = open();
    let loan = item(&mut sc);
    let room = item(&mut sc);
    let hi = domains::r() - 1;
    let lo = domains::r() - 2;
    keys::register_loan(&mut reg, hi, &loan.id, LoanW {});
    keys::register_sale(&mut reg, lo, &room.id, SaleW {});
    let (kind, object) = keys::bound(&reg, hi);
    assert_eq!(kind, keys::kind_loan());
    assert_eq!(object, object::id(&loan));
    let (kind, object) = keys::bound(&reg, lo);
    assert_eq!(kind, keys::kind_sale());
    assert_eq!(object, object::id(&room));
    destroy(loan);
    destroy(room);
    shut(sc, reg);
}

#[test, expected_failure(abort_code = keys::E_FIELD)]
fun key_zero_aborts_loan() {
    let (mut sc, mut reg) = open();
    let obj = item(&mut sc);
    keys::register_loan(&mut reg, 0, &obj.id, LoanW {});
    destroy(obj);
    shut(sc, reg);
}

#[test, expected_failure(abort_code = keys::E_FIELD)]
fun key_zero_aborts_sale() {
    let (mut sc, mut reg) = open();
    let obj = item(&mut sc);
    keys::register_sale(&mut reg, 0, &obj.id, SaleW {});
    destroy(obj);
    shut(sc, reg);
}

#[test]
fun two_fresh_keys_both_register() {
    let (mut sc, mut reg) = open();
    let loan = item(&mut sc);
    let room = item(&mut sc);
    keys::register_loan(&mut reg, 1, &loan.id, LoanW {});
    keys::register_sale(&mut reg, 2, &room.id, SaleW {});
    assert!(keys::contains(&reg, 1));
    assert!(keys::contains(&reg, 2));
    assert!(!keys::contains(&reg, 3));
    assert!(keys::allowed<LoanW>(&reg));
    assert!(keys::allowed<SaleW>(&reg));
    assert!(!keys::allowed<OtherW>(&reg));
    destroy(loan);
    destroy(room);
    shut(sc, reg);
}

#[test]
fun a_squat_on_another_objects_id_fails() {
    let (mut sc, mut reg) = open();
    let victim = item(&mut sc);
    let attacker = item(&mut sc);
    let victim_id = object::id(&victim);
    // The only id the call can store is the UID it was given. The victim's id is not an argument.
    keys::register_loan(&mut reg, 21, &attacker.id, LoanW {});
    let (_, bound_id) = keys::bound(&reg, 21);
    assert!(bound_id != victim_id);
    assert_eq!(bound_id, object::id(&attacker));
    destroy(victim);
    destroy(attacker);
    shut(sc, reg);
}

#[test, expected_failure(abort_code = keys::E_WITNESS)]
fun a_non_allow_listed_witness_aborts() {
    let (mut sc, mut reg) = open();
    let obj = item(&mut sc);
    keys::register_loan(&mut reg, 4, &obj.id, OtherW {});
    destroy(obj);
    shut(sc, reg);
}

#[test, expected_failure(abort_code = keys::E_WITNESS)]
fun a_non_allow_listed_sale_witness_aborts() {
    let (mut sc, mut reg) = open();
    let obj = item(&mut sc);
    keys::register_sale(&mut reg, 5, &obj.id, OtherW {});
    destroy(obj);
    shut(sc, reg);
}

/// A fresh registry and its cap: nothing is listed.
fun listing(): (Scenario, KeyRegistry, KeyAdminCap) {
    let mut sc = ts::begin(ADMIN);
    keys::init_for_testing(sc.ctx());
    sc.next_tx(ADMIN);
    let reg = sc.take_shared<KeyRegistry>();
    let cap = sc.take_from_sender<KeyAdminCap>();
    (sc, reg, cap)
}

#[test]
fun no_item_type_is_listed_at_init() {
    let (sc, reg, cap) = listing();
    assert!(!keys::item_allowed<Art>(&reg));
    assert!(!keys::item_allowed<KeyAdminCap>(&reg));
    assert_eq!(keys::items_len_for_testing(&reg), 0);
    assert!(!keys::item_allowed<FeeAdminCap>(&reg));
    assert!(!keys::item_allowed<VkAdminCap>(&reg));
    sc.return_to_sender(cap);
    shut(sc, reg);
}

#[test]
fun allow_item_lists_that_type_alone() {
    let (sc, mut reg, cap) = listing();
    keys::allow_item<Art>(&cap, &mut reg);
    assert!(keys::item_allowed<Art>(&reg));
    assert!(!keys::item_allowed<Deed>(&reg));
    sc.return_to_sender(cap);
    shut(sc, reg);
}

#[test]
fun one_instantiation_of_a_generic_type_does_not_list_another() {
    let (sc, mut reg, cap) = listing();
    keys::allow_item<Box<Art>>(&cap, &mut reg);
    assert!(keys::item_allowed<Box<Art>>(&reg));
    assert!(!keys::item_allowed<Box<Deed>>(&reg));
    sc.return_to_sender(cap);
    shut(sc, reg);
}

#[test]
fun listing_a_type_twice_is_one_entry() {
    let (sc, mut reg, cap) = listing();
    keys::allow_item<Art>(&cap, &mut reg);
    keys::allow_item<Art>(&cap, &mut reg);
    keys::deny_item<Art>(&cap, &mut reg);
    assert!(!keys::item_allowed<Art>(&reg));
    sc.return_to_sender(cap);
    shut(sc, reg);
}

#[test]
fun deny_item_removes_that_type_alone() {
    let (sc, mut reg, cap) = listing();
    keys::allow_item<Art>(&cap, &mut reg);
    keys::allow_item<Deed>(&cap, &mut reg);
    keys::deny_item<Art>(&cap, &mut reg);
    assert!(!keys::item_allowed<Art>(&reg));
    assert!(keys::item_allowed<Deed>(&reg));
    sc.return_to_sender(cap);
    shut(sc, reg);
}

#[test]
fun deny_item_of_an_unlisted_type_changes_nothing() {
    let (sc, mut reg, cap) = listing();
    keys::allow_item<Deed>(&cap, &mut reg);
    keys::deny_item<Art>(&cap, &mut reg);
    assert!(keys::item_allowed<Deed>(&reg));
    sc.return_to_sender(cap);
    shut(sc, reg);
}

#[test]
fun a_listed_item_type_can_be_listed_again_after_its_removal() {
    let (sc, mut reg, cap) = listing();
    keys::allow_item<Art>(&cap, &mut reg);
    keys::deny_item<Art>(&cap, &mut reg);
    keys::allow_item<Art>(&cap, &mut reg);
    assert!(keys::item_allowed<Art>(&reg));
    sc.return_to_sender(cap);
    shut(sc, reg);
}

/// The cap exists once and only its publisher holds it; `allow_item` and `deny_item` take it by reference.
#[test]
fun only_the_publisher_holds_the_key_admin_cap() {
    let mut sc = ts::begin(ADMIN);
    keys::init_for_testing(sc.ctx());
    let fx = sc.next_tx(ADMIN);
    let (_, holders) = fx.transferred_to_account().into_keys_values();
    assert_eq!(holders, vector[ADMIN]);
    assert_eq!(fx.shared().length(), 1);
    assert_eq!(fx.frozen().length(), 0);
    assert_eq!(ts::ids_for_address<KeyAdminCap>(ADMIN).length(), 1);
    sc.end();
}

#[test]
fun the_system_packages_are_0x2_0x3_0xb_and_0xdee9() {
    assert!(keys::system_package_for_testing(@0x2));
    assert!(keys::system_package_for_testing(@0x3));
    assert!(keys::system_package_for_testing(@0xb));
    assert!(keys::system_package_for_testing(@0xdee9));
    assert!(!keys::system_package_for_testing(@0x1));
    assert!(!keys::system_package_for_testing(@0x4));
    assert!(!keys::system_package_for_testing(@0xa));
    assert!(!keys::system_package_for_testing(@0xc));
    assert!(!keys::system_package_for_testing(@0x0));
    assert!(keys::system_item<Coin<SUI>>());
    assert!(!keys::system_item<Art>());
}

fun lists<T: key + store>() {
    let (_sc, mut reg, cap) = listing();
    keys::allow_item<T>(&cap, &mut reg);
    abort
}

#[test, expected_failure(abort_code = 40_024, location = essey_v3_config::keys)]
fun allow_item_of_a_coin_aborts_40024() { lists<Coin<SUI>>() }

#[test, expected_failure(abort_code = 40_024, location = essey_v3_config::keys)]
fun allow_item_of_a_treasury_cap_aborts_40024() { lists<sui::coin::TreasuryCap<SUI>>() }

#[test, expected_failure(abort_code = 40_024, location = essey_v3_config::keys)]
fun allow_item_of_an_object_table_of_coins_aborts_40024() { lists<sui::object_table::ObjectTable<u64, Coin<SUI>>>() }

#[test, expected_failure(abort_code = 40_024, location = essey_v3_config::keys)]
fun allow_item_of_a_kiosk_aborts_40024() { lists<sui::kiosk::Kiosk>() }

#[test, expected_failure(abort_code = 40_024, location = essey_v3_config::keys)]
fun allow_item_of_a_type_at_0xdee9_aborts_40024() { lists<0xdee9::decoy::Pool>() }

/// A test type holding a system type as its argument is not itself a system type.
#[test]
fun a_type_outside_the_system_packages_lists_with_a_system_type_argument() {
    let (sc, mut reg, cap) = listing();
    keys::allow_item<Box<Coin<SUI>>>(&cap, &mut reg);
    assert!(keys::item_allowed<Box<Coin<SUI>>>(&reg));
    sc.return_to_sender(cap);
    shut(sc, reg);
}
