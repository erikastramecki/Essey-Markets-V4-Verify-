#[test_only]
module essey_v3_config::vk_pin_tests;

use essey_v3_config::vk_pin::{Self, VkAdminCap, VkPins};
use std::unit_test::assert_eq;
use sui::test_scenario::{Self as ts, Scenario};

const ADMIN: address = @0xA;
const JS4: u8 = 10;

fun open(): (Scenario, VkPins, VkAdminCap) {
    let mut sc = ts::begin(ADMIN);
    vk_pin::init_for_testing(sc.ctx());
    sc.next_tx(ADMIN);
    let pins = sc.take_shared<VkPins>();
    let cap = sc.take_from_sender<VkAdminCap>();
    (sc, pins, cap)
}

fun shut(sc: Scenario, pins: VkPins, cap: VkAdminCap) {
    ts::return_shared(pins);
    sc.return_to_sender(cap);
    sc.end();
}

#[test]
fun init_shares_unsealed_empty_pins_and_gives_the_cap_to_the_publisher() {
    let (sc, pins, cap) = open();
    assert!(!vk_pin::is_sealed(&pins));
    let ids = vk_pin::circuit_ids_for_testing();
    let mut i = 0;
    while (i < ids.length()) {
        assert!(!vk_pin::is_set(&pins, ids[i]), i);
        i = i + 1;
    };
    shut(sc, pins, cap);
}

#[test]
fun init_sends_one_object_to_an_address_and_it_goes_to_the_publisher() {
    let mut sc = ts::begin(ADMIN);
    vk_pin::init_for_testing(sc.ctx());
    let effects = sc.next_tx(ADMIN);
    assert_eq!(effects.shared().length(), 1);
    assert_eq!(effects.transferred_to_account().length(), 1);
    let (_, owner) = effects.transferred_to_account().get_entry_by_idx(0);
    assert_eq!(*owner, ADMIN);
    sc.end();
}

#[test]
fun the_known_ids_are_the_master_2_3_kinds() {
    assert_eq!(vk_pin::circuit_ids_for_testing(), vector[1, 2, 3, 4, 10, 11, 12, 13, 14, 15, 16, 17, 20, 30]);
}

#[test]
fun set_then_get_returns_the_vk() {
    let (sc, mut pins, cap) = open();
    vk_pin::set(&cap, &mut pins, JS4, b"vk-a");
    assert!(vk_pin::is_set(&pins, JS4));
    assert_eq!(*vk_pin::get(&pins, JS4), b"vk-a");
    assert!(!vk_pin::is_set(&pins, 11));
    shut(sc, pins, cap);
}

#[test]
fun every_known_id_can_be_set() {
    let (sc, mut pins, cap) = open();
    let ids = vk_pin::circuit_ids_for_testing();
    let mut i = 0;
    while (i < ids.length()) {
        vk_pin::set(&cap, &mut pins, ids[i], vector[ids[i]]);
        i = i + 1;
    };
    i = 0;
    while (i < ids.length()) {
        assert_eq!(*vk_pin::get(&pins, ids[i]), vector[ids[i]]);
        i = i + 1;
    };
    shut(sc, pins, cap);
}

#[test]
fun set_overwrites_while_unsealed() {
    let (sc, mut pins, cap) = open();
    vk_pin::set(&cap, &mut pins, JS4, b"vk-a");
    vk_pin::set(&cap, &mut pins, JS4, b"vk-b");
    assert_eq!(*vk_pin::get(&pins, JS4), b"vk-b");
    shut(sc, pins, cap);
}

#[test]
fun seal_keeps_the_pins_readable() {
    let (sc, mut pins, cap) = open();
    vk_pin::set(&cap, &mut pins, JS4, b"vk-a");
    vk_pin::seal(&cap, &mut pins);
    assert!(vk_pin::is_sealed(&pins));
    assert_eq!(*vk_pin::get(&pins, JS4), b"vk-a");
    shut(sc, pins, cap);
}

#[test, expected_failure(abort_code = 40_030, location = vk_pin)]
fun set_after_seal_aborts_40030() {
    let (sc, mut pins, cap) = open();
    vk_pin::set(&cap, &mut pins, JS4, b"vk-a");
    vk_pin::seal(&cap, &mut pins);
    vk_pin::set(&cap, &mut pins, JS4, b"vk-b");
    shut(sc, pins, cap);
}

#[test, expected_failure(abort_code = 40_030, location = vk_pin)]
fun set_of_an_unpinned_id_after_seal_aborts_40030() {
    let (sc, mut pins, cap) = open();
    vk_pin::seal(&cap, &mut pins);
    vk_pin::set(&cap, &mut pins, JS4, b"vk-a");
    shut(sc, pins, cap);
}

#[test, expected_failure(abort_code = 40_030, location = vk_pin)]
fun set_of_an_unknown_id_after_seal_aborts_40030() {
    let (sc, mut pins, cap) = open();
    vk_pin::seal(&cap, &mut pins);
    vk_pin::set(&cap, &mut pins, 5, b"vk-a");
    shut(sc, pins, cap);
}

#[test, expected_failure(abort_code = 40_031, location = vk_pin)]
fun an_unknown_id_aborts_40031() {
    let (sc, mut pins, cap) = open();
    vk_pin::set(&cap, &mut pins, 5, b"vk-a");
    shut(sc, pins, cap);
}

/// Kind 17 is ReclaimColl (reply A3 1g).
#[test]
fun kind_17_can_be_set() {
    let (sc, mut pins, cap) = open();
    vk_pin::set(&cap, &mut pins, 17, b"vk-a");
    assert_eq!(*vk_pin::get(&pins, 17), b"vk-a");
    shut(sc, pins, cap);
}

#[test, expected_failure(abort_code = 40_031, location = vk_pin)]
fun id_zero_aborts_40031() {
    let (sc, mut pins, cap) = open();
    vk_pin::set(&cap, &mut pins, 0, b"vk-a");
    shut(sc, pins, cap);
}

#[test, expected_failure(abort_code = 40_032, location = vk_pin)]
fun an_empty_vk_aborts_40032() {
    let (sc, mut pins, cap) = open();
    vk_pin::set(&cap, &mut pins, JS4, vector[]);
    shut(sc, pins, cap);
}

#[test, expected_failure(abort_code = 40_033, location = vk_pin)]
fun get_on_a_missing_id_aborts_40033() {
    let (sc, mut pins, cap) = open();
    vk_pin::set(&cap, &mut pins, JS4, b"vk-a");
    vk_pin::get(&pins, 11);
    shut(sc, pins, cap);
}

#[test, expected_failure(abort_code = 40_033, location = vk_pin)]
fun get_on_an_unknown_id_aborts_40033() {
    let (sc, pins, cap) = open();
    vk_pin::get(&pins, 5);
    shut(sc, pins, cap);
}

#[test, expected_failure(abort_code = 40_034, location = vk_pin)]
fun a_second_seal_aborts_40034() {
    let (sc, mut pins, cap) = open();
    vk_pin::seal(&cap, &mut pins);
    vk_pin::seal(&cap, &mut pins);
    shut(sc, pins, cap);
}
