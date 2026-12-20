/// Verifying keys by global verifier kind (MASTER 2.3). `seal` is one-way: a sealed pin never changes.
module essey_v3_config::vk_pin;

use sui::table::{Self, Table};

const E_SEALED: u64 = 40_030;
const E_BAD_CIRCUIT: u64 = 40_031;
const E_EMPTY_VK: u64 = 40_032;
const E_NO_VK: u64 = 40_033;
const E_ALREADY_SEALED: u64 = 40_034;

const CIRCUIT_IDS: vector<u8> = vector[1, 2, 3, 4, 10, 11, 12, 13, 14, 15, 16, 17, 20, 30];

public struct VkAdminCap has key, store { id: UID }

public struct VkPins has key {
    id: UID,
    sealed: bool,
    vks: Table<u8, vector<u8>>,
}

fun init(ctx: &mut TxContext) {
    transfer::share_object(VkPins { id: object::new(ctx), sealed: false, vks: table::new(ctx) });
    transfer::public_transfer(VkAdminCap { id: object::new(ctx) }, ctx.sender());
}

public fun set(_: &VkAdminCap, pins: &mut VkPins, circuit_id: u8, vk: vector<u8>) {
    assert!(!pins.sealed, E_SEALED);
    assert!(is_known(circuit_id), E_BAD_CIRCUIT);
    assert!(!vk.is_empty(), E_EMPTY_VK);
    if (pins.vks.contains(circuit_id)) {
        *pins.vks.borrow_mut(circuit_id) = vk;
    } else {
        pins.vks.add(circuit_id, vk);
    }
}

public fun seal(_: &VkAdminCap, pins: &mut VkPins) {
    assert!(!pins.sealed, E_ALREADY_SEALED);
    pins.sealed = true;
}

public fun get(pins: &VkPins, circuit_id: u8): &vector<u8> {
    assert!(pins.vks.contains(circuit_id), E_NO_VK);
    pins.vks.borrow(circuit_id)
}

public fun is_set(pins: &VkPins, circuit_id: u8): bool {
    pins.vks.contains(circuit_id)
}

public fun is_sealed(pins: &VkPins): bool { pins.sealed }

fun is_known(circuit_id: u8): bool {
    let known = CIRCUIT_IDS;
    known.contains(&circuit_id)
}

#[test_only]
public fun init_for_testing(ctx: &mut TxContext) { init(ctx) }

#[test_only]
public fun circuit_ids_for_testing(): vector<u8> { CIRCUIT_IDS }
