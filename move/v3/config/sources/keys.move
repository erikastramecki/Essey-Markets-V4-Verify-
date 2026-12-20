/// One registry for `loan_key` and `sale_key` (E-34).
/// MED-1: a caller passes `&UID` of the object it holds, and a witness value from an allow-listed
/// module. A raw object id is not an argument, so a third party cannot bind someone else's loan or sale.
/// Registering a key twice aborts `E_KEY_USED` (40_021). A key of 0, or a key at or above the field
/// modulus, aborts `E_FIELD` (40_022). Design decision Nov 10: key 0 rejected. A witness that was not
/// `allow`'d aborts `E_WITNESS` (40_023).
module essey_v3_config::keys;

use essey_v3_config::domains;
use std::type_name::{Self, TypeName};
use sui::address;
use sui::table::{Self, Table};
use sui::vec_set::{Self, VecSet};

const E_KEY_USED: u64 = 40_021;
const E_FIELD: u64 = 40_022;
const E_WITNESS: u64 = 40_023;
const E_ITEM_SYSTEM_PACKAGE: u64 = 40_024;

const KIND_LOAN: u8 = 1;
const KIND_SALE: u8 = 2;

public struct KeyAdminCap has key, store { id: UID }

public struct KeyRegistry has key {
    id: UID,
    used: Table<u256, Binding>,
    allowed: VecSet<TypeName>,
    /// Item types `sale_room::open` takes. Empty at publish: an unlisted type is refused (0153 §6).
    items: VecSet<TypeName>,
}

public struct Binding has copy, drop, store {
    kind: u8,
    object: ID,
}

fun init(ctx: &mut TxContext) {
    transfer::share_object(KeyRegistry {
        id: object::new(ctx),
        used: table::new(ctx),
        allowed: vec_set::empty(),
        items: vec_set::empty(),
    });
    transfer::public_transfer(KeyAdminCap { id: object::new(ctx) }, ctx.sender());
}

/// Names a module that may register. The witness struct is packed only in the module that declares it.
public fun allow<W: drop>(_cap: &KeyAdminCap, reg: &mut KeyRegistry) {
    let w = type_name::with_defining_ids<W>();
    if (!vec_set::contains(&reg.allowed, &w)) vec_set::insert(&mut reg.allowed, w);
}

/// Lists `T` as a sale item. The chain reads `T`'s name and nothing inside it: a field, a dynamic
/// field under its `UID`, or an upgrade of its package can carry a `Coin` that no name shows
/// (design decision 0153 §6 Q4). The cap holder reads `T`'s package before this call.
public fun allow_item<T: key + store>(_cap: &KeyAdminCap, reg: &mut KeyRegistry) {
    assert!(!system_item<T>(), E_ITEM_SYSTEM_PACKAGE);
    let t = type_name::with_original_ids<T>();
    if (!reg.items.contains(&t)) reg.items.insert(t);
}

/// For opens after this call: no room or vault reads the list once it is open.
public fun deny_item<T: key + store>(_cap: &KeyAdminCap, reg: &mut KeyRegistry) {
    let t = type_name::with_original_ids<T>();
    if (reg.items.contains(&t)) reg.items.remove(&t);
}

public fun register_loan<W: drop>(reg: &mut KeyRegistry, key: u256, uid: &UID, w: W) {
    register(reg, key, KIND_LOAN, uid, w);
}

public fun register_sale<W: drop>(reg: &mut KeyRegistry, key: u256, uid: &UID, w: W) {
    register(reg, key, KIND_SALE, uid, w);
}

public fun contains(reg: &KeyRegistry, key: u256): bool {
    table::contains(&reg.used, key)
}

public fun bound(reg: &KeyRegistry, key: u256): (u8, ID) {
    let b = table::borrow(&reg.used, key);
    (b.kind, b.object)
}

public fun allowed<W: drop>(reg: &KeyRegistry): bool {
    vec_set::contains(&reg.allowed, &type_name::with_defining_ids<W>())
}

/// `sale_room::open` refuses these too, so the write and the read fail closed alike (design decision 0158 §0196).
public fun system_item<T: key + store>(): bool { system_package(type_name::original_id<T>()) }

/// The Sui framework, `sui_system`, the Sui Bridge (design decision 0161) and DeepBook: `Coin`, the coin caps, the stock containers, `StakedSui`.
fun system_package(package: address): bool { package == @0x2 || package == @0x3 || package == @0xb || package == @0xdee9 }

public fun item_allowed<T: key + store>(reg: &KeyRegistry): bool {
    reg.items.contains(&type_name::with_original_ids<T>())
}

public fun kind_loan(): u8 { KIND_LOAN }

public fun kind_sale(): u8 { KIND_SALE }

/// `object::id_from_address(address::from_u256(key))`. Passes scope to this id.
public fun id_of_key(key: u256): ID {
    object::id_from_address(address::from_u256(key))
}

fun register<W: drop>(reg: &mut KeyRegistry, key: u256, kind: u8, uid: &UID, _w: W) {
    assert!(vec_set::contains(&reg.allowed, &type_name::with_defining_ids<W>()), E_WITNESS);
    assert!(key != 0 && key < domains::r(), E_FIELD);
    assert!(!table::contains(&reg.used, key), E_KEY_USED);
    table::add(&mut reg.used, key, Binding { kind, object: object::uid_to_inner(uid) });
}

#[test_only]
public fun init_for_testing(ctx: &mut TxContext) { init(ctx) }

#[test_only]
public fun codes_for_testing(): (u64, u64, u64, u64) { (E_KEY_USED, E_FIELD, E_WITNESS, E_ITEM_SYSTEM_PACKAGE) }

#[test_only]
public fun system_package_for_testing(package: address): bool { system_package(package) }

#[test_only]
public fun items_len_for_testing(reg: &KeyRegistry): u64 { reg.items.length() }
