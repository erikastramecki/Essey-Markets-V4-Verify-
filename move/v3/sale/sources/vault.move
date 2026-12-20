/// The item vault (C §9.2): the object, its creation by `sale_room::open`, the functions `sale_room`
/// calls, and the claim by ItemClaim proof.
module essey_v3_sale::vault;

use essey_v3_config::domains;
use essey_v3_sale::rows;
use essey_v3_sale::sale_vk;
use sui::event;

const E_CLAIM_NOT_SET: u64 = 44_101;
const E_CLAIMED: u64 = 44_102;
const E_BAD_PROOF: u64 = 44_103;

public struct ItemVault<T: key + store> has key {
    id: UID,
    room_id: ID,
    /// `roomField` of ItemClaim: the room's `sale_key`, not a field of `room_id` (E-2, E-34).
    room_field: u256,
    item: Option<T>,
    claim: Option<u256>,
}

public struct VaultUpdated has copy, drop { id: ID }

/// Once: `fill` aborts when a claim is already set.
public(package) fun set_claim<T: key + store>(v: &mut ItemVault<T>, c: u256) { v.claim.fill(c) }

public(package) fun room_of<T: key + store>(v: &ItemVault<T>): ID { v.room_id }

public fun claim_of<T: key + store>(v: &ItemVault<T>): Option<u256> { v.claim }

/// `sale_room::open` only: the vault of a new room, shared at once.
public(package) fun create<T: key + store>(
    room_id: ID,
    room_field: u256,
    item: T,
    ctx: &mut TxContext,
) {
    let v = ItemVault {
        id: object::new(ctx), room_id, room_field, item: option::some(item), claim: option::none(),
    };
    transfer::share_object(v);
}

/// Anyone holding the claim secret, relayed or not. The proof binds `recipient` and `relayer`
/// through `domains::addr_field` (C §9.2 spec note). One vault holds one item, so the emptied
/// `item` is the only replay guard: `nullifier` is a public input and is not stored.
public fun claim<T: key + store>(
    v: &mut ItemVault<T>,
    proof: vector<u8>,
    nullifier: u256,
    recipient: address,
    relayer: address,
) {
    assert!(v.claim.is_some(), E_CLAIM_NOT_SET);
    assert!(v.item.is_some(), E_CLAIMED);
    let h_ctx = rows::fold_item_ctx(
        v.room_field,
        domains::addr_field(recipient),
        domains::addr_field(relayer),
    );
    let publics = rows::public_inputs_bytes(vector[*v.claim.borrow(), nullifier, h_ctx]);
    assert!(sale_vk::verify_item_claim(publics, proof), E_BAD_PROOF);
    transfer::public_transfer(v.item.extract(), recipient);
    event::emit(VaultUpdated { id: v.id.to_inner() });
}

#[test_only]
public fun new_for_testing<T: key + store>(
    room_id: ID,
    room_field: u256,
    item: T,
    ctx: &mut TxContext,
): ItemVault<T> {
    ItemVault {
        id: object::new(ctx), room_id, room_field, item: option::some(item), claim: option::none(),
    }
}

#[test_only]
public fun holds_item_for_testing<T: key + store>(v: &ItemVault<T>): bool { v.item.is_some() }

#[test_only]
public fun abort_codes_for_testing(): vector<u64> {
    vector[E_CLAIM_NOT_SET, E_CLAIMED, E_BAD_PROOF]
}
