/// D4 (Seal key ids) and D5 (a read is never an action). `<name>_pre` writes out the bytes each key id hashes;
/// `<name>_spec` says the id is blake2b256 of exactly those bytes and how long they are; the `_bound` specs say equal
/// bytes have equal arguments. Nothing here assumes anything about blake2b or Poseidon.
module essey_v4_seal_specs::key_ids;

use essey_v4::digests;
use essey_v4::domains;
use essey_v4::outer;
use essey_v4::seal_policy;
use sui::bcs;
use sui::hash::blake2b256;
use sui::poseidon::poseidon_bn254;

#[mode(spec), ext(spec_only)]
use prover::prover::{ensures, requires};

#[ext(pure)]
fun request_pre(leaf: u256, market: ID): vector<u8> {
    let mut b = b"ess4/req";
    b.append(bcs::to_bytes(&market));
    b.append(bcs::to_bytes(&leaf));
    b
}

#[ext(pure)]
fun keeper_pre(leaf: u256): vector<u8> {
    let mut b = b"ess4/kpr";
    b.append(bcs::to_bytes(&leaf));
    b
}

#[ext(pure)]
fun ctx2_input(
    h_dir_ab: u256,
    h_dir_ba: u256,
    now_s: u64,
    grid_start_s: u64,
    ext: u256,
    slot: u256,
    keeper_x: u256,
    keeper_y: u256,
    h1: u256,
    fault_root: u256,
): vector<u256> {
    vector[
        122646705062530213699942450, h_dir_ab, h_dir_ba, now_s as u256, grid_start_s as u256, ext, slot, keeper_x,
        keeper_y, h1, fault_root, 0,
    ]
}

#[mode(spec), ext(spec(prove, target = essey_v4::seal_policy::request_key_id))]
fun request_key_id_spec(leaf: u256, market: ID): vector<u8> {
    let id = seal_policy::request_key_id(leaf, market);
    let pre = request_pre(leaf, market);
    ensures(id == blake2b256(&pre));
    ensures(pre.length() == 72);
    id
}

#[mode(spec), ext(spec(prove, target = essey_v4::outer::keeper_key_id))]
fun keeper_key_id_spec(leaf: u256): vector<u8> {
    let id = outer::keeper_key_id(leaf);
    let pre = keeper_pre(leaf);
    ensures(id == blake2b256(&pre));
    ensures(pre.length() == 40);
    id
}

#[mode(spec), ext(spec(prove))]
fun request_pre_bound_spec(leaf: u256, market: ID, leaf2: u256, market2: ID) {
    requires(request_pre(leaf, market) == request_pre(leaf2, market2));
    ensures(leaf == leaf2 && market == market2);
}

#[mode(spec), ext(spec(prove))]
fun keeper_pre_bound_spec(leaf: u256, leaf2: u256) {
    requires(keeper_pre(leaf) == keeper_pre(leaf2));
    ensures(leaf == leaf2);
}

/// A request key id and a keeper key id never hash the same bytes.
#[mode(spec), ext(spec(prove))]
fun request_is_not_keeper_spec(leaf: u256, market: ID, leaf2: u256) {
    ensures(request_pre(leaf, market) != keeper_pre(leaf2));
}

/// D5: `slot` is the seventh `hCtx` input.
#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::digests::ctx2))]
fun ctx2_slot_spec(
    h_dir_ab: u256,
    h_dir_ba: u256,
    now_s: u64,
    grid_start_s: u64,
    ext: u256,
    slot: u256,
    keeper_x: u256,
    keeper_y: u256,
    h1: u256,
    fault_root: u256,
): u256 {
    let h = digests::ctx2(h_dir_ab, h_dir_ba, now_s, grid_start_s, ext, slot, keeper_x, keeper_y, h1, fault_root);
    let input = ctx2_input(h_dir_ab, h_dir_ba, now_s, grid_start_s, ext, slot, keeper_x, keeper_y, h1, fault_root);
    ensures(h == poseidon_bn254(&input));
    ensures(input[6] == slot);
    h
}

/// D5: the keeper read's slot is not 0, so its `hCtx` input differs from the input of any call made with slot 0,
/// whatever the other nine arguments are.
#[mode(spec), ext(spec(prove))]
fun read_is_not_action_spec(
    h_dir_ab: u256,
    h_dir_ba: u256,
    now_s: u64,
    grid_start_s: u64,
    ext: u256,
    keeper_x: u256,
    keeper_y: u256,
    h1: u256,
    fault_root: u256,
    h_dir_ab2: u256,
    h_dir_ba2: u256,
    now_s2: u64,
    grid_start_s2: u64,
    ext2: u256,
    keeper_x2: u256,
    keeper_y2: u256,
    h12: u256,
    fault_root2: u256,
) {
    let read = ctx2_input(
        h_dir_ab, h_dir_ba, now_s, grid_start_s, ext, domains::dom_v4kread(), keeper_x, keeper_y, h1, fault_root,
    );
    let action = ctx2_input(
        h_dir_ab2, h_dir_ba2, now_s2, grid_start_s2, ext2, 0, keeper_x2, keeper_y2, h12, fault_root2,
    );
    ensures(domains::dom_v4kread() != 0);
    ensures(read != action);
}
