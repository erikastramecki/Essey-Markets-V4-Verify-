/// Poseidon folds, one function per digest (C §9.1). Each mirrors the circuit that outputs the
/// digest: `circuits/v3/{sale_settle,item_claim}`.
module essey_v3_sale::rows;

use essey_v3_config::domains;
use sui::bcs;
use sui::hash::keccak256;
use sui::poseidon::poseidon_bn254;

/// SaleSettle's VERSION (Z1 freeze §3.5; 3 in R1).
const VERSION: u256 = 4;
/// Answer sheet P, A2: SaleSettle funds no relayer fee, so its hCtx carries relayer @0x0 and fee 0.
/// Neither is a parameter of `fold_settle_ctx`.
const SETTLE_RELAYER: address = @0x0;
const SETTLE_RELAYER_FEE: u256 = 0;

/// `hCtx = Poseidon8(VERSION, posted, sellerC, fee_commit, roomField, relayerField, relayer_fee, encHash)`.
/// `enc_hash` covers the ciphertexts `finish` inserts, so a proof made for other ciphertexts fails
/// `verify` (design decision 0003 item 1).
public fun fold_settle_ctx(
    posted_commit: u256,
    seller_commit: u256,
    fee_commit: u256,
    room_field: u256,
    enc_hash: u256,
): u256 {
    poseidon_bn254(&vector[
        VERSION, posted_commit, seller_commit, fee_commit, room_field, domains::addr_field(SETTLE_RELAYER),
        SETTLE_RELAYER_FEE, enc_hash,
    ])
}

/// `hOut = Poseidon8(sellerOut, fee_note, changeNote, itemClaimC, pad, ephX, ephY, fee_ct)` (freeze §3.5).
public fun fold_settle_out(
    seller_out: u256,
    fee_out: u256,
    change: u256,
    item_claim: u256,
    pad: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
): u256 {
    poseidon_bn254(&vector[seller_out, fee_out, change, item_claim, pad, eph_x, eph_y, fee_ct])
}

/// `keccak256(bcs(encs)) mod r`, the digest read big-endian, over the ciphertexts in the order
/// `room_apply` takes them. The same function as `essey_v3::rows::enc_hash`.
public fun enc_hash(encs: &vector<vector<u8>>): u256 {
    sui::address::from_bytes(keccak256(&bcs::to_bytes(encs))).to_u256() % domains::r()
}

/// ItemClaim `hCtx = Poseidon3(roomField, recipientField, relayerField)`.
public fun fold_item_ctx(room_field: u256, recipient_field: u256, relayer_field: u256): u256 {
    poseidon_bn254(&vector[room_field, recipient_field, relayer_field])
}

/// 32 bytes little-endian each, in the circuit's public order.
public fun public_inputs_bytes(xs: vector<u256>): vector<u8> {
    let mut out = vector[];
    xs.do!(|x| out.append(bcs::to_bytes(&x)));
    out
}
