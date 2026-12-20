/// Localnet gas stubs for SP-07. Each entry verifies one real skeleton Groth16 proof
/// (VK prepared once onto the shared board, as a production package stores a PVK)
/// and recomputes the Poseidon folds the real entry would recompute.
/// Table inserts stand in for pair inserts: two dynamic fields, not a depth-20 tree
/// and not a loan object. Object-storage gas of the real rooms is not measured here.
module essey_v3_spikes::gas;

use essey_v3_spikes::fixtures;
use sui::groth16::{Self, PreparedVerifyingKey};
use sui::poseidon::poseidon_bn254;
use sui::table::{Self, Table};

const E_BAD_PROOF: u64 = 1;

public struct Board has key {
    id: UID,
    acc: u256,
    pairs: Table<u256, u256>,
    pvk_item_claim: PreparedVerifyingKey,
    pvk_fee_lane: PreparedVerifyingKey,
    pvk_deposit: PreparedVerifyingKey,
    pvk_reclaim: PreparedVerifyingKey,
    pvk_health_liq: PreparedVerifyingKey,
    pvk_coll_lock: PreparedVerifyingKey,
    pvk_lock_bid: PreparedVerifyingKey,
    pvk_js4: PreparedVerifyingKey,
    pvk_loan_offer: PreparedVerifyingKey,
    pvk_loan_repay: PreparedVerifyingKey,
    pvk_sale_settle: PreparedVerifyingKey,
    pvk_loan_settle: PreparedVerifyingKey,
    pvk_loan_refi: PreparedVerifyingKey,
}

fun init(ctx: &mut TxContext) {
    let bn = &groth16::bn254();
    transfer::share_object(Board {
        id: object::new(ctx),
        acc: 0,
        pairs: table::new(ctx),
        pvk_item_claim: groth16::prepare_verifying_key(bn, &fixtures::vk_item_claim()),
        pvk_fee_lane: groth16::prepare_verifying_key(bn, &fixtures::vk_fee_lane()),
        pvk_deposit: groth16::prepare_verifying_key(bn, &fixtures::vk_deposit()),
        pvk_reclaim: groth16::prepare_verifying_key(bn, &fixtures::vk_reclaim()),
        pvk_health_liq: groth16::prepare_verifying_key(bn, &fixtures::vk_health_liq()),
        pvk_coll_lock: groth16::prepare_verifying_key(bn, &fixtures::vk_coll_lock()),
        pvk_lock_bid: groth16::prepare_verifying_key(bn, &fixtures::vk_lock_bid()),
        pvk_js4: groth16::prepare_verifying_key(bn, &fixtures::vk_js4()),
        pvk_loan_offer: groth16::prepare_verifying_key(bn, &fixtures::vk_loan_offer()),
        pvk_loan_repay: groth16::prepare_verifying_key(bn, &fixtures::vk_loan_repay()),
        pvk_sale_settle: groth16::prepare_verifying_key(bn, &fixtures::vk_sale_settle()),
        pvk_loan_settle: groth16::prepare_verifying_key(bn, &fixtures::vk_loan_settle()),
        pvk_loan_refi: groth16::prepare_verifying_key(bn, &fixtures::vk_loan_refi()),
    });
}

fun verify(pvk: &PreparedVerifyingKey, pubs: vector<u8>, proof: vector<u8>) {
    assert!(
        groth16::verify_groth16_proof(
            &groth16::bn254(),
            pvk,
            &groth16::public_proof_inputs_from_bytes(pubs),
            &groth16::proof_points_from_bytes(proof),
        ),
        E_BAD_PROOF,
    );
}

fun fold(n: u64, salt: u256): u256 {
    let mut xs = vector[];
    let mut i = 0;
    while (i < n) {
        vector::push_back(&mut xs, salt * 1000 + (i as u256));
        i = i + 1;
    };
    poseidon_bn254(&xs)
}

fun insert_pair(board: &mut Board, left: u256, right: u256) {
    let h = poseidon_bn254(&vector[left, right]);
    table::add(&mut board.pairs, h, left);
}

public fun offer(board: &mut Board) {
    verify(&board.pvk_loan_offer, fixtures::pub_loan_offer(), fixtures::proof_loan_offer());
    let h = fold(3, 1);
    board.acc = h + fold(9, 2);
}

public fun settle(board: &mut Board) {
    verify(&board.pvk_loan_settle, fixtures::pub_loan_settle(), fixtures::proof_loan_settle());
    let h1 = fold(16, 1);
    let h2 = fold(16, 2);
    let h3 = fold(8, 3);
    let h4 = fold(5, 4);
    let h5 = fold(7, 5);
    insert_pair(board, h1, h2);
    insert_pair(board, h3, h4);
    board.acc = h1 + h5;
}

public fun repay(board: &mut Board) {
    verify(&board.pvk_loan_repay, fixtures::pub_loan_repay(), fixtures::proof_loan_repay());
    board.acc = fold(8, 1);
}

public fun reclaim(board: &mut Board) {
    verify(&board.pvk_reclaim, fixtures::pub_reclaim(), fixtures::proof_reclaim());
    board.acc = fold(16, 1);
}

public fun open(board: &mut Board) {
    verify(&board.pvk_health_liq, fixtures::pub_health_liq(), fixtures::proof_health_liq());
    board.acc = fold(8, 1);
}

public fun coll_lock(board: &mut Board) {
    verify(&board.pvk_coll_lock, fixtures::pub_coll_lock(), fixtures::proof_coll_lock());
    board.acc = fold(7, 1);
}

public fun health_heartbeat(board: &mut Board) {
    verify(&board.pvk_health_liq, fixtures::pub_health_liq(), fixtures::proof_health_liq());
    let h = fold(16, 2);
    let h2 = fold(8, 3);
    insert_pair(board, h, h2);
    board.acc = h;
}

public fun health_topup(board: &mut Board) {
    verify(&board.pvk_health_liq, fixtures::pub_health_liq(), fixtures::proof_health_liq());
    let h = fold(16, 4);
    let h2 = fold(8, 5);
    insert_pair(board, h, h2);
    board.acc = h;
}

public fun health_liquidate(board: &mut Board) {
    verify(&board.pvk_health_liq, fixtures::pub_health_liq(), fixtures::proof_health_liq());
    let h1 = fold(16, 6);
    let h2 = fold(8, 7);
    let h3 = fold(8, 8);
    insert_pair(board, h1, h2);
    insert_pair(board, h2, h3);
    board.acc = h1 + h3;
}

public fun health_default(board: &mut Board) {
    verify(&board.pvk_health_liq, fixtures::pub_health_liq(), fixtures::proof_health_liq());
    let h1 = fold(16, 9);
    let h2 = fold(8, 10);
    let h3 = fold(8, 11);
    insert_pair(board, h1, h2);
    insert_pair(board, h2, h3);
    board.acc = h1 + h3;
}

public fun health_release(board: &mut Board) {
    verify(&board.pvk_health_liq, fixtures::pub_health_liq(), fixtures::proof_health_liq());
    let h = fold(16, 12);
    let h2 = fold(8, 13);
    insert_pair(board, h, h2);
    board.acc = h;
}

public fun health_fault(board: &mut Board) {
    verify(&board.pvk_health_liq, fixtures::pub_health_liq(), fixtures::proof_health_liq());
    let h1 = fold(16, 14);
    let h2 = fold(8, 15);
    let h3 = fold(8, 16);
    insert_pair(board, h1, h2);
    insert_pair(board, h2, h3);
    board.acc = h1 + h3;
}

public fun bid(board: &mut Board) {
    verify(&board.pvk_lock_bid, fixtures::pub_lock_bid(), fixtures::proof_lock_bid());
    board.acc = fold(7, 1) + fold(2, 2);
}

public fun finish(board: &mut Board) {
    verify(&board.pvk_sale_settle, fixtures::pub_sale_settle(), fixtures::proof_sale_settle());
    let h1 = fold(16, 1);
    let h2 = fold(16, 2);
    let h3 = fold(8, 3);
    let h4 = fold(8, 4);
    insert_pair(board, h1, h2);
    board.acc = h3 + h4;
}

public fun sale_reclaim(board: &mut Board) {
    verify(&board.pvk_reclaim, fixtures::pub_reclaim(), fixtures::proof_reclaim());
    board.acc = fold(16, 20);
}

/// Stand-in second verify for packed PTBs whose real partner is membership (kind 30),
/// which is not in the SP-03 circuit list. The proof is the fee_lane skeleton.
public fun pass_stub(board: &mut Board) {
    verify(&board.pvk_fee_lane, fixtures::pub_fee_lane(), fixtures::proof_fee_lane());
    board.acc = fold(5, 21);
}

public fun deposit(board: &mut Board) {
    verify(&board.pvk_deposit, fixtures::pub_deposit(), fixtures::proof_deposit());
    board.acc = fold(7, 22);
}

public fun transfer(board: &mut Board) {
    verify(&board.pvk_js4, fixtures::pub_js4(), fixtures::proof_js4());
    board.acc = fold(5, 23) + fold(8, 24);
}

public fun settle_refi(board: &mut Board) {
    verify(&board.pvk_loan_refi, fixtures::pub_loan_refi(), fixtures::proof_loan_refi());
    let h1 = fold(16, 25);
    let h2 = fold(16, 26);
    insert_pair(board, h1, h2);
    board.acc = h1 + fold(10, 27);
}

public fun item_claim(board: &mut Board) {
    verify(&board.pvk_item_claim, fixtures::pub_item_claim(), fixtures::proof_item_claim());
    board.acc = fold(3, 28);
}
