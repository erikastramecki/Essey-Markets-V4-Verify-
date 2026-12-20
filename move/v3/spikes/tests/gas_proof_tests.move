/// Each skeleton proof verifies under sui::groth16 before any localnet dry-run.
module essey_v3_spikes::gas_proof_tests;

use essey_v3_spikes::fixtures;
use sui::groth16;

fun verifies(vk: vector<u8>, pubs: vector<u8>, proof: vector<u8>): bool {
    let pvk = groth16::prepare_verifying_key(&groth16::bn254(), &vk);
    groth16::verify_groth16_proof(
        &groth16::bn254(),
        &pvk,
        &groth16::public_proof_inputs_from_bytes(pubs),
        &groth16::proof_points_from_bytes(proof),
    )
}

#[test] fun item_claim_verifies() { assert!(verifies(fixtures::vk_item_claim(), fixtures::pub_item_claim(), fixtures::proof_item_claim())); }
#[test] fun fee_lane_verifies() { assert!(verifies(fixtures::vk_fee_lane(), fixtures::pub_fee_lane(), fixtures::proof_fee_lane())); }
#[test] fun deposit_verifies() { assert!(verifies(fixtures::vk_deposit(), fixtures::pub_deposit(), fixtures::proof_deposit())); }
#[test] fun reclaim_verifies() { assert!(verifies(fixtures::vk_reclaim(), fixtures::pub_reclaim(), fixtures::proof_reclaim())); }
#[test] fun health_liq_verifies() { assert!(verifies(fixtures::vk_health_liq(), fixtures::pub_health_liq(), fixtures::proof_health_liq())); }
#[test] fun coll_lock_verifies() { assert!(verifies(fixtures::vk_coll_lock(), fixtures::pub_coll_lock(), fixtures::proof_coll_lock())); }
#[test] fun lock_bid_verifies() { assert!(verifies(fixtures::vk_lock_bid(), fixtures::pub_lock_bid(), fixtures::proof_lock_bid())); }
#[test] fun js4_verifies() { assert!(verifies(fixtures::vk_js4(), fixtures::pub_js4(), fixtures::proof_js4())); }
#[test] fun loan_offer_verifies() { assert!(verifies(fixtures::vk_loan_offer(), fixtures::pub_loan_offer(), fixtures::proof_loan_offer())); }
#[test] fun loan_repay_verifies() { assert!(verifies(fixtures::vk_loan_repay(), fixtures::pub_loan_repay(), fixtures::proof_loan_repay())); }
#[test] fun sale_settle_verifies() { assert!(verifies(fixtures::vk_sale_settle(), fixtures::pub_sale_settle(), fixtures::proof_sale_settle())); }
#[test] fun loan_settle_verifies() { assert!(verifies(fixtures::vk_loan_settle(), fixtures::pub_loan_settle(), fixtures::proof_loan_settle())); }
#[test] fun loan_refi_verifies() { assert!(verifies(fixtures::vk_loan_refi(), fixtures::pub_loan_refi(), fixtures::proof_loan_refi())); }
