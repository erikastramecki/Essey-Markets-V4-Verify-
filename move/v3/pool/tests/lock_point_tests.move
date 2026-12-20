/// `lock::lock4` and `membership::valid_point`, the two helpers `sale_room` and `loan` share (design decision 0176 § 0224 (A)).
#[test_only]
module privacy_v3::lock_point_tests;

use essey_v3_config::domains;
use privacy_v3::lock;
use privacy_v3::membership;
use std::unit_test::assert_eq;

/// The LoanOffer `main` case (`circuits/v3/loan_offer/gen-move-fixtures.mjs:122-124`): the lock field of loan key 0x1234
/// round 0 (`ref.mjs:86-88`), lender key Poseidon1(44), ns 45, principal 950_000, b 46, and the lock its proof outputs
/// (`move/v3/loan/tests/loan_offer_fixtures.move:23`).
const FIELD: u256 = 17859602779857891486182477985885149118528467787274088500271736049029859805905;
const PK: u256 = 944210591924524960699367252385025357816569597760145946972314960597502103370;
const LOCK: u256 = 11152548732031343987015262952643541428292150527481171702872871300226583905037;

/// circomlib Base8 (`scripts/v3/spikes/crypto.mjs:73`).
const B8X: u256 = 5299619240641551281634865583518297030282874472190772894086521144482721001553;
const B8Y: u256 = 16950150798460657717958625567821834550301663161624707787222815936182638968203;
/// (Y0X, 0) is on the curve: Y0X² = 1/168700 mod R.
const Y0X: u256 = 2957874849018779266517920829765869116077630550401372566248359756137677864698;

#[test]
fun lock4_is_the_circuit_s_lock_of_the_loan_offer_main_case() {
    assert_eq!(lock::lock4(FIELD, PK, 45, 950_000, 46), LOCK);
}

#[test]
fun base8_its_negation_and_a_point_with_y_0_are_valid() {
    assert!(membership::valid_point(B8X, B8Y));
    assert!(membership::valid_point(domains::r() - B8X, B8Y));
    assert!(membership::valid_point(Y0X, 0));
}

#[test]
fun the_identity_is_on_the_curve_and_not_valid() {
    assert!(membership::on_curve_for_testing(0, 1));
    assert!(!membership::valid_point(0, 1));
}

/// x + R is the same point mod R, so `on_curve` alone takes each of these.
#[test]
fun a_coordinate_at_or_past_r_is_not_valid() {
    let r = domains::r();
    let pts = vector[vector[B8X + r, B8Y], vector[B8X, B8Y + r], vector[r, 1], vector[Y0X, r]];
    pts.do!(|q| {
        assert!(membership::on_curve_for_testing(q[0], q[1]));
        assert!(!membership::valid_point(q[0], q[1]));
    });
}

#[test]
fun an_off_curve_point_is_not_valid() {
    assert!(!membership::on_curve_for_testing(B8X, B8Y + 1));
    assert!(!membership::valid_point(B8X, B8Y + 1));
    assert!(!membership::valid_point(0, 0));
}
