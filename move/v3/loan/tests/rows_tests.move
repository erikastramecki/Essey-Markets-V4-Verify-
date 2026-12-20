/// Z1 folds against values computed in node from circomlibjs Poseidon with the field orders of the Z1 circuits
/// (lane C1 `loan_settle.circom:221-251`, `loan_refi.circom:264-281`; lane C3 `reclaim.circom:130-146`; lane C4
/// `reclaim_coll.circom:111-128`, `coll_lock.circom` hOut; `circuits/v3/ref/terms2.mjs` `termsOuter`). Inputs are
/// `1000 + i`; the script is the lane L scratch file `vectors.mjs`.
#[test_only]
module essey_v3::rows_tests;

use essey_v3::rows;
use essey_v3_config::domains;
use std::unit_test::assert_eq;

const NOW_S: u64 = 1_794_000_300;

fun x(i: u256): u256 { 1000 + i }

#[test]
fun fold_a2_ctx_matches_the_reference() {
    let h = rows::fold_a2_ctx(x(1), x(2), NOW_S, x(3), 2, x(4), x(5));
    assert_eq!(h, 11856540129183424388003563606411787089559459730221228477062477056938736575908);
}

#[test]
fun fold_a2_out_matches_the_reference() {
    let h = rows::fold_a2_out(x(1), x(2), x(3), x(4), x(5));
    assert_eq!(h, 1346548390222183051318338658152783634868874572821932045332448875115950320244);
}

#[test]
fun fold_a6_ctx_matches_the_reference() {
    let h = rows::fold_a6_ctx(x(1), x(2), NOW_S, x(3), 2, x(4));
    assert_eq!(h, 13759103824378408243613383451026662453939871370080000921929596408146505778667);
}

#[test]
fun fold_a6_out_matches_the_reference() {
    let h = rows::fold_a6_out(x(1), x(2), x(3), x(4), x(5));
    assert_eq!(h, 20826736230614784757594321180687904216165981650575718089432898458460637108236);
}

#[test]
fun fold_reclaim_ctx_matches_the_reference_with_version_4_and_now_s() {
    let h = rows::fold_reclaim_ctx(x(1), x(2), 7, NOW_S, x(3));
    assert_eq!(h, 9530852031849821204403848805208966604840860502002291097799887333219592683522);
    assert!(rows::fold_reclaim_ctx(x(1), x(2), 7, NOW_S + 15, x(3)) != h);
}

#[test]
fun fold_reclaim_out_matches_the_reference() {
    let h = rows::fold_reclaim_out(x(1), x(2), x(3), x(4), x(5), x(6), x(7));
    assert_eq!(h, 12802809428217721982108529922800712928500376526879590933004053248697162260712);
}

#[test]
fun fold_reclaim_coll_out_matches_the_reference() {
    let h = rows::fold_reclaim_coll_out(x(1), x(2), x(3), x(4));
    assert_eq!(h, 7236744451438881365910448783898042564822129521795636671378264544138879630151);
}

#[test]
fun fold_reclaim_coll_ctx_matches_the_reference_with_relayer_zero() {
    assert_eq!(
        domains::addr_field(@0x0),
        18569430475105882587588266137607568536673111973893317399460219858819262702947,
    );
    let h = rows::fold_reclaim_coll_ctx(x(1), x(2), x(3), x(4), x(5), x(6));
    assert_eq!(h, 3125253469338663065643617741514388690454642466342778470278292491699560180418);
}

#[test]
fun fold_coll_lock_out_matches_the_reference() {
    let h = rows::fold_coll_lock_out(x(1), x(2), x(3), x(4));
    assert_eq!(h, 11843627210775710099351132293252413080592752633927138967406597796225406325785);
}

#[test]
fun public_inputs_bytes_are_32_bytes_little_endian_each() {
    let b = rows::public_inputs_bytes(vector[1, 256]);
    assert_eq!(b.length(), 64);
    assert!(b[0] == 1 && b[32] == 0 && b[33] == 1);
}

#[test, expected_failure(abort_code = 42_026, location = essey_v3::rows)]
fun public_inputs_bytes_of_9_inputs_aborts_42026() {
    rows::public_inputs_bytes(vector[1, 2, 3, 4, 5, 6, 7, 8, 9]);
}
