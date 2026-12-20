/// M-01 and M-02 for `health` under the Z1 rows (freeze §3.4): `hS` is nine slots with `hP` last, `hA` carries
/// `HEALTH_VERSION` 2, `hD` folds the two dummy nullifiers. Stored rows are `health_fixtures` (lane C2, `cd9218578`,
/// `circuits/v3/health/gen-move-rows.mjs`): each case is `[hS row, hA row, hD row, [hS, hA, hD], hP row]`. No
/// expected value here is computed by Move. The `real_proof_*` tests verify `health_proofs`, one real proof per stored
/// case and so every mode 1 to 7, under the Z1 kind-20 key on rows `health::rows` builds from the kit's market and loan.
#[test_only]
module essey_v3::health_tests;

use essey_v3::entry_kit as kit;
use essey_v3::health::{Self, Rows};
use essey_v3::health_fixtures as fx;
use essey_v3::health_proofs as hp;
use essey_v3::loan::ShieldedLoan;
use essey_v3::tcoll::TCOLL;
use essey_v3::tloan::TLOAN;
use essey_v3_config::domains;
use essey_v3_config::vk_pin;
use essey_v3_market::market::Market;
use std::unit_test::assert_eq;
use sui::hash::blake2b256;
use sui::test_scenario as ts;

/// One generated case: `head` is mode, loan_key, coll_in, commit_in, add_commit, fee_commit, cfg_version,
/// ext_hash, time_s, nonce, p_spot, p_ema, expo (`health_proofs` header).
public struct Proved has copy, drop {
    head: vector<u256>,
    outs: vector<u256>,
    delivery: vector<u256>,
    proof: vector<u8>,
}

fun proved_cases(): vector<Proved> {
    vector[
        Proved {
            head: hp::open_at_ltv_line_head(), outs: hp::open_at_ltv_line_outs(),
            delivery: hp::open_at_ltv_line_delivery(), proof: hp::open_at_ltv_line_proof(),
        },
        Proved {
            head: hp::heartbeat_k1_head(), outs: hp::heartbeat_k1_outs(), delivery: hp::heartbeat_k1_delivery(),
            proof: hp::heartbeat_k1_proof(),
        },
        Proved {
            head: hp::heartbeat_k8_at_line_head(), outs: hp::heartbeat_k8_at_line_outs(),
            delivery: hp::heartbeat_k8_at_line_delivery(), proof: hp::heartbeat_k8_at_line_proof(),
        },
        Proved { head: hp::topup_head(), outs: hp::topup_outs(), delivery: hp::topup_delivery(), proof: hp::topup_proof() },
        Proved {
            head: hp::liquidate_surplus_head(), outs: hp::liquidate_surplus_outs(),
            delivery: hp::liquidate_surplus_delivery(), proof: hp::liquidate_surplus_proof(),
        },
        Proved {
            head: hp::liquidate_capped_head(), outs: hp::liquidate_capped_outs(),
            delivery: hp::liquidate_capped_delivery(), proof: hp::liquidate_capped_proof(),
        },
        Proved {
            head: hp::default_head(), outs: hp::default_outs(), delivery: hp::default_delivery(),
            proof: hp::default_proof(),
        },
        Proved {
            head: hp::release_head(), outs: hp::release_outs(), delivery: hp::release_delivery(),
            proof: hp::release_proof(),
        },
        Proved { head: hp::fault_head(), outs: hp::fault_outs(), delivery: hp::fault_delivery(), proof: hp::fault_proof() },
    ]
}

/// The rows `health::rows` builds for `c`: decimals from the market, risk and keeper rates from the loan.
fun market_rows(m: &Market<TCOLL, TLOAN>, l: &ShieldedLoan<TCOLL, TLOAN>, c: &Proved): Rows {
    let h = &c.head;
    health::rows(
        h[0] as u8, h[1], h[2], h[3], h[4], m, l, h[5], h[6] as u64, h[7], h[8] as u64, h[9] as u64, h[10] as u64,
        h[11] as u64, h[12] as u8, &c.outs, &c.delivery,
    )
}

/// Runs `check` on the kit's market and a BIDDING loan, which stores the market's rates.
macro fun with_market($check: |&Market<TCOLL, TLOAN>, &ShieldedLoan<TCOLL, TLOAN>|) {
    let (mut sc, clock) = kit::begin();
    let l = kit::bidding(&mut sc, &clock, kit::key());
    let m = sc.take_shared<Market<TCOLL, TLOAN>>();
    $check(&m, &l);
    ts::return_shared(m);
    ts::return_shared(l);
    kit::finish(sc, clock);
}

/// A stored case as the arguments `health::rows_for_testing` takes.
public struct Case has copy, drop {
    s: vector<u256>,
    p: vector<u256>,
    outs: vector<u256>,
    delivery: vector<u256>,
    a: vector<u256>,
}

fun case_of(c: &vector<vector<u256>>): Case {
    let a = c[1];
    Case { s: c[0], p: c[4], outs: vector[a[3], a[4], a[5], a[6]], delivery: c[2], a }
}

fun build(c: &Case): Rows {
    let (s, p, a) = (&c.s, &c.p, &c.a);
    health::rows_for_testing(
        s[0] as u8, s[1], s[2], s[3], s[4], p[0] as u8, p[1] as u8, p[2] as u64, p[3] as u64, p[4] as u64, s[5],
        p[5] as u64, s[6] as u64, s[7], p[6] as u64, p[7] as u64, a[0] as u64, a[1] as u64, a[2] as u8, &c.outs,
        &c.delivery,
    )
}

fun stored(c: &vector<vector<u256>>): Rows { build(&case_of(c)) }

fun open(): Case { case_of(&fx::open_at_ltv_line()) }

fun set(xs: vector<u256>, i: u64, v: u256): vector<u256> {
    let mut out = xs;
    *&mut out[i] = v;
    out
}

fun moded(mode: u256, add_commit: u256): Case {
    let mut c = open();
    c.s = set(set(c.s, 0, mode), 4, add_commit);
    c
}

#[test]
fun fold_s_matches_the_nine_stored_cases() {
    fx::all().do!(|c| assert_eq!(health::fold_s(&stored(&c)), c[3][0]));
}

#[test]
fun fold_a_matches_the_nine_stored_cases() {
    fx::all().do!(|c| assert_eq!(health::fold_a(&stored(&c)), c[3][1]));
}

#[test]
fun fold_d_matches_the_nine_stored_cases() {
    fx::all().do!(|c| assert_eq!(health::fold_d(&stored(&c)), c[3][2]));
}

#[test]
fun digests_are_the_three_folds_in_public_order() {
    let c = fx::liquidate_surplus();
    let (h_s, h_a, h_d) = health::digests(&stored(&c));
    assert_eq!(vector[h_s, h_a, h_d], c[3]);
    assert_eq!(fx::all().length(), 9);
}

/// The stored `hP` row is the eight market and time values, and every case folds two distinct non-zero dummies.
#[test]
fun every_stored_case_has_eight_hp_values_and_two_non_zero_dummies() {
    fx::all().do!(|c| {
        assert_eq!(c[4].length(), 8);
        assert_eq!(c[0].length(), 9);
        assert_eq!(c[2].length(), 8);
        assert!(c[2][6] != 0 && c[2][7] != 0 && c[2][6] != c[2][7]);
    });
}

#[test]
fun a_changed_dummy_moves_hd() {
    let mut c = open();
    let before = health::fold_d(&build(&c));
    c.delivery = set(c.delivery, 7, c.delivery[7] + 1);
    assert!(health::fold_d(&build(&c)) != before);
}

#[test]
fun a_changed_hp_value_moves_hs() {
    let mut c = open();
    let before = health::fold_s(&build(&c));
    c.p = set(c.p, 7, c.p[7] + 1);
    assert!(health::fold_s(&build(&c)) != before);
}

#[test, expected_failure(abort_code = 43_102, location = essey_v3::health)]
fun three_outs_abort_43102() {
    let mut c = open();
    c.outs.pop_back();
    build(&c);
}

#[test, expected_failure(abort_code = 43_102, location = essey_v3::health)]
fun five_outs_abort_43102() {
    let mut c = open();
    c.outs.push_back(0);
    build(&c);
}

#[test, expected_failure(abort_code = 43_102, location = essey_v3::health)]
fun seven_delivery_values_abort_43102() {
    let mut c = open();
    c.delivery.pop_back();
    build(&c);
}

#[test, expected_failure(abort_code = 43_102, location = essey_v3::health)]
fun six_delivery_values_as_r1_sent_abort_43102() {
    let mut c = open();
    c.delivery.pop_back();
    c.delivery.pop_back();
    build(&c);
}

#[test, expected_failure(abort_code = 43_102, location = essey_v3::health)]
fun nine_delivery_values_abort_43102() {
    let mut c = open();
    c.delivery.push_back(0);
    build(&c);
}

#[test, expected_failure(abort_code = 43_103, location = essey_v3::health)]
fun an_s_value_of_r_aborts_43103() {
    let mut c = open();
    c.s = set(c.s, 1, domains::r());
    build(&c);
}

#[test, expected_failure(abort_code = 43_103, location = essey_v3::health)]
fun an_out_of_r_aborts_43103() {
    let mut c = open();
    c.outs = set(c.outs, 3, domains::r());
    build(&c);
}

#[test, expected_failure(abort_code = 43_103, location = essey_v3::health)]
fun a_dummy_nullifier_of_r_aborts_43103() {
    let mut c = open();
    c.delivery = set(c.delivery, 7, domains::r());
    build(&c);
}

#[test]
fun the_largest_field_element_is_a_row() {
    let mut c = open();
    c.s = set(c.s, 7, domains::r() - 1);
    build(&c);
}

#[test]
fun modes_1_to_7_build_rows_and_topup_takes_any_add_commit() {
    7u256.do!(|i| { build(&moded(i + 1, 0)); });
    build(&moded(3, 1));
    build(&moded(3, domains::r() - 1));
}

#[test, expected_failure(abort_code = 43_104, location = essey_v3::health)]
fun mode_0_aborts_43104() { build(&moded(0, 0)); }

#[test, expected_failure(abort_code = 43_104, location = essey_v3::health)]
fun mode_8_aborts_43104() { build(&moded(8, 0)); }

#[test, expected_failure(abort_code = 43_105, location = essey_v3::health)]
fun an_add_commit_in_open_aborts_43105() { build(&moded(1, 1)); }

#[test, expected_failure(abort_code = 43_105, location = essey_v3::health)]
fun an_add_commit_in_heartbeat_aborts_43105() { build(&moded(2, 1)); }

#[test, expected_failure(abort_code = 43_105, location = essey_v3::health)]
fun an_add_commit_in_liquidate_aborts_43105() { build(&moded(4, 1)); }

#[test, expected_failure(abort_code = 43_105, location = essey_v3::health)]
fun an_add_commit_in_release_aborts_43105() { build(&moded(6, 1)); }

#[test]
fun real_proof_each_stored_case_verifies_on_rows_built_from_the_market() {
    let cases = proved_cases();
    let mut modes = vector[];
    cases.do_ref!(|c| if (!modes.contains(&c.head[0])) modes.push_back(c.head[0]));
    assert_eq!(modes.length(), 7);
    with_market!(|m, l| cases.do_ref!(|c| health::verify(&market_rows(m, l, c), c.proof)));
}

#[test, expected_failure(abort_code = 43_101, location = essey_v3::health)]
fun real_proof_with_another_time_s_is_refused_43101() {
    let mut c = proved_cases()[1];
    c.head = set(c.head, 8, c.head[8] + 1);
    with_market!(|m, l| health::verify(&market_rows(m, l, &c), c.proof));
}

#[test, expected_failure(abort_code = 43_101, location = essey_v3::health)]
fun real_proof_of_one_mode_is_refused_as_another_43101() {
    let cases = proved_cases();
    let mut c = cases[6];
    c.proof = cases[4].proof;
    with_market!(|m, l| health::verify(&market_rows(m, l, &c), c.proof));
}

#[test]
fun vk_hash_is_blake2b256_of_the_key_and_the_kind_is_20() {
    assert_eq!(blake2b256(&health::vk()), health::vk_hash());
    assert_eq!(health::kind(), 20);
    assert!(vk_pin::circuit_ids_for_testing().contains(&health::kind()));
}
