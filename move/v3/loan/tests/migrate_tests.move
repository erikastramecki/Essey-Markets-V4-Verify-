#[test_only]
module essey_v3::migrate_tests;

use essey_v3::entry_kit as kit;
use essey_v3::loan;
use essey_v3::request;
use essey_v3_market::market::MarketAdminCap;
use std::unit_test::assert_eq;
use sui::bcs;
use sui::event;
use sui::test_scenario as ts;

/// The original package made every loan at version 1 (`loan.move:24` at 5097eaa1).
const V1: u16 = 1;
/// BCS of a `ShieldedLoan`: the 32-byte id, then `version` as a little-endian u16.
const VERSION_AT: u64 = 32;

fun cut(b: &vector<u8>, from: u64, to: u64): vector<u8> { vector::tabulate!(to - from, |i| b[from + i]) }

#[test]
fun new_request_makes_a_version_2_loan() {
    let (mut sc, clock) = kit::begin();
    let l = kit::bidding(&mut sc, &clock, kit::key());
    assert_eq!(l.version_for_testing(), 2);
    ts::return_shared(l);
    kit::finish(sc, clock);
}

#[test]
fun migrate_moves_a_version_1_loan_to_version_2_and_writes_nothing_else() {
    let (mut sc, clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    l.set_version_for_testing(V1);
    let cap = sc.take_from_address<MarketAdminCap>(kit::admin());
    let before = bcs::to_bytes(&l);
    let events = event::num_events();
    loan::migrate(&mut l, &cap);
    let after = bcs::to_bytes(&l);
    let end = before.length();
    assert_eq!(l.version_for_testing(), 2);
    assert_eq!(cut(&before, VERSION_AT, VERSION_AT + 2), vector[1, 0]);
    assert_eq!(cut(&after, VERSION_AT, VERSION_AT + 2), vector[2, 0]);
    assert_eq!(after.length(), end);
    assert_eq!(cut(&after, 0, VERSION_AT), cut(&before, 0, VERSION_AT));
    assert_eq!(cut(&after, VERSION_AT + 2, end), cut(&before, VERSION_AT + 2, end));
    assert_eq!(event::num_events(), events);
    ts::return_to_address(kit::admin(), cap);
    ts::return_shared(l);
    kit::finish(sc, clock);
}

#[test]
fun a_migrated_loan_is_served_by_this_package() {
    let (mut sc, clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    l.set_version_for_testing(V1);
    let cap = sc.take_from_address<MarketAdminCap>(kit::admin());
    loan::migrate(&mut l, &cap);
    request::cancel(&mut l, kit::cancel_pass(kit::tag(), kit::key()), &clock);
    assert_eq!(l.state(), 7);
    ts::return_to_address(kit::admin(), cap);
    ts::return_shared(l);
    kit::finish(sc, clock);
}

#[test, expected_failure(abort_code = 42_042, location = essey_v3::loan)]
fun a_second_migrate_aborts_42042() {
    let (mut sc, clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    l.set_version_for_testing(V1);
    let cap = sc.take_from_address<MarketAdminCap>(kit::admin());
    loan::migrate(&mut l, &cap);
    assert_eq!(l.version_for_testing(), 2);
    loan::migrate(&mut l, &cap);
    abort
}

#[test, expected_failure(abort_code = 42_042, location = essey_v3::loan)]
fun migrate_of_a_loan_made_by_this_package_aborts_42042() {
    let (mut sc, clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    let cap = sc.take_from_address<MarketAdminCap>(kit::admin());
    loan::migrate(&mut l, &cap);
    abort
}

#[test, expected_failure(abort_code = 42_042, location = essey_v3::loan)]
fun migrate_of_a_loan_at_a_later_version_aborts_42042() {
    let (mut sc, clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    l.set_version_for_testing(3);
    let cap = sc.take_from_address<MarketAdminCap>(kit::admin());
    loan::migrate(&mut l, &cap);
    abort
}

#[test, expected_failure(abort_code = 42_020, location = essey_v3::loan)]
fun a_loan_at_a_later_version_is_refused_with_42020() {
    let (mut sc, clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    l.set_version_for_testing(3);
    request::cancel(&mut l, kit::cancel_pass(kit::tag(), kit::key()), &clock);
    abort
}
