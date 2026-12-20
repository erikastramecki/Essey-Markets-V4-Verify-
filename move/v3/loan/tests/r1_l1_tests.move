/// R1 lane L1 hooks with no proof in the way: the refi close grid (PRV-27 b), resolved rounds keeping no times
/// (PRV-27 c), and the repaid loan's cleared cover (PRV-26 c call line).
#[test_only]
module essey_v3::r1_l1_tests;

use essey_v3::collateral;
use essey_v3::entry_kit as kit;
use essey_v3::loan::{Self, ShieldedLoan};
use essey_v3::request;
use essey_v3::tcoll::TCOLL;
use essey_v3::tloan::TLOAN;
use std::unit_test::assert_eq;
use sui::clock::Clock;
use sui::test_scenario::{Self as ts, Scenario};

fun done(sc: Scenario, clock: Clock, l: ShieldedLoan<TCOLL, TLOAN>) {
    ts::return_shared(l);
    kit::finish(sc, clock);
}

// ---- PRV-27 (c): a round that leaves OPEN keeps no times ----

#[test]
fun activate_clears_the_round_times_and_stores_the_settle_memo() {
    let (mut sc, clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    assert_eq!(l.round_times_for_testing(0), vector[kit::now(), kit::close_ms(), kit::close_ms() + 86_400_000]);
    l.activate(5, vector[1, 2, 3, 4], kit::memo());
    assert_eq!(l.round_times_for_testing(0), vector[0, 0, 0]);
    assert_eq!(l.memos_for_testing(0)[1], kit::memo());
    assert_eq!(l.state(), loan::state_active());
    assert_eq!(l.terms_commit(), 5);
    assert_eq!(l.delivery_for_testing(), vector[1, 2, 3, 4]);
    done(sc, clock, l);
}

#[test]
fun a_cancelled_round_keeps_no_times() {
    let (mut sc, mut clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    clock.set_for_testing(l.settle_by_ms() + 1);
    request::cancel(&mut l, option::none(), &clock);
    assert_eq!(l.round_times_for_testing(0), vector[0, 0, 0]);
    done(sc, clock, l);
}

#[test]
fun a_cancelled_refi_round_keeps_no_times_and_round_0_keeps_none_either() {
    let (mut sc, clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    l.activate(5, vector[1, 2, 3, 4], kit::memo());
    kit::refi(&mut sc, &clock, &mut l, kit::req());
    assert!(l.round_times_for_testing(1)[1] != 0);
    kit::cancel_refi(&mut sc, &clock, &mut l);
    assert_eq!(l.round_times_for_testing(1), vector[0, 0, 0]);
    assert_eq!(l.round_times_for_testing(0), vector[0, 0, 0]);
    done(sc, clock, l);
}

// ---- PRV-27 (b): the refi close is on the grid ----

fun refi_close(close_ms: u64) {
    let (mut sc, clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    l.activate_for_testing(1);
    sc.next_tx(kit::admin());
    kit::open_refi(&mut l, kit::req(), close_ms, &clock);
    assert_eq!(l.close_ms(), close_ms);
    done(sc, clock, l);
}

#[test]
fun open_refi_accepts_a_window_of_the_grid() { refi_close(kit::now() + 24 * 300_000) }

#[test, expected_failure(abort_code = 42_046, location = essey_v3::loan)]
fun open_refi_with_a_window_of_5_steps_aborts_42046() { refi_close(kit::now() + 5 * 300_000) }

#[test, expected_failure(abort_code = 42_046, location = essey_v3::loan)]
fun open_refi_with_a_close_off_the_grid_aborts_42046() { refi_close(kit::now() + 300_000 + 1_000) }

// ---- PRV-26 (c) call line: a repaid loan shows no cover ----

#[test]
fun set_repaid_clears_the_cover() {
    let (mut sc, clock) = kit::begin();
    let mut l = kit::bidding(&mut sc, &clock, kit::key());
    l.activate_for_testing(1);
    collateral::set_cover_for_testing(l.coll_mut(), 123, 8, kit::now() + 600_000);
    collateral::set_hb_at_for_testing(l.coll_mut(), kit::now());
    l.set_repaid(vector[1, 2]);
    let c = l.coll_for_testing();
    assert!(c.floor_price() == 0 && c.hb_expiry_ms() == 0 && c.hb_at_ms() == 0);
    done(sc, clock, l);
}

#[test]
fun the_abort_codes_and_limits_are_the_lane_s() {
    let codes = loan::abort_codes_for_testing();
    vector[42_045, 42_046].do!(|c| assert!(codes.contains(&c)));
    vector[42_004, 42_005, 42_009, 42_011, 42_013, 42_034, 42_040, 42_041, 42_048, 42_049, 42_050].do!(|c| {
        assert!(!codes.contains(&c))
    });
    assert_eq!(loan::limits_for_testing()[0], 300_000);
    assert_eq!(loan::limits_for_testing()[1], 384);
}
