#[test_only]
module essey_v3_spikes_seal::policy_tests;

use essey_v3_spikes_seal::policy::{Self, Gate};
use sui::clock;
use sui::test_scenario as ts;

const VIEWER: address = @0xA11CE;
const OTHER: address = @0xB0B;

fun gate(close_ms: u64, window_ms: u64, ctx: &mut TxContext): Gate {
    policy::gate_for_testing(7, 0, 1, close_ms, window_ms, VIEWER, 5_000, 1, ctx)
}

#[test, expected_failure(abort_code = 1)]
fun window_refuses_before_close() {
    let mut sc = ts::begin(VIEWER);
    let g = gate(1_000, 5_000, sc.ctx());
    let mut c = clock::create_for_testing(sc.ctx());
    c.set_for_testing(999);
    policy::check_window(policy::window_id(7), &g, &c);
    abort 0
}

#[test]
fun window_allows_inside() {
    let mut sc = ts::begin(VIEWER);
    let g = gate(1_000, 5_000, sc.ctx());
    let mut c = clock::create_for_testing(sc.ctx());
    c.set_for_testing(1_500);
    policy::check_window(policy::window_id(7), &g, &c);
    policy::check_offer(policy::offer_id(7, 0, 1), &g, &c, sc.ctx());
    c.destroy_for_testing();
    policy::destroy_for_testing(g);
    sc.end();
}

#[test, expected_failure(abort_code = 1)]
fun window_refuses_after_the_window() {
    let mut sc = ts::begin(VIEWER);
    let g = gate(1_000, 5_000, sc.ctx());
    let mut c = clock::create_for_testing(sc.ctx());
    c.set_for_testing(6_000);
    policy::check_window(policy::window_id(7), &g, &c);
    abort 0
}

#[test, expected_failure(abort_code = 1)]
fun offer_refuses_a_different_sender() {
    let mut sc = ts::begin(OTHER);
    let g = gate(1_000, 5_000, sc.ctx());
    let mut c = clock::create_for_testing(sc.ctx());
    c.set_for_testing(1_500);
    policy::check_offer(policy::offer_id(7, 0, 1), &g, &c, sc.ctx());
    abort 0
}
