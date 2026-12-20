/// Heartbeat floors. `essey_v3::liquidation::heartbeat_floor` with the step count `k` as an argument (V4 scope,
/// Decision 4: k in {1, 4, 8}). The entry publishes all three in every call and the proof picks one privately.
module essey_v4::floor;

use essey_v3_market::market::Market;
use essey_v3_market::price::Reading;
use essey_v3_oracle_local::standin_oracle::StandinOracle;
use std::type_name;

const BPS: u128 = 10_000;
const HB_STEP_BPS: u128 = 500;
const FLOOR_RUNGS: vector<u64> = vector[
    100, 106, 112, 118, 125, 132, 140, 150, 160, 170, 180, 190, 200, 212, 224, 236, 250, 265, 280, 300,
    315, 335, 355, 375, 400, 425, 450, 475, 500, 530, 560, 600, 630, 670, 710, 750, 800, 850, 900, 950,
];
const STEPS: vector<u64> = vector[1, 4, 8];
const HB_MIN_GAP_S: u64 = 3_000;
/// TEST-ONLY: the gap on a market bound to the stand-in oracle.
const STANDIN_HB_GAP_S: u64 = 120;

/// The circuit ranges `hb_gap_s` with `Num2Bits(32)` (`loan_action.circom` gapR): a wider gap makes every proof of
/// the market impossible.
const GAP_BOUND_S: u64 = 1 << 32;

const E_STEP: u64 = 47_020;
const E_GAP: u64 = 47_021;

/// `floor(rung(low) * (BPS - k * HB_STEP_BPS) / BPS)`. `rung` keeps the top three digits, snaps them down to
/// `FLOOR_RUNGS`, and restores the scale; a value under 100 is its own rung.
public fun heartbeat_floor(low: u64, k: u64): u64 {
    let steps = STEPS;
    assert!(steps.contains(&k), E_STEP);
    let mut scale = 1;
    while (low / scale >= 1000) scale = scale * 10;
    let (digits, rungs) = (low / scale, FLOOR_RUNGS);
    let mut i = rungs.length();
    while (i > 0 && rungs[i - 1] > digits) i = i - 1;
    let rung = if (i == 0) digits else rungs[i - 1];
    ((rung * scale) as u128 * (BPS - (k as u128) * HB_STEP_BPS) / BPS) as u64
}

/// The floors of `r` for k = 1, 4, 8, in that order.
public fun floors(r: &Reading): vector<u64> {
    let low = r.spot().min(r.ema());
    STEPS.map!(|k| heartbeat_floor(low, k))
}

public fun hb_gap_s<C, L>(m: &Market<C, L>): u64 {
    let (oracle, _) = m.oracle_of();
    let gap = if (oracle == type_name::with_original_ids<StandinOracle>()) STANDIN_HB_GAP_S else HB_MIN_GAP_S;
    gap_in_range(gap)
}

fun gap_in_range(gap: u64): u64 {
    assert!(gap < GAP_BOUND_S, E_GAP);
    gap
}

#[test_only]
public fun code_step(): u64 { E_STEP }

#[test_only]
public fun gaps_for_testing(): vector<u64> { vector[HB_MIN_GAP_S, STANDIN_HB_GAP_S] }

#[test_only]
public fun gap_in_range_for_testing(gap: u64): u64 { gap_in_range(gap) }
