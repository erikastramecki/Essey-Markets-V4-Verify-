/// V1. `acceptable` is true exactly for a non-zero claim that is the current commit, or the previous commit while the
/// clock is inside the grace window. `accept` returns the claim exactly when it is acceptable. `update` moves the
/// current commit to the previous slot, ends its grace at most 3,600,000 ms after the clock, and raises the version
/// by one.
module essey_v4_loan_math_specs::fee_cfg;

use essey_v3_config::domains;
use essey_v3_config::fee_config::{Self, FeeAdminCap, FeeConfig};
use sui::clock::Clock;

#[mode(spec), ext(spec_only)]
use prover::prover::{asserts, clone, ensures};

#[mode(spec), ext(spec(prove, target = essey_v3_config::fee_config::acceptable))]
fun acceptable_spec<C>(cfg: &FeeConfig<C>, claimed: u256, clock: &Clock): bool {
    let (prev, until_ms) = cfg.prev_for_testing();
    let ok = fee_config::acceptable(cfg, claimed, clock);
    ensures(
        ok == (claimed != 0 && (claimed == cfg.commit() || (claimed == prev && clock.timestamp_ms() <= until_ms))),
    );
    ok
}

#[mode(spec), ext(spec(prove, target = essey_v3_config::fee_config::accept))]
fun accept_spec<C>(cfg: &FeeConfig<C>, claimed: u256, clock: &Clock): u256 {
    asserts(fee_config::acceptable(cfg, claimed, clock));
    let out = fee_config::accept(cfg, claimed, clock);
    ensures(out == claimed);
    out
}

#[mode(spec), ext(spec(prove, target = essey_v3_config::fee_config::update))]
fun update_spec<C>(cap: &FeeAdminCap, cfg: &mut FeeConfig<C>, new_commit: u256, grace_ms: u64, clock: &Clock) {
    let old = clone!(cfg);
    asserts(new_commit != 0 && new_commit < domains::r());
    asserts(grace_ms <= 3_600_000);
    asserts((clock.timestamp_ms() as u128) + (grace_ms as u128) <= 18_446_744_073_709_551_615);
    asserts(old.version() < 18_446_744_073_709_551_615);
    fee_config::update(cap, cfg, new_commit, grace_ms, clock);
    let (prev, until_ms) = cfg.prev_for_testing();
    ensures(cfg.commit() == new_commit && prev == old.commit());
    ensures(until_ms.to_int() == clock.timestamp_ms().to_int().add(grace_ms.to_int()));
    ensures(cfg.version().to_int() == old.version().to_int().add(1u64.to_int()));
}
