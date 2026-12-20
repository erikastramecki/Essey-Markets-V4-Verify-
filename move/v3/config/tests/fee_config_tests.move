#[test_only]
module essey_v3_config::fee_config_tests;

use essey_v3_config::domains;
use essey_v3_config::fee_config::{Self, FeeAdminCap, FeeConfig, FeeConfigUpdated};
use std::unit_test::assert_eq;
use sui::clock::{Self, Clock};
use sui::event;
use sui::poseidon::poseidon_bn254;
use sui::sui::SUI;
use sui::test_scenario::{Self as ts, Scenario};

const ADMIN: address = @0xA11CE;
const STRANGER: address = @0xB0B;
const NOW: u64 = 1_794_000_000_000;
const HOUR: u64 = 3_600_000;
const PK: u256 = 2;
const X: u256 = 3;
const Y: u256 = 4;
const SALT: u256 = 5;
const GOLDEN: u256 = 4483497085516270227118897295113018472322294015834445956739223369320875475394;

public struct Usd has drop {}

fun opening(
    rate: u256,
    lo: u256,
    hi: u256,
    pk: u256,
    x: u256,
    y: u256,
    salt: u256,
    version: u256,
): u256 {
    poseidon_bn254(&vector[domains::dom_fee(), rate, lo, hi, pk, x, y, salt, version])
}

fun zero(): u256 { opening(0, 0, 0, PK, X, Y, SALT, 1) }

fun start(at: u64): (Scenario, Clock) {
    let mut sc = ts::begin(ADMIN);
    let mut clock = clock::create_for_testing(sc.ctx());
    clock.set_for_testing(at);
    fee_config::init_for_testing(sc.ctx());
    (sc, clock)
}

fun end(sc: Scenario, clock: Clock) {
    clock.destroy_for_testing();
    sc.end();
}

fun created<C>(commit: u256, at: u64): (Scenario, Clock) {
    let (mut sc, clock) = start(at);
    sc.next_tx(ADMIN);
    let cap = sc.take_from_sender<FeeAdminCap>();
    fee_config::create<C>(&cap, commit, sc.ctx());
    sc.return_to_sender(cap);
    (sc, clock)
}

fun open<C>(sc: &mut Scenario): (FeeConfig<C>, FeeAdminCap) {
    sc.next_tx(ADMIN);
    let cfg = sc.take_shared<FeeConfig<C>>();
    let cap = sc.take_from_sender<FeeAdminCap>();
    (cfg, cap)
}

fun shut<C>(sc: &mut Scenario, cfg: FeeConfig<C>, cap: FeeAdminCap) {
    ts::return_shared(cfg);
    sc.return_to_sender(cap);
}

#[test]
fun the_abort_codes_sit_in_the_fee_config_range() {
    let (not_current, grace, zero_commit, field, grace_ms) = fee_config::bounds_for_testing();
    assert_eq!(not_current, 40_001);
    assert_eq!(grace, 40_002);
    assert_eq!(zero_commit, 40_003);
    assert_eq!(field, 40_004);
    assert_eq!(grace_ms, HOUR);
    assert!(not_current >= 40_001 && field <= 40_019);
}

#[test]
fun fee_cfg_01_the_zero_rate_opening_is_the_pinned_commitment() {
    assert_eq!(zero(), GOLDEN);
    assert!(GOLDEN != 0 && GOLDEN != PK && GOLDEN != SALT && GOLDEN != domains::dom_fee());
}

#[test]
fun fee_cfg_01_a_fresh_config_is_version_1_and_emits_nothing() {
    let (mut sc, clock) = start(NOW);
    sc.next_tx(ADMIN);
    let cap = sc.take_from_sender<FeeAdminCap>();
    let commit = zero();
    let id = fee_config::create<SUI>(&cap, commit, sc.ctx());
    assert_eq!(event::events_by_type<FeeConfigUpdated>().length(), 0);
    sc.return_to_sender(cap);
    let effects = sc.next_tx(ADMIN);
    assert_eq!(effects.num_user_events(), 0);
    let cfg = sc.take_shared<FeeConfig<SUI>>();
    assert_eq!(object::id(&cfg), id);
    assert_eq!(cfg.version(), 1);
    assert_eq!(cfg.commit(), commit);
    let (prev, until) = fee_config::prev_for_testing(&cfg);
    assert_eq!(prev, 0);
    assert_eq!(until, 0);
    ts::return_shared(cfg);
    end(sc, clock);
}

#[test]
fun fee_cfg_01_two_coins_share_one_cap_and_keep_separate_commits() {
    let (mut sc, clock) = start(NOW);
    sc.next_tx(ADMIN);
    let cap = sc.take_from_sender<FeeAdminCap>();
    let sui_commit = zero();
    let usd_commit = opening(0, 0, 0, PK, X, Y, 6, 1);
    assert!(sui_commit != usd_commit);
    let sui_id = fee_config::create<SUI>(&cap, sui_commit, sc.ctx());
    let usd_id = fee_config::create<Usd>(&cap, usd_commit, sc.ctx());
    sc.return_to_sender(cap);
    sc.next_tx(ADMIN);
    let sui = sc.take_shared<FeeConfig<SUI>>();
    let usd = sc.take_shared<FeeConfig<Usd>>();
    assert_eq!(object::id(&sui), sui_id);
    assert_eq!(object::id(&usd), usd_id);
    assert_eq!(sui.version(), 1);
    assert_eq!(usd.version(), 1);
    assert_eq!(sui.commit(), sui_commit);
    assert_eq!(usd.commit(), usd_commit);
    ts::return_shared(sui);
    ts::return_shared(usd);
    end(sc, clock);
}

#[test]
fun fee_cfg_01_a_nonzero_rate_is_stored_only_as_its_commitment() {
    let commit = opening(37, 1, 50, PK, X, Y, 9, 2);
    assert!(commit != 37 && commit != 1 && commit != 50 && commit != 9);
    let (mut sc, clock) = created<SUI>(commit, NOW);
    let (cfg, cap) = open<SUI>(&mut sc);
    assert_eq!(cfg.commit(), commit);
    shut(&mut sc, cfg, cap);
    end(sc, clock);
}

#[test]
fun fee_cfg_02_update_bumps_the_version_and_emits_only_cfg_and_version() {
    let (mut sc, clock) = created<SUI>(zero(), NOW);
    let (mut cfg, cap) = open<SUI>(&mut sc);
    let first = zero();
    fee_config::update(&cap, &mut cfg, 9, HOUR, &clock);
    let id = object::id(&cfg);
    assert_eq!(cfg.version(), 2);
    assert_eq!(cfg.commit(), 9);
    let (prev, until) = fee_config::prev_for_testing(&cfg);
    assert_eq!(prev, first);
    assert_eq!(until, NOW + HOUR);
    let ev = event::events_by_type<FeeConfigUpdated>();
    assert_eq!(ev.length(), 1);
    assert_eq!(ev[0], fee_config::updated_for_testing(id, 2));
    shut(&mut sc, cfg, cap);
    let effects = sc.next_tx(ADMIN);
    assert_eq!(effects.num_user_events(), 1);
    end(sc, clock);
}

#[test]
fun fee_cfg_03_only_the_publisher_holds_the_cap_and_init_shares_nothing() {
    let (mut sc, clock) = start(NOW);
    let effects = sc.next_tx(ADMIN);
    assert_eq!(effects.num_user_events(), 0);
    assert!(ts::has_most_recent_for_address<FeeAdminCap>(ADMIN));
    assert!(!ts::has_most_recent_for_address<FeeAdminCap>(STRANGER));
    assert!(!ts::has_most_recent_shared<FeeConfig<SUI>>());
    assert!(!ts::has_most_recent_shared<FeeConfig<Usd>>());
    end(sc, clock);
}

#[test]
fun fee_cfg_04_the_previous_commit_is_accepted_at_the_grace_instant() {
    let first = zero();
    let (mut sc, mut clock) = created<SUI>(first, NOW);
    let (mut cfg, cap) = open<SUI>(&mut sc);
    fee_config::update(&cap, &mut cfg, 9, HOUR, &clock);
    let grace_instant = clock.timestamp_ms() + HOUR;
    clock.set_for_testing(grace_instant);
    assert_eq!(fee_config::accept(&cfg, first, &clock), first);
    assert_eq!(fee_config::accept(&cfg, 9, &clock), 9);
    shut(&mut sc, cfg, cap);
    end(sc, clock);
}

#[test, expected_failure(abort_code = fee_config::E_NOT_CURRENT)]
fun fee_cfg_04_the_previous_commit_is_refused_one_ms_after_grace() {
    let first = zero();
    let (mut sc, mut clock) = created<SUI>(first, NOW);
    let (mut cfg, cap) = open<SUI>(&mut sc);
    fee_config::update(&cap, &mut cfg, 9, HOUR, &clock);
    let one_ms_after_grace = clock.timestamp_ms() + HOUR + 1;
    clock.set_for_testing(one_ms_after_grace);
    fee_config::accept(&cfg, first, &clock);
    shut(&mut sc, cfg, cap);
    end(sc, clock);
}

#[test]
fun fee_cfg_04_a_zero_grace_accepts_the_previous_only_at_that_timestamp() {
    let first = zero();
    let (mut sc, clock) = created<SUI>(first, NOW);
    let (mut cfg, cap) = open<SUI>(&mut sc);
    fee_config::update(&cap, &mut cfg, 9, 0, &clock);
    assert_eq!(fee_config::accept(&cfg, first, &clock), first);
    shut(&mut sc, cfg, cap);
    end(sc, clock);
}

#[test, expected_failure(abort_code = fee_config::E_NOT_CURRENT)]
fun fee_cfg_04_a_zero_grace_refuses_the_previous_one_ms_later() {
    let first = zero();
    let (mut sc, mut clock) = created<SUI>(first, NOW);
    let (mut cfg, cap) = open<SUI>(&mut sc);
    let updated_at = clock.timestamp_ms() + HOUR;
    clock.set_for_testing(updated_at);
    fee_config::update(&cap, &mut cfg, 9, 0, &clock);
    clock.set_for_testing(updated_at + 1);
    fee_config::accept(&cfg, first, &clock);
    shut(&mut sc, cfg, cap);
    end(sc, clock);
}

#[test, expected_failure(abort_code = fee_config::E_NOT_CURRENT)]
fun fee_cfg_05_a_forged_commit_is_refused() {
    let (mut sc, clock) = created<SUI>(zero(), NOW);
    let (cfg, cap) = open<SUI>(&mut sc);
    fee_config::accept(&cfg, 12_345, &clock);
    shut(&mut sc, cfg, cap);
    end(sc, clock);
}

#[test, expected_failure(abort_code = fee_config::E_FIELD)]
fun fee_cfg_05_create_refuses_a_commit_outside_the_field() {
    let (mut sc, clock) = start(NOW);
    sc.next_tx(ADMIN);
    let cap = sc.take_from_sender<FeeAdminCap>();
    fee_config::create<SUI>(&cap, domains::r(), sc.ctx());
    sc.return_to_sender(cap);
    end(sc, clock);
}

#[test, expected_failure(abort_code = fee_config::E_FIELD)]
fun update_refuses_a_commit_outside_the_field() {
    let (mut sc, clock) = created<SUI>(zero(), NOW);
    let (mut cfg, cap) = open<SUI>(&mut sc);
    fee_config::update(&cap, &mut cfg, domains::r(), HOUR, &clock);
    shut(&mut sc, cfg, cap);
    end(sc, clock);
}

#[test]
fun create_accepts_the_largest_field_element() {
    let commit = domains::r() - 1;
    let (mut sc, clock) = created<SUI>(commit, NOW);
    let (cfg, cap) = open<SUI>(&mut sc);
    assert_eq!(cfg.commit(), commit);
    shut(&mut sc, cfg, cap);
    end(sc, clock);
}

#[test, expected_failure(abort_code = fee_config::E_ZERO_COMMIT)]
fun create_refuses_a_zero_commit() {
    let (mut sc, clock) = start(NOW);
    sc.next_tx(ADMIN);
    let cap = sc.take_from_sender<FeeAdminCap>();
    fee_config::create<SUI>(&cap, 0, sc.ctx());
    sc.return_to_sender(cap);
    end(sc, clock);
}

#[test, expected_failure(abort_code = fee_config::E_ZERO_COMMIT)]
fun update_refuses_a_zero_commit() {
    let (mut sc, clock) = created<SUI>(zero(), NOW);
    let (mut cfg, cap) = open<SUI>(&mut sc);
    fee_config::update(&cap, &mut cfg, 0, HOUR, &clock);
    shut(&mut sc, cfg, cap);
    end(sc, clock);
}

#[test, expected_failure(abort_code = fee_config::E_GRACE_TOO_LONG)]
fun update_refuses_grace_over_one_hour() {
    let (mut sc, clock) = created<SUI>(zero(), NOW);
    let (mut cfg, cap) = open<SUI>(&mut sc);
    fee_config::update(&cap, &mut cfg, 9, HOUR + 1, &clock);
    shut(&mut sc, cfg, cap);
    end(sc, clock);
}

#[test]
fun update_accepts_grace_of_exactly_one_hour() {
    let (mut sc, clock) = created<SUI>(zero(), NOW);
    let (mut cfg, cap) = open<SUI>(&mut sc);
    fee_config::update(&cap, &mut cfg, 9, HOUR, &clock);
    let (_, until) = fee_config::prev_for_testing(&cfg);
    assert_eq!(until, NOW + HOUR);
    assert_eq!(cfg.version(), 2);
    shut(&mut sc, cfg, cap);
    end(sc, clock);
}

#[test, expected_failure(abort_code = fee_config::E_ZERO_COMMIT)]
fun a_zero_claim_is_refused_when_the_clock_is_zero() {
    let (mut sc, clock) = created<SUI>(zero(), 0);
    let (cfg, cap) = open<SUI>(&mut sc);
    fee_config::accept(&cfg, 0, &clock);
    shut(&mut sc, cfg, cap);
    end(sc, clock);
}

#[test, expected_failure(abort_code = fee_config::E_NOT_CURRENT)]
fun the_commit_before_previous_is_refused_while_the_old_grace_would_still_cover_it() {
    let first = zero();
    let (mut sc, clock) = created<SUI>(first, NOW);
    let (mut cfg, cap) = open<SUI>(&mut sc);
    fee_config::update(&cap, &mut cfg, 9, HOUR, &clock);
    fee_config::update(&cap, &mut cfg, 11, HOUR, &clock);
    fee_config::accept(&cfg, first, &clock);
    shut(&mut sc, cfg, cap);
    end(sc, clock);
}

#[test]
fun the_immediate_previous_and_the_current_commit_both_pass_after_a_second_update() {
    let (mut sc, clock) = created<SUI>(zero(), NOW);
    let (mut cfg, cap) = open<SUI>(&mut sc);
    fee_config::update(&cap, &mut cfg, 9, HOUR, &clock);
    fee_config::update(&cap, &mut cfg, 11, HOUR, &clock);
    assert_eq!(cfg.version(), 3);
    assert_eq!(fee_config::accept(&cfg, 9, &clock), 9);
    assert_eq!(fee_config::accept(&cfg, 11, &clock), 11);
    let ev = event::events_by_type<FeeConfigUpdated>();
    assert_eq!(ev.length(), 2);
    shut(&mut sc, cfg, cap);
    end(sc, clock);
}

#[test]
fun the_current_commit_stays_accepted_after_its_grace_has_ended() {
    let (mut sc, mut clock) = created<SUI>(zero(), NOW);
    let (mut cfg, cap) = open<SUI>(&mut sc);
    fee_config::update(&cap, &mut cfg, 9, HOUR, &clock);
    clock.increment_for_testing(HOUR + 1);
    assert_eq!(fee_config::accept(&cfg, 9, &clock), 9);
    shut(&mut sc, cfg, cap);
    end(sc, clock);
}
