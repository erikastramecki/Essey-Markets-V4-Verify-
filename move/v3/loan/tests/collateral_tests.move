#[test_only]
module essey_v3::collateral_tests;

use essey_v3::collateral::{Self, Collateral};
use essey_v3_config::domains;
use essey_v3_config::seal_servers;
use essey_v3_market::price::{Self, Reading};
use std::unit_test::assert_eq;
use sui::bcs;
use sui::clock;

const KEY: u256 = 0x1234;
const NOTE: u256 = 77;
const NOW: u64 = 1_794_000_000_000;
const E_INVALID_ENCRYPTED_OBJECT: u64 = 3;

public struct TestOracle has drop {}

fun fill(b: &mut vector<u8>, byte: u8, n: u64) {
    n.do!(|_| b.push_back(byte));
}

/// BCS of a Seal `EncryptedObject` with the G2 identity as nonce and a 288-byte blob.
public fun ct_with(
    pkg: address,
    id: vector<u8>,
    aad: Option<vector<u8>>,
    servers: vector<address>,
    threshold: u8,
): vector<u8> {
    ct_blob(pkg, id, aad, servers, threshold, 288)
}

public fun ct_blob(
    pkg: address,
    id: vector<u8>,
    aad: Option<vector<u8>>,
    servers: vector<address>,
    threshold: u8,
    blob_len: u64,
): vector<u8> {
    let mut b = vector[0u8];
    b.append(bcs::to_bytes(&pkg));
    b.append(bcs::to_bytes(&id));
    b.push_back(servers.length() as u8);
    servers.length().do!(|i| {
        b.append(bcs::to_bytes(&servers[i]));
        b.push_back(i as u8 + 1);
    });
    b.push_back(threshold);
    b.push_back(0);
    b.push_back(0xc0);
    fill(&mut b, 0, 95);
    b.push_back(servers.length() as u8);
    fill(&mut b, 7, 32 * servers.length());
    fill(&mut b, 8, 32);
    b.push_back(1);
    let mut blob = vector[];
    fill(&mut blob, 5, blob_len);
    b.append(bcs::to_bytes(&blob));
    b.append(bcs::to_bytes(&aad));
    fill(&mut b, 9, 32);
    b
}

public fun ct(pkg: address, id: vector<u8>, aad: Option<vector<u8>>): vector<u8> {
    ct_with(pkg, id, aad, seal_servers::key_servers(), seal_servers::threshold())
}

public fun good_ct(loan_key: u256, version: u64): vector<u8> {
    let id = collateral::keeper_key_id(loan_key, version);
    ct(collateral::package_id(), id, option::some(id))
}

fun fresh(): Collateral { collateral::new(KEY, object::id_from_address(@0xC011)) }

fun locked(): Collateral {
    let mut c = fresh();
    c.lock(NOTE, good_ct(KEY, 0));
    c
}

fun reading(spot: u64, ema: u64, ctx: &mut TxContext): Reading { reading_at(spot, ema, 8, ctx) }

fun reading_at(spot: u64, ema: u64, expo: u64, ctx: &mut TxContext): Reading {
    let mut clock = clock::create_for_testing(ctx);
    clock.set_for_testing(NOW);
    let s = NOW / 1000;
    let r = price::new(
        TestOracle {}, object::id_from_address(@0xFEED), false, spot, 0, s, false, ema, 0, s, true, expo, &clock,
    );
    clock.destroy_for_testing();
    r
}

#[test]
fun new_is_unlocked_and_zeroed() {
    let c = fresh();
    assert!(!c.is_locked());
    assert!(c.floor_price() == 0 && c.hb_expiry_ms() == 0);
    assert!(c.nonce() == 0 && c.keeper_ct_version() == 0);
    c.destroy_for_testing();
}

/// Z1: no pool pair is reserved for the exit (`pool::room_apply`), so a lock unlocks with no pair flag.
#[test]
fun unlock_returns_the_note_and_clears_locked() {
    let mut c = locked();
    assert_eq!(c.unlock(), NOTE);
    assert!(!c.is_locked() && c.nonce() == 0);
    c.destroy_for_testing();
}

#[test, expected_failure(abort_code = 42_016, location = essey_v3::collateral)]
fun a_second_unlock_aborts_42016() {
    let mut c = locked();
    c.unlock();
    c.unlock();
    c.destroy_for_testing();
}

fun covered_at(hb_at_ms: u64): Collateral {
    let mut c = locked();
    c.set_cover_for_testing(95, 6, 7_000);
    c.set_hb_at_for_testing(hb_at_ms);
    c
}

fun assert_no_cover(c: &Collateral) {
    assert!(c.floor_price() == 0 && c.floor_expo() == 0 && c.hb_expiry_ms() == 0 && c.hb_at_ms() == 0);
}

#[test]
fun unlock_clears_the_floor_its_exponent_and_both_heartbeat_times() {
    let mut c = covered_at(3_000);
    c.unlock();
    assert_no_cover(&c);
    c.destroy_for_testing();
}

#[test]
fun clear_cover_clears_the_floor_its_exponent_and_both_heartbeat_times() {
    let mut c = covered_at(3_000);
    c.clear_cover();
    assert_no_cover(&c);
    assert!(c.is_locked() && c.coll_note() == NOTE);
    c.destroy_for_testing();
}

#[test]
fun start_grace_clears_the_cover_and_sets_the_expiry_ten_minutes_ahead() {
    let mut c = covered_at(3_000);
    c.start_grace(1_000_000);
    assert!(c.floor_price() == 0 && c.floor_expo() == 0 && c.hb_at_ms() == 0);
    assert_eq!(c.hb_expiry_ms(), 1_600_000);
    c.destroy_for_testing();
}

#[test]
fun next_nonce_adds_one_and_touches_nothing_else() {
    let mut c = locked();
    c.next_nonce();
    c.next_nonce();
    assert!(c.nonce() == 2 && c.is_locked() && c.coll_note() == NOTE);
    c.destroy_for_testing();
}

#[test]
fun lock_sets_note_and_v0_then_write_ct_bumps() {
    let mut c = locked();
    assert!(c.is_locked() && c.coll_note() == NOTE && c.keeper_ct_version() == 0);
    c.write_ct(good_ct(KEY, 1), true);
    assert!(c.keeper_ct_version() == 1);
    c.write_ct(good_ct(KEY, 2), true);
    assert!(c.keeper_ct_version() == 2 && c.coll_note() == NOTE);
    c.destroy_for_testing();
}

// The retained borrower ciphertext and the fault it gates (design decision 0205, 0207).

const NOTE_2: u256 = 78;

/// `locked` as OPEN leaves it: the nonce moved up once after the lock.
fun opened(): Collateral {
    let mut c = locked();
    c.next_nonce();
    c
}

/// A top-up as `liquidation::top_up` writes it: the new note, the next nonce, then the ciphertext.
fun top_up(c: &mut Collateral, note: u256, version: u64, by_borrower: bool) {
    c.set_coll_note(note);
    c.next_nonce();
    c.write_ct(good_ct(KEY, version), by_borrower);
}

fun assert_target(c: &Collateral, version: u64, note: u256, nonce: u64) {
    let (ct, v, n, at) = c.fault_target();
    assert_eq!(*ct.id(), collateral::keeper_key_id(KEY, version));
    assert_eq!(v, version);
    assert_eq!(n, note);
    assert_eq!(at, nonce);
}

#[test]
fun a_new_collateral_retains_nothing_and_lock_retains_v0_at_the_nonce_open_ends_on() {
    let c = fresh();
    assert!(!c.ct_by_borrower() && !c.faulted());
    c.destroy_for_testing();
    let c = opened();
    assert!(c.ct_by_borrower() && !c.faulted());
    assert_target(&c, 0, NOTE, 1);
    assert_eq!(c.nonce(), 1);
    c.destroy_for_testing();
}

#[test, expected_failure(abort_code = 42_016, location = essey_v3::collateral)]
fun the_fault_target_of_a_collateral_that_was_never_locked_aborts_42016() {
    let c = fresh();
    c.fault_target();
    abort
}

/// The settle shape: the borrower rewrites at the nonce and note OPEN left.
#[test]
fun a_borrower_write_becomes_the_retained_ciphertext_with_the_lock_as_it_stands() {
    let mut c = opened();
    c.write_ct(good_ct(KEY, 1), true);
    assert!(c.ct_by_borrower());
    assert_target(&c, 1, NOTE, 1);
    top_up(&mut c, NOTE_2, 2, true);
    assert!(c.ct_by_borrower());
    assert_target(&c, 2, NOTE_2, 2);
    c.destroy_for_testing();
}

/// design decision 0207: garbage at settle, then top-ups without a pass. The retained copy is the
/// settle ciphertext with the lock it was written for, whatever the later writes and locks are.
#[test]
fun third_party_writes_replace_the_current_ciphertext_and_leave_the_retained_one_as_it_was() {
    let mut c = opened();
    c.write_ct(good_ct(KEY, 1), true);
    top_up(&mut c, NOTE_2, 2, false);
    assert!(!c.ct_by_borrower());
    assert_eq!(c.keeper_ct_version(), 2);
    assert_target(&c, 1, NOTE, 1);
    top_up(&mut c, NOTE_2 + 1, 3, false);
    assert!(!c.ct_by_borrower() && !c.faulted());
    assert_eq!(c.keeper_ct_version(), 3);
    assert_target(&c, 1, NOTE, 1);
    c.set_faulted(1);
    assert!(c.faulted());
    c.destroy_for_testing();
}

#[test]
fun five_writes_without_a_pass_keep_the_retained_ciphertext_and_it_still_faults() {
    let mut c = opened();
    5u64.do!(|i| top_up(&mut c, NOTE_2 + (i as u256), i + 1, false));
    assert!(!c.ct_by_borrower() && !c.faulted());
    assert_eq!(c.keeper_ct_version(), 5);
    assert_target(&c, 0, NOTE, 1);
    let (_, retained, _, _) = c.fault_target();
    c.set_faulted(retained);
    assert!(c.faulted());
    c.destroy_for_testing();
}

#[test]
fun a_new_borrower_write_after_a_third_party_s_is_the_only_retained_copy() {
    let mut c = opened();
    top_up(&mut c, NOTE_2, 1, false);
    top_up(&mut c, NOTE_2 + 1, 2, true);
    assert!(c.ct_by_borrower());
    assert_target(&c, 2, NOTE_2 + 1, 3);
    c.set_faulted(2);
    assert!(c.faulted());
    c.destroy_for_testing();
}

#[test]
fun the_borrower_s_ciphertext_faults_at_v0() {
    let mut c = opened();
    assert!(!c.faulted());
    c.set_faulted(0);
    assert!(c.faulted());
    c.destroy_for_testing();
}

#[test, expected_failure(abort_code = 43_304, location = essey_v3::collateral)]
fun a_third_party_s_current_ciphertext_does_not_fault_43304() {
    let mut c = opened();
    top_up(&mut c, NOTE_2, 1, false);
    c.set_faulted(1);
    abort
}

#[test, expected_failure(abort_code = 43_304, location = essey_v3::collateral)]
fun a_third_party_s_ciphertext_that_was_replaced_does_not_fault_43304() {
    let mut c = opened();
    top_up(&mut c, NOTE_2, 1, false);
    top_up(&mut c, NOTE_2 + 1, 2, true);
    c.set_faulted(1);
    abort
}

#[test, expected_failure(abort_code = 43_304, location = essey_v3::collateral)]
fun the_borrower_ciphertext_a_newer_one_replaced_does_not_fault_43304() {
    let mut c = opened();
    c.write_ct(good_ct(KEY, 1), true);
    c.set_faulted(0);
    abort
}

#[test, expected_failure(abort_code = 43_304, location = essey_v3::collateral)]
fun a_version_never_written_does_not_fault_43304() {
    let mut c = opened();
    c.set_faulted(1);
    abort
}

#[test, expected_failure(abort_code = 43_304, location = essey_v3::collateral)]
fun a_collateral_that_was_never_locked_does_not_fault_43304() {
    let mut c = fresh();
    c.set_faulted(0);
    abort
}

// The key ids the keeper policy releases (B §7.2, design decision 0207).

fun kid(version: u64): vector<u8> { collateral::keeper_key_id(KEY, version) }

#[test]
fun the_released_key_ids_are_the_current_version_s_and_the_retained_borrower_version_s() {
    let mut c = fresh();
    assert_eq!(c.released_key_ids(), vector[kid(0)]);
    c.lock(NOTE, good_ct(KEY, 0));
    assert_eq!(c.released_key_ids(), vector[kid(0), kid(0)]);
    c.write_ct(good_ct(KEY, 1), false);
    assert_eq!(c.released_key_ids(), vector[kid(1), kid(0)]);
    c.write_ct(good_ct(KEY, 2), false);
    assert_eq!(c.released_key_ids(), vector[kid(2), kid(0)]);
    c.write_ct(good_ct(KEY, 3), true);
    assert_eq!(c.released_key_ids(), vector[kid(3), kid(3)]);
    c.destroy_for_testing();
}

#[test, expected_failure(abort_code = 42_024, location = essey_v3::collateral)]
fun lock_twice_aborts_42024() {
    let mut c = locked();
    c.lock(NOTE, good_ct(KEY, 1));
    abort
}

#[test, expected_failure(abort_code = 42_016, location = essey_v3::collateral)]
fun coll_note_before_lock_aborts_42016() {
    let c = fresh();
    c.coll_note();
    abort
}

#[test, expected_failure(abort_code = 42_016, location = essey_v3::collateral)]
fun write_ct_before_lock_aborts_42016() {
    let mut c = fresh();
    c.write_ct(good_ct(KEY, 0), true);
    abort
}

#[test, expected_failure(abort_code = 43_301, location = essey_v3::collateral)]
fun lock_foreign_server_set_aborts_43301() {
    let mut c = fresh();
    let id = collateral::keeper_key_id(KEY, 0);
    let mut servers = seal_servers::key_servers();
    servers.pop_back();
    servers.push_back(@0x5ea1);
    c.lock(NOTE, ct_with(collateral::package_id(), id, option::some(id), servers, 2));
    abort
}

#[test, expected_failure(abort_code = 43_301, location = essey_v3::collateral)]
fun lock_extra_server_aborts_43301() {
    let mut c = fresh();
    let id = collateral::keeper_key_id(KEY, 0);
    let mut servers = seal_servers::key_servers();
    servers.push_back(@0x5ea1);
    c.lock(NOTE, ct_with(collateral::package_id(), id, option::some(id), servers, 2));
    abort
}

fun sized(version: u64, blob_len: u64): vector<u8> {
    let id = collateral::keeper_key_id(KEY, version);
    let servers = seal_servers::key_servers();
    ct_blob(collateral::package_id(), id, option::some(id), servers, seal_servers::threshold(), blob_len)
}

#[test, expected_failure(abort_code = 43_301, location = essey_v3::collateral)]
fun lock_blob_of_287_bytes_aborts_43301() {
    let mut c = fresh();
    c.lock(NOTE, sized(0, 287));
    abort
}

#[test, expected_failure(abort_code = 43_301, location = essey_v3::collateral)]
fun lock_blob_of_289_bytes_aborts_43301() {
    let mut c = fresh();
    c.lock(NOTE, sized(0, 289));
    abort
}

#[test, expected_failure(abort_code = 43_301, location = essey_v3::collateral)]
fun write_ct_blob_of_289_bytes_aborts_43301() {
    let mut c = locked();
    c.write_ct(sized(1, 289), true);
    abort
}

#[test, expected_failure(abort_code = 43_301, location = essey_v3::collateral)]
fun lock_wrong_threshold_aborts_43301() {
    let mut c = fresh();
    let id = collateral::keeper_key_id(KEY, 0);
    let servers = seal_servers::key_servers();
    c.lock(NOTE, ct_with(collateral::package_id(), id, option::some(id), servers, 3));
    abort
}

#[test, expected_failure(abort_code = 43_301, location = essey_v3::collateral)]
fun write_ct_foreign_server_set_aborts_43301() {
    let mut c = locked();
    let id = collateral::keeper_key_id(KEY, 1);
    let servers = vector[@0x5ea1, @0x5ea2, @0x5ea3];
    c.write_ct(ct_with(collateral::package_id(), id, option::some(id), servers, 2), true);
    abort
}

#[test, expected_failure(abort_code = 43_301, location = essey_v3::collateral)]
fun lock_wrong_package_aborts_43301() {
    let mut c = fresh();
    let id = collateral::keeper_key_id(KEY, 0);
    c.lock(NOTE, ct(@0xBAD, id, option::some(id)));
    abort
}

#[test, expected_failure(abort_code = 43_301, location = essey_v3::collateral)]
fun lock_no_aad_aborts_43301() {
    let mut c = fresh();
    c.lock(NOTE, ct(collateral::package_id(), collateral::keeper_key_id(KEY, 0), option::none()));
    abort
}

#[test, expected_failure(abort_code = 43_301, location = essey_v3::collateral)]
fun lock_aad_of_other_version_aborts_43301() {
    let mut c = fresh();
    let aad = option::some(collateral::keeper_key_id(KEY, 1));
    c.lock(NOTE, ct(collateral::package_id(), collateral::keeper_key_id(KEY, 0), aad));
    abort
}

#[test, expected_failure(abort_code = 43_301, location = essey_v3::collateral)]
fun write_ct_second_write_keeps_v0_aad_aborts_43301() {
    let mut c = locked();
    let aad = option::some(collateral::keeper_key_id(KEY, 0));
    c.write_ct(ct(collateral::package_id(), collateral::keeper_key_id(KEY, 1), aad), true);
    abort
}

#[test, expected_failure(abort_code = 43_301, location = essey_v3::collateral)]
fun lock_other_loan_key_aborts_43301() {
    let mut c = fresh();
    c.lock(NOTE, good_ct(KEY + 1, 0));
    abort
}

#[test, expected_failure(abort_code = 43_301, location = essey_v3::collateral)]
fun lock_with_v1_id_aborts_43301() {
    let mut c = fresh();
    c.lock(NOTE, good_ct(KEY, 1));
    abort
}

#[test, expected_failure(abort_code = 43_301, location = essey_v3::collateral)]
fun write_ct_replay_of_v0_aborts_43301() {
    let mut c = locked();
    c.write_ct(good_ct(KEY, 0), true);
    abort
}

#[test, expected_failure(abort_code = 43_301, location = essey_v3::collateral)]
fun write_ct_skipped_version_aborts_43301() {
    let mut c = locked();
    c.write_ct(good_ct(KEY, 2), true);
    abort
}

#[test, expected_failure(abort_code = E_INVALID_ENCRYPTED_OBJECT, location = seal::bf_hmac_encryption)]
fun lock_malformed_bytes_abort_in_seal() {
    let mut c = fresh();
    c.lock(NOTE, vector[1]);
    abort
}

#[test]
fun keeper_key_id_matches_independent_vectors() {
    assert!(collateral::keeper_key_id(KEY, 0) == x"ac6795a64e9f3e2e763e9999404be7f013880101d1ece6f9998c8b56efec720d");
    assert!(collateral::keeper_key_id(KEY, 1) == x"b30d0431234ecc546bfa4950f3f379bc4af688cc2f291fe45a5e56a7e7a64b0e");
    let tag = b"ess3/kpr".fold!(0u256, |acc, byte| (acc << 8) | (byte as u256));
    assert!(tag == domains::dom_kpr());
}

#[test]
fun covered_truth_table() {
    let mut ctx = tx_context::dummy();
    let mut c = fresh();
    let at_floor = reading(100, 100, &mut ctx);
    assert!(!c.covered(&at_floor, NOW));

    c.set_cover_for_testing(100, 8, NOW + 1);
    assert!(c.covered(&at_floor, NOW));
    assert!(!c.covered(&at_floor, NOW + 1));
    assert!(!c.covered(&reading(99, 100, &mut ctx), NOW));
    assert!(!c.covered(&reading(100, 99, &mut ctx), NOW));

    c.set_cover_for_testing(0, 8, NOW + 1);
    assert!(!c.covered(&at_floor, NOW));
    c.destroy_for_testing();
}

const ONE: u64 = 100_000_000;
const MAX: u64 = 18_446_744_073_709_551_615;

/// Whether a floor of `floor` at exponent `floor_expo` is covered by spot = EMA = `px` at `expo`.
fun covers(floor: u64, floor_expo: u8, px: u64, expo: u64): bool {
    let mut ctx = tx_context::dummy();
    let mut c = fresh();
    c.set_cover_for_testing(floor, floor_expo, NOW + 1);
    let covered = c.covered(&reading_at(px, px, expo, &mut ctx), NOW);
    c.destroy_for_testing();
    covered
}

#[test]
fun set_heartbeat_stores_the_exponent_of_its_reading() {
    let mut ctx = tx_context::dummy();
    let mut c = fresh();
    c.set_heartbeat(NOTE, ONE, &reading_at(ONE, ONE, 7, &mut ctx), NOW + 1, NOW);
    assert_eq!(c.floor_price(), ONE);
    assert_eq!(c.floor_expo(), 7);
    assert!(c.covered(&reading_at(ONE, ONE, 7, &mut ctx), NOW));
    assert!(!c.covered(&reading_at(ONE, ONE, 8, &mut ctx), NOW));
    c.set_heartbeat(NOTE, ONE, &reading_at(ONE, ONE, 6, &mut ctx), NOW + 1, NOW);
    assert_eq!(c.floor_expo(), 6);
    assert!(!c.covered(&reading_at(ONE, ONE, 7, &mut ctx), NOW));
    c.set_heartbeat(NOTE, ONE, &reading_at(ONE, ONE, 9, &mut ctx), NOW + 1, NOW);
    assert_eq!(c.floor_expo(), 9);
    assert!(c.covered(&reading_at(ONE, ONE, 8, &mut ctx), NOW));
    c.destroy_for_testing();
}

/// The floor is 1.00 at exponent 8. At exponent 7 the same prices have a tenth of the magnitude.
#[test]
fun a_reading_one_exponent_below_the_floors_is_scaled_up_before_the_compare() {
    assert!(covers(ONE, 8, 20_000_000, 7));
    assert!(covers(ONE, 8, 10_000_000, 7));
    assert!(!covers(ONE, 8, 9_999_999, 7));
    assert!(!covers(ONE, 8, 5_000_000, 7));
    assert!(!covers(ONE + 1, 8, 10_000_000, 7));
    assert!(!covers(ONE + 9, 8, 10_000_000, 7));
    assert!(covers(ONE + 9, 8, 10_000_001, 7));
}

/// At exponent 9 the same prices have ten times the magnitude.
#[test]
fun a_reading_one_exponent_above_the_floors_is_compared_at_its_own_scale() {
    assert!(!covers(ONE, 8, 500_000_000, 9));
    assert!(!covers(ONE, 8, 999_999_999, 9));
    assert!(covers(ONE, 8, 1_000_000_000, 9));
    assert!(covers(ONE, 8, 2_000_000_000, 9));
    assert!(!covers(ONE, 8, 999_999_991, 9));
}

#[test]
fun the_lower_of_spot_and_ema_is_the_one_scaled() {
    let mut ctx = tx_context::dummy();
    let mut c = fresh();
    c.set_cover_for_testing(ONE, 8, NOW + 1);
    assert!(!c.covered(&reading_at(9_999_999, 20_000_000, 7, &mut ctx), NOW));
    assert!(!c.covered(&reading_at(20_000_000, 9_999_999, 7, &mut ctx), NOW));
    assert!(!c.covered(&reading_at(999_999_999, 2_000_000_000, 9, &mut ctx), NOW));
    assert!(!c.covered(&reading_at(2_000_000_000, 999_999_999, 9, &mut ctx), NOW));
    c.destroy_for_testing();
}

/// The widest gap `price::new` allows, at the largest u64 on either side: no abort, exact answers.
#[test]
fun a_gap_of_18_exponents_compares_the_largest_u64_exactly() {
    assert!(!covers(MAX, 0, MAX, 18));
    assert!(covers(MAX, 18, MAX, 0));
    assert!(covers(18, 0, 18_000_000_000_000_000_000, 18));
    assert!(!covers(18, 0, 17_999_999_999_999_999_999, 18));
    assert!(covers(18_000_000_000_000_000_000, 18, 18, 0));
    assert!(!covers(18_000_000_000_000_000_001, 18, 18, 0));
}

#[test, expected_failure(abort_code = 43_303, location = essey_v3::collateral)]
fun a_gap_of_19_exponents_aborts_43303() {
    covers(1, 19, 1, 0);
}

/// The expired and the never-covered branch answer before any exponent is read.
#[test]
fun an_expired_or_zero_floor_at_a_gap_of_19_is_uncovered_without_an_abort() {
    let mut ctx = tx_context::dummy();
    let mut c = fresh();
    let r = reading_at(1, 1, 0, &mut ctx);
    c.set_cover_for_testing(1, 19, NOW);
    assert!(!c.covered(&r, NOW));
    c.set_cover_for_testing(0, 19, NOW + 1);
    assert!(!c.covered(&r, NOW));
    c.destroy_for_testing();
}
