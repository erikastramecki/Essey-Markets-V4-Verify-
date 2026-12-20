/// B's collateral record, embedded in `ShieldedLoan` (E-4). It exists unlocked from `new_request`
/// (E-18); `lock` sets the note and writes keeper ciphertext v0, once (E-32).
module essey_v3::collateral;

use essey_v3_config::seal_servers;
use essey_v3_market::price::Reading;
use seal::bf_hmac_encryption::{Self as bf, EncryptedObject};
use std::type_name;
use sui::address;
use sui::bcs;
use sui::hash::blake2b256;

const E_NO_COLLATERAL: u64 = 42_016;
const E_LOCKED: u64 = 42_024;
const E_BAD_CT: u64 = 43_301;
const E_FLOOR_EXPO: u64 = 43_303;
const E_CT_NOT_BORROWER: u64 = 43_304;
/// Keeper plaintext and Seal blob length, B §7.3. Measured once on a real Seal encryption.
const KEEPER_CT_LEN: u64 = 288;
/// `price::new` caps a reading's exponent at 18 (`move/v3/market/sources/price.move:48`), so two
/// exponents differ by at most 18 and a u64 times 10^18 is under 2^124.
const MAX_EXPO_GAP: u8 = 18;
/// PRV-25 (a): no keeper read on a loan that has not had time for its first heartbeat
/// (`/root/scopes/V3-PRIVACY-CYCLE3/SCOPE-R1-L2.md` D1).
const ACTIVATION_GRACE_MS: u64 = 600_000;

public struct Collateral has store {
    loan_key: u256,
    coll_pool: ID,
    coll_note: u256,
    floor_price: u64,
    /// Exponent magnitude of `floor_price`: that of the reading the heartbeat derived it from.
    floor_expo: u8,
    hb_expiry_ms: u64,
    hb_at_ms: u64,
    nonce: u64,
    keeper_ct: Option<EncryptedObject>,
    keeper_ct_version: u64,
    /// The last ciphertext the borrower wrote (design decision 0205, 0207): OPEN, settle or a top-up that
    /// consumed the borrower's pass. A write by anyone else leaves it as it is.
    borrower_ct: Option<BorrowerCt>,
    faulted: bool,
    locked: bool,
}

/// A borrower-written ciphertext with the lock it was written for: the note and the nonce as they
/// stand once the write's entry has landed, which is B §7.3 `nonce_at_ct`.
public struct BorrowerCt has drop, store {
    ct: EncryptedObject,
    version: u64,
    coll_note: u256,
    nonce: u64,
}

public(package) fun new(loan_key: u256, coll_pool: ID): Collateral {
    Collateral {
        loan_key,
        coll_pool,
        coll_note: 0,
        floor_price: 0,
        floor_expo: 0,
        hb_expiry_ms: 0,
        hb_at_ms: 0,
        nonce: 0,
        keeper_ct: option::none(),
        keeper_ct_version: 0,
        borrower_ct: option::none(),
        faulted: false,
        locked: false,
    }
}

/// Reached before lock only through `loan::lock_collateral`, which checks `note_commit` against
/// the commit the request stored. The ciphertext is the borrower's: a DRAFT exists only in the
/// transaction whose `request::new_request` consumed the borrower's pass (`request.move:59-60`).
/// OPEN, the one caller, rewrites nothing and ends with `next_nonce` (`liquidation.move:119`), so
/// the lock stands at the next nonce once it has landed.
public(package) fun lock(c: &mut Collateral, note_commit: u256, keeper_ct: vector<u8>) {
    assert!(!c.locked, E_LOCKED);
    c.locked = true;
    c.coll_note = note_commit;
    let landed = option::some(c.nonce + 1);
    put_ct(c, keeper_ct, landed);
}

/// B §6.6 step 9 for HEARTBEAT: the re-locked note, the floor, the expiry and when it was accepted.
/// `r` is the reading `floor_price` was derived from; the floor keeps its exponent.
public(package) fun set_heartbeat(
    c: &mut Collateral,
    coll_note: u256,
    floor_price: u64,
    r: &Reading,
    hb_expiry_ms: u64,
    now_ms: u64,
) {
    c.coll_note = coll_note;
    c.floor_price = floor_price;
    c.floor_expo = r.expo();
    c.hb_expiry_ms = hb_expiry_ms;
    c.hb_at_ms = now_ms;
}

/// B §6.6 step 9 for TOPUP: the lock is the re-locked note.
public(package) fun set_coll_note(c: &mut Collateral, coll_note: u256) { c.coll_note = coll_note }

/// B §6.6 step 9: every Health mode ends with `nonce + 1`, OPEN included.
public(package) fun next_nonce(c: &mut Collateral) { c.nonce = c.nonce + 1 }

/// `locked` clears (A3 1f), and so does the cover: a closed loan shows no floor (PRV-26 c). The caller
/// checks the state.
public(package) fun unlock(c: &mut Collateral): u256 {
    assert!(c.locked, E_NO_COLLATERAL);
    c.locked = false;
    clear_cover(c);
    c.coll_note
}

/// `by_borrower` is true only where the caller checked the borrower's pass tag in this call. The
/// caller writes after the note and the nonce of its entry are final.
public(package) fun write_ct(c: &mut Collateral, ct: vector<u8>, by_borrower: bool) {
    assert!(c.locked, E_NO_COLLATERAL);
    let landed = if (by_borrower) option::some(c.nonce) else option::none();
    put_ct(c, ct, landed);
}

/// B §7.5 with design decision 0205 and 0207: the one writer of `faulted`, and nothing clears it.
/// `version` names the ciphertext the caller judged. Only the retained borrower ciphertext faults
/// the loan, also after a third party's top-up replaced the current one. A third party's
/// ciphertext, current or not, faults nothing.
public(package) fun set_faulted(c: &mut Collateral, version: u64) {
    assert!(c.borrower_ct.is_some_and!(|b| b.version == version), E_CT_NOT_BORROWER);
    c.faulted = true;
}

/// The first write is v0, each later write is the stored version + 1. The key id names that
/// version and is also the AAD (B2), so an older ciphertext cannot be written back.
/// The blob is exactly `KEEPER_CT_LEN` bytes, so the ciphertext length says nothing about the loan.
/// `borrower_nonce` is some for a borrower's write: the nonce its lock stands at. That write
/// becomes the one retained borrower ciphertext. Any other write leaves the retained one alone.
fun put_ct(c: &mut Collateral, ct: vector<u8>, borrower_nonce: Option<u64>) {
    let e = bf::parse_encrypted_object(ct);
    let version = if (c.keeper_ct.is_some()) c.keeper_ct_version + 1 else 0;
    let key_id = keeper_key_id(c.loan_key, version);
    let pinned = *e.package_id() == package_id() && *e.id() == key_id;
    assert!(pinned && *e.aad() == option::some(key_id) && pinned_servers(&e), E_BAD_CT);
    assert!(e.blob().length() == KEEPER_CT_LEN, E_BAD_CT);
    c.keeper_ct = option::some(e);
    c.keeper_ct_version = version;
    borrower_nonce.do!(|nonce| {
        c.borrower_ct = option::some(BorrowerCt { ct: e, version, coll_note: c.coll_note, nonce });
    });
}

/// The key ids the keeper policy releases (B §7.2): the current ciphertext's and the retained
/// borrower ciphertext's, which a fault is proved on.
public(package) fun released_key_ids(c: &Collateral): vector<vector<u8>> {
    let mut ids = vector[keeper_key_id(c.loan_key, c.keeper_ct_version)];
    c.borrower_ct.do_ref!(|b| ids.push_back(keeper_key_id(c.loan_key, b.version)));
    ids
}

/// What a B §7.5 fault is judged on: the retained borrower ciphertext, its version, and the note
/// and nonce of the lock it was written for. Never the current ciphertext of a third party.
public(package) fun fault_target(c: &Collateral): (&EncryptedObject, u64, u256, u64) {
    assert!(c.borrower_ct.is_some(), E_NO_COLLATERAL);
    let b = c.borrower_ct.borrow();
    (&b.ct, b.version, b.coll_note, b.nonce)
}

public(package) fun pinned_servers(e: &EncryptedObject): bool {
    let servers = seal_servers::key_servers();
    e.threshold() == seal_servers::threshold()
        && e.services().length() == servers.length()
        && servers.all!(|s| e.services().contains(s))
}

/// E-36: `blake2b256("ess3/kpr" ‖ bcs(loan_key) ‖ bcs(version))`.
public(package) fun keeper_key_id(loan_key: u256, version: u64): vector<u8> {
    let mut b = b"ess3/kpr";
    b.append(bcs::to_bytes(&loan_key));
    b.append(bcs::to_bytes(&version));
    blake2b256(&b)
}

public(package) fun package_id(): address {
    address::from_ascii_bytes(type_name::with_original_ids<Collateral>().address_string().as_bytes())
}

public(package) fun is_locked(c: &Collateral): bool { c.locked }

public(package) fun coll_pool(c: &Collateral): ID { c.coll_pool }

public fun covered(c: &Collateral, r: &Reading, now_ms: u64): bool {
    now_ms < c.hb_expiry_ms && c.floor_price > 0 && at_or_above_floor(c, r)
}

/// `min(spot, ema) * 10^-r.expo >= floor_price * 10^-floor_expo`, exact: the side with the smaller
/// exponent is multiplied up in u128, so nothing is rounded. A gap over `MAX_EXPO_GAP` aborts.
fun at_or_above_floor(c: &Collateral, r: &Reading): bool {
    let (low, floor) = (r.spot().min(r.ema()) as u128, c.floor_price as u128);
    let gap = r.expo().diff(c.floor_expo);
    assert!(gap <= MAX_EXPO_GAP, E_FLOOR_EXPO);
    let scale = 10u128.pow(gap);
    if (r.expo() >= c.floor_expo) low >= floor * scale else low * scale >= floor
}

public fun coll_note(c: &Collateral): u256 {
    assert!(c.locked, E_NO_COLLATERAL);
    c.coll_note
}

public fun floor_price(c: &Collateral): u64 { c.floor_price }

public fun floor_expo(c: &Collateral): u8 { c.floor_expo }

public fun hb_expiry_ms(c: &Collateral): u64 { c.hb_expiry_ms }

public fun hb_at_ms(c: &Collateral): u64 { c.hb_at_ms }

public fun nonce(c: &Collateral): u64 { c.nonce }

public(package) fun keeper_ct_version(c: &Collateral): u64 { c.keeper_ct_version }

/// Whether the current ciphertext is the retained borrower one.
public fun ct_by_borrower(c: &Collateral): bool {
    c.borrower_ct.is_some_and!(|b| b.version == c.keeper_ct_version)
}

public fun faulted(c: &Collateral): bool { c.faulted }

/// A cover is proven against one debt, so new terms void it: `covered` is false at floor 0, and
/// `hb_at_ms` 0 lets the borrower heartbeat at once (design decision 0151 §0189 Q1).
public(package) fun clear_cover(c: &mut Collateral) {
    c.floor_price = 0;
    c.floor_expo = 0;
    c.hb_expiry_ms = 0;
    c.hb_at_ms = 0;
}

/// At settle: new terms clear the cover, and `keeper::check_loan_by!` releases nothing at floor 0
/// until `hb_expiry_ms` passes, so the borrower has the grace to land a first heartbeat.
public(package) fun start_grace(c: &mut Collateral, now_ms: u64) {
    clear_cover(c);
    c.hb_expiry_ms = now_ms + ACTIVATION_GRACE_MS;
}

#[test_only]
public fun set_cover_for_testing(c: &mut Collateral, floor_price: u64, floor_expo: u8, hb_expiry_ms: u64) {
    c.floor_price = floor_price;
    c.floor_expo = floor_expo;
    c.hb_expiry_ms = hb_expiry_ms;
}

#[test_only]
public fun set_hb_at_for_testing(c: &mut Collateral, hb_at_ms: u64) { c.hb_at_ms = hb_at_ms }

#[test_only]
public fun destroy_for_testing(c: Collateral) {
    let Collateral { .. } = c;
}
