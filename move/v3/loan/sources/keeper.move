/// B §7.2 with MASTER E-10, E-35 and E-36: one `KeeperRegistry` per PassKey, the fault `prove_ct_fault` (B §7.5), and
/// the keeper Seal policy behind `seal_approve_keeper_proof` (a domain 3 pass, SP-04(b)
/// `spikes/v3/SPIKE-RESULTS.md:231`), which binds the requester through `membership::from_proof` for domain 3. The
/// badge path is retired (privacy closeout H7 c): one badge showed Seal one session address across every loan it
/// read, so keepers use passes only. Seal dry-runs a PTB of `seal_approve*` calls in this package only
/// (SPIKE-RESULTS.md:211), so the policy reads the price object itself through the market's oracle.
module essey_v3::keeper;

use essey_v3::collateral::{Self, Collateral};
use essey_v3::loan::{Self, ShieldedLoan};
use essey_v3_config::domains;
use essey_v3_config::seal_servers;
use essey_v3_market::market::Market;
use essey_v3_market::price::Reading;
use essey_v3_oracle_pyth::pyth_oracle::{Self, PythOracleInverse};
use essey_v3_oracle_local::standin;
use essey_v3_oracle_local::standin_oracle;
use privacy_v3::membership::{Self, Membership, PassAdminCap, PassKey};
use pyth::price_info::PriceInfoObject;
use seal::bf_hmac_encryption::{Self as bf, PublicKey};
use std::type_name;
use sui::bls12381::g1_from_bytes;
use sui::clock::Clock;
use sui::poseidon::poseidon_bn254;

const E_KEEPER_ID: u64 = 43_201;
const E_KEEPER_STATE: u64 = 43_202;
const E_KEEPER_MARKET: u64 = 43_203;
const E_COVERED: u64 = 43_204;
const E_REGISTRY_KEY: u64 = 43_207;
const E_BADGE_TTL: u64 = 43_211;
const E_CT_HONEST: u64 = 43_212;
const E_FAULT_KEYS: u64 = 43_213;
const E_BADGE_RETIRED: u64 = 43_214;

/// `mint_badge` adds the TTL to the clock, and an unbounded TTL made that sum overflow, so the
/// registry could never mint (R1 F4). Below 2^63 ms on the clock the sum now fits a u64.
const MAX_BADGE_TTL_MS: u64 = 1 << 63;
/// Keeper plaintext layout 2: the terms block is `[TERMS_AT, TERMS_END)`, zeros to `PLAIN_LEN`.
const LAYOUT: u8 = 2;
const TERMS_AT: u64 = 114;
const TERMS_END: u64 = 194;
const PLAIN_LEN: u64 = 288;
/// Every honest write sets `nonce_at_ct` to the retained nonce, a gap of 0. A borrower-chosen gap ran `prove_ct_fault`
/// out of gas past about 1,800 re-locks, so a real fault could not be proved. At 8 the fault measured 26,182 units.
const MAX_CT_ROLL: u64 = 8;
/// `ess3/terms`, big-endian ASCII (Z1 freeze §2; `circuits/v3/lib/domains_z1.circom`).
const DOM_TERMS: u256 = 479088691369025903684979;

public struct KeeperRegistry has key {
    id: UID,
    pass_key: ID,
    badge_ttl_ms: u64,
}

/// Retired with `mint_badge` (H7 c): no new badge is minted, and one already held can only be burned. The struct
/// stays because an upgrade cannot remove it.
public struct Badge has key {
    id: UID,
    registry: ID,
    role: u8,
    holder: address,
    epoch: u64,
    expires_ms: u64,
}

/// No longer emitted: `mint_badge` is retired. The struct stays because an upgrade cannot remove it.
#[allow(unused_field)]
public struct BadgeMinted has copy, drop { id: ID }

/// The registry is the `room` a pass proves for, so a pass for one registry mints nothing in another.
public fun new_registry(_: &PassAdminCap, key: &PassKey, badge_ttl_ms: u64, ctx: &mut TxContext): ID {
    assert!(badge_ttl_ms > 0 && badge_ttl_ms <= MAX_BADGE_TTL_MS, E_BADGE_TTL);
    let reg = KeeperRegistry { id: object::new(ctx), pass_key: object::id(key), badge_ttl_ms };
    let id = object::id(&reg);
    transfer::share_object(reg);
    id
}

/// Retired with the badge Seal path (H7 c). The signature stays for upgrade compatibility.
public fun mint_badge(
    _reg: &KeeperRegistry,
    _key: &PassKey,
    _tag: u256,
    _pass_expires_ms: u64,
    _proof: vector<u8>,
    _clock: &Clock,
    _ctx: &mut TxContext,
) {
    abort E_BADGE_RETIRED
}

public fun burn_badge(b: Badge) {
    let Badge { id, registry: _, role: _, holder: _, epoch: _, expires_ms: _ } = b;
    id.delete();
}

entry fun seal_approve_keeper_proof<C, L>(
    id: vector<u8>,
    l: &ShieldedLoan<C, L>,
    m: &Market<C, L>,
    price: &PriceInfoObject,
    key: &PassKey,
    reg: &KeeperRegistry,
    tag: u256,
    pass_expires_ms: u64,
    proof: vector<u8>,
    nonce: u256,
    clock: &Clock,
    ctx: &TxContext,
) {
    check_loan(&id, l, m, price, clock);
    check_pass(key, reg, tag, pass_expires_ms, proof, nonce, clock, ctx);
}

/// TEST-ONLY: `seal_approve_keeper_proof` on a market bound to the stand-in oracle.
entry fun seal_approve_keeper_proof_standin<C, L>(
    id: vector<u8>,
    l: &ShieldedLoan<C, L>,
    m: &Market<C, L>,
    price: &standin::PriceInfoObject,
    key: &PassKey,
    reg: &KeeperRegistry,
    tag: u256,
    pass_expires_ms: u64,
    proof: vector<u8>,
    nonce: u256,
    clock: &Clock,
    ctx: &TxContext,
) {
    check_loan_by!(&id, l, m, clock, || read_standin(m, price, clock));
    check_pass(key, reg, tag, pass_expires_ms, proof, nonce, clock, ctx);
}

/// B §7.2 conditions 1-3 in order. The two branches that need no price run first, so a stale feed
/// cannot block a keeper once the heartbeat has expired. REFI_BIDDING passes with ACTIVE: a loan in
/// a refi round can be liquidated and cannot be heartbeated (MASTER E-30, design decision 0147).
fun check_loan<C, L>(id: &vector<u8>, l: &ShieldedLoan<C, L>, m: &Market<C, L>, price: &PriceInfoObject, clock: &Clock) {
    check_loan_by!(id, l, m, clock, || read(m, price, clock));
}

/// `$read` runs only when the heartbeat is live and has a floor, so the first two branches need no price.
macro fun check_loan_by<$C, $L>(
    $id: &vector<u8>,
    $l: &ShieldedLoan<$C, $L>,
    $m: &Market<$C, $L>,
    $clock: &Clock,
    $read: || -> Reading,
) {
    let (id, l, m, clock) = ($id, $l, $m, $clock);
    let c = l.coll();
    assert!(collateral::released_key_ids(c).contains(id), E_KEEPER_ID);
    let state = l.state();
    assert!(state == loan::state_active() || state == loan::state_refi_bidding(), E_KEEPER_STATE);
    assert!(object::id(m) == l.market_id(), E_KEEPER_MARKET);
    let now = clock.timestamp_ms();
    // Floor 0 with a live expiry is the settle grace (`collateral::start_grace`), not a lapse (PRV-25 a).
    let uncovered = now >= c.hb_expiry_ms() || (c.floor_price() != 0 && !c.covered(&$read(), now));
    assert!(uncovered, E_COVERED);
}

/// The stand-in reading, refused by `assert_reading` (45_009) unless the market is bound to this feed.
fun read_standin<C, L>(m: &Market<C, L>, price: &standin::PriceInfoObject, clock: &Clock): Reading {
    let r = standin_oracle::read(price, clock);
    m.assert_reading(&r);
    r
}

/// The reading the market accepts: `read_inverse` for a market made with `PythOracleInverse`,
/// `read` otherwise. `assert_reading` refuses a reading of any other oracle or feed (45_009).
fun read<C, L>(m: &Market<C, L>, price: &PriceInfoObject, clock: &Clock): Reading {
    let (oracle, _) = m.oracle_of();
    let r = if (oracle == type_name::with_original_ids<PythOracleInverse>()) {
        pyth_oracle::read_inverse(price, clock)
    } else {
        pyth_oracle::read(price, clock)
    };
    m.assert_reading(&r);
    r
}

fun check_pass(
    key: &PassKey,
    reg: &KeeperRegistry,
    tag: u256,
    pass_expires_ms: u64,
    proof: vector<u8>,
    nonce: u256,
    clock: &Clock,
    ctx: &TxContext,
) {
    let registry = object::id(reg);
    assert!(reg.pass_key == object::id(key), E_REGISTRY_KEY);
    let domain = membership::domain_keeper();
    let m = membership::from_proof(key, tag, pass_expires_ms, proof, registry, option::none(), nonce, domain, clock, ctx);
    read_pass(m, reg);
}

/// A read takes a fresh non-zero nonce, so no two reads show the same tag (PRV-16). Nonce 0 is the mint's.
fun read_pass(m: Membership, reg: &KeeperRegistry) { m.consume_for_keeper_read(object::id(reg)) }

/// B §7.5, permissionless: the derived keys are the authorization (design decision 0200 batch 5 item 4).
/// They are verified against the pinned Seal set for the key id of the retained borrower ciphertext
/// (`collateral::fault_target`) and decrypt it, never a third party's top-up ciphertext (0280).
/// A plaintext that opens the lock that ciphertext was written for and the terms commit is honest and
/// aborts 43_212. Otherwise the loan is marked for `liquidation::fault_liquidate`. The keys are read
/// here and nowhere stored or emitted.
public fun prove_ct_fault<C, L>(
    l: &mut ShieldedLoan<C, L>,
    key_indices: vector<u64>,
    derived_keys: vector<vector<u8>>,
) {
    check_faultable(l);
    let plain = open_ct(l, &key_indices, &derived_keys);
    fault_inner(l, plain);
}

fun check_faultable<C, L>(l: &ShieldedLoan<C, L>) {
    l.check_version();
    let state = l.state();
    assert!(state == loan::state_active() || state == loan::state_refi_bidding(), E_KEEPER_STATE);
}

/// The `sale_room::open_bid` path over `keeper_key_id` of the retained borrower version, so keys for
/// any other ciphertext of this loan do not verify.
fun open_ct<C, L>(
    l: &ShieldedLoan<C, L>,
    key_indices: &vector<u64>,
    derived_keys: &vector<vector<u8>>,
): Option<vector<u8>> {
    let (ct, version, _, _) = l.coll().fault_target();
    let responders = responder_keys(key_indices, derived_keys.length());
    let verified = bf::verify_derived_keys(
        &derived_keys.map_ref!(|k| g1_from_bytes(k)),
        collateral::package_id(),
        collateral::keeper_key_id(l.loan_key(), version),
        &responders,
    );
    bf::decrypt(ct, &verified, &pinned_public_keys())
}

fun fault_inner<C, L>(l: &mut ShieldedLoan<C, L>, plain: Option<vector<u8>>) {
    let (_, version, coll_note, nonce) = l.coll().fault_target();
    let honest = opens(&plain, l.loan_key(), coll_note, nonce, l.terms_commit());
    assert!(!honest, E_CT_HONEST);
    l.coll_mut().set_faulted(version);
    l.emit_updated();
}

/// B §7.3 plaintext, layout version 2 (Z1 scope §9, PRV-25 c), big-endian: version 2 at 0, flags at 1, `loan_key`
/// at 2, `borrowerPk` at 34, `collAmt` at 66, `collBlind` at 74, `nonce_at_ct` at 106, the terms block at 114
/// (`owed` u64, `maturity_s` u64, `lenderPk`, `hRest`), zero pad from 194. The keeper holds `hRest` in place of the
/// principal, the rate, the lender's enc point and the salt, and rebuilds `terms = Poseidon6(DOM_TERMS, owed,
/// maturity_s, borrowerPk, lenderPk, hRest)` (`circuits/v3/lib/terms2.circom`). `decrypt` returns the 288 bytes
/// `collateral::put_ct` fixed (`hmac256ctr::decrypt` keeps the length), so the ciphertext length is unchanged.
/// Bit 0 is not required, it is 0 at OPEN (design decision 0313); clear, it needs a zero terms block (0319).
/// The opening is the lock as it stood at `nonce_at_ct`. Each heartbeat re-blinds it under its own
/// nonce and keeps the amount (`health.circom:369`, fee base 0), so the blind is rolled forward to
/// `nonce`, the retained lock's. A `nonce_at_ct` past `nonce` or more than `MAX_CT_ROLL` behind it, or a field at or
/// past R, does not open.
fun opens(plain: &Option<vector<u8>>, loan_key: u256, coll_note: u256, nonce: u64, terms_commit: u256): bool {
    if (plain.is_none()) return false;
    let p = plain.borrow();
    if (p[0] != LAYOUT || (p[1] & 0xFE) != 0 || be(p, 2, 32) != loan_key) return false;
    if (!zero(p, TERMS_END, PLAIN_LEN - TERMS_END)) return false;
    if ((p[1] & 1) == 0 && !zero(p, TERMS_AT, TERMS_END - TERMS_AT)) return false;
    let borrower_pk = be(p, 34, 32);
    let coll_amt = be(p, 66, 8);
    let mut blind = be(p, 74, 32);
    let nonce_at_ct = be(p, 106, 8) as u64;
    let (owed, maturity_s, lender_pk, h_rest) = (be(p, 114, 8), be(p, 122, 8), be(p, 130, 32), be(p, 162, 32));
    let r = domains::r();
    if (!vector[borrower_pk, blind, lender_pk, h_rest].all!(|x| *x < r)) return false;
    if (nonce_at_ct > nonce || nonce - nonce_at_ct > MAX_CT_ROLL) return false;
    (nonce - nonce_at_ct).do!(|i| {
        blind = poseidon_bn254(&vector[domains::dom_blind(), blind, 0, (nonce_at_ct + i) as u256]);
    });
    let lock_pk = poseidon_bn254(&vector[domains::dom_lock_coll(), loan_key, borrower_pk, 0]);
    let terms = poseidon_bn254(&vector[DOM_TERMS, owed, maturity_s, borrower_pk, lender_pk, h_rest]);
    poseidon_bn254(&vector[coll_amt, lock_pk, blind]) == coll_note && terms == terms_commit
}

fun be(p: &vector<u8>, at: u64, len: u64): u256 {
    let mut x = 0u256;
    len.do!(|i| x = (x << 8) | (p[at + i] as u256));
    x
}

fun zero(p: &vector<u8>, at: u64, len: u64): bool { vector::tabulate!(len, |i| p[at + i]).all!(|b| *b == 0) }

/// `verify_derived_keys` pairs each key with the server at the same position, so the responders are
/// built in answer order (`sale_room.move:716-727`).
fun responder_keys(key_indices: &vector<u64>, key_count: u64): vector<PublicKey> {
    let count_ok = key_indices.length() == key_count;
    assert!(count_ok && key_count >= (seal_servers::threshold() as u64), E_FAULT_KEYS);
    let (servers, pks) = (seal_servers::key_servers(), seal_servers::public_keys());
    let mut seen = vector[];
    key_indices.map_ref!(|i| {
        assert!(*i < servers.length() && !seen.contains(i), E_FAULT_KEYS);
        seen.push_back(*i);
        bf::new_public_key(servers[*i].to_id(), pks[*i])
    })
}

fun pinned_public_keys(): vector<PublicKey> {
    seal_servers::key_servers().zip_map!(seal_servers::public_keys(), |ks, pk| {
        bf::new_public_key(ks.to_id(), pk)
    })
}

public fun registry_of(b: &Badge): ID { b.registry }

public fun role(b: &Badge): u8 { b.role }

public fun holder(b: &Badge): address { b.holder }

public fun epoch(b: &Badge): u64 { b.epoch }

public fun expires_ms(b: &Badge): u64 { b.expires_ms }

#[test_only]
public fun seal_approve_keeper_proof_for_testing<C, L>(
    id: vector<u8>,
    l: &ShieldedLoan<C, L>,
    m: &Market<C, L>,
    price: &PriceInfoObject,
    key: &PassKey,
    reg: &KeeperRegistry,
    tag: u256,
    pass_expires_ms: u64,
    proof: vector<u8>,
    nonce: u256,
    clock: &Clock,
    ctx: &TxContext,
) {
    seal_approve_keeper_proof(id, l, m, price, key, reg, tag, pass_expires_ms, proof, nonce, clock, ctx)
}

/// The proof entry past `from_proof`: no keeper pass fixture has a non-zero nonce (R1-LANE-P-INTERFACE §1).
#[test_only]
public fun seal_approve_keeper_pass_for_testing<C, L>(
    id: vector<u8>,
    l: &ShieldedLoan<C, L>,
    m: &Market<C, L>,
    price: &PriceInfoObject,
    pass: Membership,
    reg: &KeeperRegistry,
    clock: &Clock,
) {
    check_loan(&id, l, m, price, clock);
    read_pass(pass, reg);
}

#[test_only]
public fun seal_approve_keeper_pass_standin_for_testing<C, L>(
    id: vector<u8>,
    l: &ShieldedLoan<C, L>,
    m: &Market<C, L>,
    price: &standin::PriceInfoObject,
    pass: Membership,
    reg: &KeeperRegistry,
    clock: &Clock,
) {
    check_loan_by!(&id, l, m, clock, || read_standin(m, price, clock));
    read_pass(pass, reg);
}

#[test_only]
public fun seal_approve_keeper_proof_standin_for_testing<C, L>(
    id: vector<u8>,
    l: &ShieldedLoan<C, L>,
    m: &Market<C, L>,
    price: &standin::PriceInfoObject,
    key: &PassKey,
    reg: &KeeperRegistry,
    tag: u256,
    pass_expires_ms: u64,
    proof: vector<u8>,
    nonce: u256,
    clock: &Clock,
    ctx: &TxContext,
) {
    seal_approve_keeper_proof_standin(id, l, m, price, key, reg, tag, pass_expires_ms, proof, nonce, clock, ctx)
}

/// design decision 0039 Q5 seam (0200 batch 5 item 1): `plain` stands in for what `decrypt` returns,
/// because derived keys for the pinned set cannot be made offline. Every caller is a test;
/// `prove_ct_fault` is the real path.
#[test_only]
public fun ct_fault_plain_for_testing<C, L>(l: &mut ShieldedLoan<C, L>, plain: Option<vector<u8>>) {
    check_faultable(l);
    fault_inner(l, plain);
}

#[test_only]
public fun opens_for_testing(
    plain: &Option<vector<u8>>,
    loan_key: u256,
    coll_note: u256,
    nonce: u64,
    terms_commit: u256,
): bool {
    opens(plain, loan_key, coll_note, nonce, terms_commit)
}
