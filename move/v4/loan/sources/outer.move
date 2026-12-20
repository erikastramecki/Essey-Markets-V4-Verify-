/// The keeper's Seal outer layer (2026-12-05 §2.2 (W)). Every action proves the keeper opening encrypted to the
/// keeper key as `c1` and makes only `h1` public (`circuits/v4/loan_action/loan_action.circom` section 17); the SDK
/// Seal-encrypts `c1` under `keeper_key_id` of the new leaf, and `action::act` stores that outer layer with `h1`. A
/// leaf names no loan, so its key id is no link. The one fault left is an outer layer that does not open to a `c1`
/// matching `h1`, proved here with keys the pinned Seal set released.
module essey_v4::outer;

use essey_v3_config::domains::r;
use essey_v3_config::seal_servers;
use essey_v4::domains;
use essey_v4::seal_set_v2;
use essey_v4::state_book::StateBook;
use seal::bf_hmac_encryption::{Self as bf, EncryptedObject, PublicKey};
use std::type_name;
use sui::address;
use sui::bcs;
use sui::bls12381::g1_from_bytes;
use sui::event;
use sui::hash::blake2b256;
use sui::poseidon::poseidon_bn254;

/// `c1` = (e3x, e3y, kct[0..31]), each word 32 bytes big-endian.
const INNER_WORDS: u64 = 34;
const INNER_LEN: u64 = 1088;

const E_BAD_OUTER: u64 = 47_060;
const E_FAULT_KEYS: u64 = 47_061;
const E_OUTER_HONEST: u64 = 47_062;
const E_FAULTED: u64 = 47_063;

const SET_NONE: u8 = 0;
const SET_V1: u8 = 1;
const SET_V2: u8 = 2;

public struct OuterFaulted has copy, drop { leaf: u256 }

/// `blake2b256("ess4/kpr" ‖ bcs(leaf))`.
public fun keeper_key_id(leaf: u256): vector<u8> {
    let mut b = b"ess4/kpr";
    b.append(bcs::to_bytes(&leaf));
    blake2b256(&b)
}

public fun package_id(): address {
    address::from_ascii_bytes(type_name::with_original_ids<OuterFaulted>().address_string().as_bytes())
}

/// The write-time checks of V3's `collateral::put_ct`, so a fault is judged on content alone: this package, the
/// leaf's key id as id and aad, the pinned servers and threshold, and a blob of exactly `c1`'s length.
public(package) fun parse_for(leaf: u256, bytes: vector<u8>): EncryptedObject {
    let e = bf::parse_encrypted_object(bytes);
    let id = keeper_key_id(leaf);
    assert!(*e.package_id() == package_id() && *e.id() == id && *e.aad() == option::some(id), E_BAD_OUTER);
    assert!(pinned_set(&e) != SET_NONE && e.blob().length() == INNER_LEN, E_BAD_OUTER);
    e
}

/// Permissionless: the derived keys are the authorization, verified against the pinned set the stored outer layer
/// names, so a leaf written under v1 stays faultable after v2. An outer layer that opens to a `c1` matching the stored
/// `h1` aborts 47_062. The keys are read here and nowhere stored or emitted.
public fun prove_fault(book: &mut StateBook, leaf: u256, key_indices: vector<u64>, derived_keys: vector<vector<u8>>) {
    let (_, h1, outer, _) = book.record(leaf);
    let set = pinned_set(&outer);
    let verified = bf::verify_derived_keys(
        &derived_keys.map_ref!(|k| g1_from_bytes(k)),
        package_id(),
        keeper_key_id(leaf),
        &responder_keys(set, &key_indices, derived_keys.length()),
    );
    fault_inner(book, leaf, h1, bf::decrypt(&outer, &verified, &pinned_public_keys(set)));
}

fun fault_inner(book: &mut StateBook, leaf: u256, h1: u256, plain: Option<vector<u8>>) {
    assert!(!book.is_faulted(leaf), E_FAULTED);
    assert!(!matches(&plain, h1), E_OUTER_HONEST);
    book.mark_faulted(leaf);
    event::emit(OuterFaulted { leaf });
}

/// A canonical `c1`: the exact length, every word under r, and its digest `h1`.
fun matches(plain: &Option<vector<u8>>, h1: u256): bool {
    if (plain.is_none()) return false;
    let p = plain.borrow();
    if (p.length() != INNER_LEN) return false;
    let words = vector::tabulate!(INNER_WORDS, |i| be32(p, i * 32));
    words.all!(|w| *w < r()) && inner_digest(&words) == h1
}

/// `h1 = Poseidon16(DOM_V4K, c1[0..15])`, then `Poseidon16(., c1[15..30])`, then `Poseidon5(., c1[30..34])`.
public fun inner_digest(c1: &vector<u256>): u256 {
    let mut a = vector[domains::dom_v4k()];
    a.append(slice(c1, 0, 15));
    let mut b = vector[poseidon_bn254(&a)];
    b.append(slice(c1, 15, 30));
    let mut c = vector[poseidon_bn254(&b)];
    c.append(slice(c1, 30, INNER_WORDS));
    poseidon_bn254(&c)
}

fun slice(d: &vector<u256>, from: u64, to: u64): vector<u256> { vector::tabulate!(to - from, |i| d[from + i]) }

fun be32(p: &vector<u8>, at: u64): u256 {
    let mut x = 0u256;
    32u64.do!(|i| x = (x << 8) | (p[at + i] as u256));
    x
}

/// The pinned set whose threshold and whole server list the layer names, in any order; a mix of the two is neither.
fun pinned_set(e: &EncryptedObject): u8 {
    if (names_set(e, seal_servers::threshold(), &seal_servers::key_servers())) return SET_V1;
    if (names_set(e, seal_set_v2::threshold(), &seal_set_v2::key_servers())) return SET_V2;
    SET_NONE
}

fun names_set(e: &EncryptedObject, threshold: u8, servers: &vector<address>): bool {
    e.threshold() == threshold
        && e.services().length() == servers.length()
        && servers.all!(|s| e.services().contains(s))
}

fun set_keys(set: u8): (u8, vector<address>, vector<vector<u8>>) {
    if (set == SET_V1) return (seal_servers::threshold(), seal_servers::key_servers(), seal_servers::public_keys());
    (seal_set_v2::threshold(), seal_set_v2::key_servers(), seal_set_v2::public_keys())
}

/// `verify_derived_keys` pairs each key with the server at the same position, so the responders are built in answer
/// order (`move/v3/loan/sources/keeper.move` `responder_keys`). An index is a slot of `set`'s own server list.
fun responder_keys(set: u8, key_indices: &vector<u64>, key_count: u64): vector<PublicKey> {
    let (threshold, servers, pks) = set_keys(set);
    let count_ok = key_indices.length() == key_count;
    assert!(count_ok && key_count >= (threshold as u64), E_FAULT_KEYS);
    let mut seen = vector[];
    key_indices.map_ref!(|i| {
        assert!(*i < servers.length() && !seen.contains(i), E_FAULT_KEYS);
        seen.push_back(*i);
        bf::new_public_key(servers[*i].to_id(), pks[*i])
    })
}

fun pinned_public_keys(set: u8): vector<PublicKey> {
    let (_, servers, pks) = set_keys(set);
    servers.zip_map!(pks, |ks, pk| bf::new_public_key(ks.to_id(), pk))
}

/// The seam of V3's `ct_fault_plain_for_testing`: `plain` stands in for what `decrypt` returns, because derived keys
/// for the pinned set cannot be made offline. `prove_fault` is the real path.
#[test_only]
public fun fault_plain_for_testing(book: &mut StateBook, leaf: u256, plain: Option<vector<u8>>) {
    let (_, h1, _, _) = book.record(leaf);
    fault_inner(book, leaf, h1, plain);
}

/// An outer layer `parse_for` accepts for `leaf`, filler bytes where Seal's would be: the G2 generator as nonce,
/// servers indexed 1..n. `circuits/v4/loan_action/gen-inputs.mjs` `outerFixture` writes the same bytes.
#[test_only]
public fun fixture_for_testing(leaf: u256): vector<u8> {
    fixture_with(leaf, seal_servers::key_servers(), seal_servers::threshold())
}

/// `fixture_for_testing` under Seal set v2.
#[test_only]
public fun fixture_v2_for_testing(leaf: u256): vector<u8> {
    fixture_with(leaf, seal_set_v2::key_servers(), seal_set_v2::threshold())
}

#[test_only]
public fun fixture_with(leaf: u256, servers: vector<address>, threshold: u8): vector<u8> {
    let id = keeper_key_id(leaf);
    let mut b = vector[0u8];
    b.append(bcs::to_bytes(&package_id()));
    b.append(bcs::to_bytes(&id));
    b.push_back(servers.length() as u8);
    servers.length().do!(|i| {
        b.append(bcs::to_bytes(&servers[i]));
        b.push_back((i + 1) as u8);
    });
    b.push_back(threshold);
    b.push_back(0);
    b.append(*sui::group_ops::bytes(&sui::bls12381::g2_generator()));
    b.push_back(servers.length() as u8);
    servers.length().do!(|i| b.append(vector::tabulate!(32, |_| (0x61 + i) as u8)));
    b.append(vector::tabulate!(32, |_| 0x64));
    b.push_back(1);
    b.append(bcs::to_bytes(&vector::tabulate!(INNER_LEN, |_| 0x65u8)));
    b.push_back(1);
    b.append(bcs::to_bytes(&id));
    b.append(vector::tabulate!(32, |_| 0x66));
    b
}

#[test_only]
public fun matches_for_testing(plain: &Option<vector<u8>>, h1: u256): bool { matches(plain, h1) }

#[test_only]
public fun codes_for_testing(): vector<u64> { vector[E_BAD_OUTER, E_FAULT_KEYS, E_OUTER_HONEST, E_FAULTED] }
