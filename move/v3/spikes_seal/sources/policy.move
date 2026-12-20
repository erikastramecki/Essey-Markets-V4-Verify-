/// Throwaway testnet package for V3 spikes SP-04, SP-05 and SP-06.
/// Policies are dry-run entry functions. Slash and ct-fault decrypt on chain
/// and do not emit the plaintext.
module essey_v3_spikes_seal::policy;

use essey_v3_spikes_seal::vk;
use seal::bf_hmac_encryption::{Self as bf, PublicKey};
use std::type_name;
use sui::address;
use sui::bcs;
use sui::bls12381::g1_from_bytes;
use sui::clock::Clock;
use sui::groth16::{Self, PreparedVerifyingKey};
use sui::hash::blake2b256;
use sui::object::{Self, ID};
use sui::poseidon::poseidon_bn254;

const E_NO_ACCESS: u64 = 1;
const E_HONEST: u64 = 2;
const E_NOT_FAULT: u64 = 3;
const E_BAD: u64 = 4;

const ROLE_MEMBER: u8 = 0;
const ROLE_KEEPER: u8 = 1;
const THRESHOLD: u8 = 2;

/// C-SPEC §7.2 order: committee, NodeInfra, Ruby. Public keys read from the
/// key-server dynamic fields on testnet (2026-11-10).
const KS_COMMITTEE: address = @0xb012378c9f3799fb5b1a7083da74a4069e3c3f1c93de0b27212a5799ce1e1e98;
const KS_NODEINFRA: address = @0x5466b7df5c15b508678d51496ada8afab0d6f70a01c10613123382b1b8131007;
const KS_RUBY: address = @0x6068c0acb197dddbacd4746a9de7f025b2ed5a5b6c1b1ab44dade4426d141da2;

const PK_COMMITTEE: vector<u8> = x"b8068e916e76791ec188624be83cabe2563719ed991a9732e54e8a04271037bc5f3b35356b2f9e22b3f5aa84856800f219bc7472422ffcaced0c921f43b4f192662deb294c0639dbf0e2d00ade5483bcae7c70b25f9c8a1d3d21130ce441febe";
const PK_NODEINFRA: vector<u8> = x"b4a15c092fa80de33960f897f3e2330324b235430fd4780fb3c49b70305c602f03c2f49a430261fdbbc72cec52a5efef097265d7a47e794a7b1377edc80060c0f9d657a16b3fd8906d081b56197f110e31fec0e5222ea550347d423c99a9a737";
const PK_RUBY: vector<u8> = x"ad32b14db2d63ed925e7f81e179be66e4e586f12c08016c6294984f8f7f08b2a1dbcb578aca6277667491b64f160c71b16818e87096f9e85146dcc58e69f0c2ab7a27cbf1056fca68bc67e617a40879b21a3a8448cc75be29408385f4544a90a";

public struct Board has key {
    id: UID,
    pvk: PreparedVerifyingKey,
    n: u64,
}

public struct Badge has key {
    id: UID,
    role: u8,
    holder: address,
    expires_ms: u64,
}

public struct Gate has key {
    id: UID,
    loan_key: u256,
    round: u64,
    seq: u64,
    close_ms: u64,
    window_ms: u64,
    viewer: address,
    hb_expiry_ms: u64,
    floor: u64,
    price_id: ID,
    sealed_honest: vector<u8>,
    sealed_bad: vector<u8>,
    mark: u64,
    slashed: bool,
    faulted: bool,
    opened_len: u64,
}

fun init(ctx: &mut TxContext) {
    transfer::share_object(Board {
        id: object::new(ctx),
        pvk: groth16::prepare_verifying_key(&groth16::bn254(), &vk::vk()),
        n: 0,
    });
}

public fun create(
    loan_key: u256,
    round: u64,
    seq: u64,
    close_ms: u64,
    window_ms: u64,
    viewer: address,
    hb_expiry_ms: u64,
    floor: u64,
    price_id: address,
    sealed_honest: vector<u8>,
    sealed_bad: vector<u8>,
    mark: u64,
    ctx: &mut TxContext,
) {
    transfer::share_object(Gate {
        id: object::new(ctx),
        loan_key,
        round,
        seq,
        close_ms,
        window_ms,
        viewer,
        hb_expiry_ms,
        floor,
        price_id: object::id_from_address(price_id),
        sealed_honest,
        sealed_bad,
        mark,
        slashed: false,
        faulted: false,
        opened_len: 0,
    });
}

public fun mint_badge(role: u8, holder: address, expires_ms: u64, ctx: &mut TxContext) {
    assert!(role == ROLE_MEMBER || role == ROLE_KEEPER, E_BAD);
    transfer::transfer(Badge { id: object::new(ctx), role, holder, expires_ms }, holder);
}

public fun set_times(gate: &mut Gate, close_ms: u64, window_ms: u64, hb_expiry_ms: u64) {
    gate.close_ms = close_ms;
    gate.window_ms = window_ms;
    gate.hb_expiry_ms = hb_expiry_ms;
}

public fun set_floor(gate: &mut Gate, floor: u64) { gate.floor = floor; }

public fun set_viewer(gate: &mut Gate, viewer: address) { gate.viewer = viewer; }

public fun board_n(board: &Board): u64 { board.n }

// === identities (E-36: 32-byte blake2b256) ===

public fun window_id(loan_key: u256): vector<u8> {
    let mut b = b"ess3/window";
    b.append(bcs::to_bytes(&loan_key));
    blake2b256(&b)
}

public fun offer_id(loan_key: u256, round: u64, seq: u64): vector<u8> {
    let mut b = b"ess3/offer";
    b.append(bcs::to_bytes(&loan_key));
    b.append(bcs::to_bytes(&round));
    b.append(bcs::to_bytes(&seq));
    blake2b256(&b)
}

public fun sale_id(loan_key: u256, seq: u64): vector<u8> {
    let mut b = b"ess3/bid";
    b.append(bcs::to_bytes(&loan_key));
    b.append(bcs::to_bytes(&seq));
    blake2b256(&b)
}

public fun member_id(gate_id: address): vector<u8> {
    let mut b = b"ess3/member";
    b.append(bcs::to_bytes(&gate_id));
    blake2b256(&b)
}

public fun keeper_id(gate_id: address): vector<u8> {
    let mut b = b"ess3/kpr";
    b.append(bcs::to_bytes(&gate_id));
    blake2b256(&b)
}

public fun proof_id(): vector<u8> { blake2b256(&b"ess3/spike/proof") }

public fun mutate_id(): vector<u8> { blake2b256(&b"ess3/spike/mutate") }

public fun package_id(): address {
    address::from_ascii_bytes(type_name::with_original_ids<Gate>().address_string().as_bytes())
}

// === seal_approve* : key servers dry-run these and grant a key iff they return ===

entry fun seal_approve_window(id: vector<u8>, gate: &Gate, clock: &Clock) {
    check_window(id, gate, clock);
}

entry fun seal_approve_offer(id: vector<u8>, gate: &Gate, clock: &Clock, ctx: &TxContext) {
    check_offer(id, gate, clock, ctx);
}

entry fun seal_approve_sale(id: vector<u8>, gate: &Gate, clock: &Clock, ctx: &TxContext) {
    check_sale(id, gate, clock, ctx);
}

entry fun seal_approve_member(id: vector<u8>, gate: &Gate, badge: &Badge, clock: &Clock, ctx: &TxContext) {
    check_member(id, gate, badge, clock, ctx);
}

/// `price` is any shared object. The spike passes the live testnet Pyth
/// `PriceInfoObject` and checks its id. It does not call a Pyth getter.
entry fun seal_approve_keeper<T: key>(
    id: vector<u8>,
    gate: &Gate,
    price: &T,
    badge: &Badge,
    clock: &Clock,
    ctx: &TxContext,
) {
    check_keeper(id, gate, object::id(price), badge, clock, ctx);
}

entry fun seal_approve_proof(id: vector<u8>, board: &Board, pubs: vector<u8>, proof: vector<u8>) {
    check_proof(id, board, pubs, proof);
}

/// Length probe only. Accepts every non-empty id so a refusal is the key server's.
entry fun seal_approve_any(id: vector<u8>) {
    assert!(id.length() > 0, E_NO_ACCESS);
}

entry fun seal_approve_mutate(id: vector<u8>, board: &mut Board) {
    assert!(id == mutate_id(), E_NO_ACCESS);
    board.n = board.n + 1;
}

public(package) fun check_window(id: vector<u8>, gate: &Gate, clock: &Clock) {
    assert!(id == window_id(gate.loan_key), E_NO_ACCESS);
    let now = clock.timestamp_ms();
    assert!(now >= gate.close_ms, E_NO_ACCESS);
    assert!(now < gate.close_ms + gate.window_ms, E_NO_ACCESS);
}

public(package) fun check_offer(id: vector<u8>, gate: &Gate, clock: &Clock, ctx: &TxContext) {
    assert!(id == offer_id(gate.loan_key, gate.round, gate.seq), E_NO_ACCESS);
    check_window_fields(gate, clock);
    assert!(ctx.sender() == gate.viewer, E_NO_ACCESS);
}

public(package) fun check_sale(id: vector<u8>, gate: &Gate, clock: &Clock, ctx: &TxContext) {
    assert!(id == sale_id(gate.loan_key, gate.seq), E_NO_ACCESS);
    check_window_fields(gate, clock);
    assert!(ctx.sender() == gate.viewer, E_NO_ACCESS);
}

fun check_window_fields(gate: &Gate, clock: &Clock) {
    let now = clock.timestamp_ms();
    assert!(now >= gate.close_ms, E_NO_ACCESS);
    assert!(now < gate.close_ms + gate.window_ms, E_NO_ACCESS);
}

public(package) fun check_member(
    id: vector<u8>,
    gate: &Gate,
    badge: &Badge,
    clock: &Clock,
    ctx: &TxContext,
) {
    assert!(id == member_id(object::id(gate).to_address()), E_NO_ACCESS);
    assert!(badge.role == ROLE_MEMBER, E_NO_ACCESS);
    assert!(badge.holder == ctx.sender(), E_NO_ACCESS);
    assert!(clock.timestamp_ms() < badge.expires_ms, E_NO_ACCESS);
}

public(package) fun check_keeper(
    id: vector<u8>,
    gate: &Gate,
    price_id: ID,
    badge: &Badge,
    clock: &Clock,
    ctx: &TxContext,
) {
    assert!(id == keeper_id(object::id(gate).to_address()), E_NO_ACCESS);
    assert!(price_id == gate.price_id, E_NO_ACCESS);
    assert!(badge.role == ROLE_KEEPER, E_NO_ACCESS);
    assert!(badge.holder == ctx.sender(), E_NO_ACCESS);
    assert!(clock.timestamp_ms() < badge.expires_ms, E_NO_ACCESS);
    let now = clock.timestamp_ms();
    let uncovered = now >= gate.hb_expiry_ms || gate.floor == 0;
    assert!(uncovered, E_NO_ACCESS);
    let h = poseidon_bn254(&vector[gate.loan_key, (gate.floor as u256)]);
    assert!(h == h, E_NO_ACCESS);
}

public(package) fun check_proof(id: vector<u8>, board: &Board, pubs: vector<u8>, proof: vector<u8>) {
    assert!(id == proof_id(), E_NO_ACCESS);
    let h = poseidon_bn254(&vector[1u256, 2u256, 3u256]);
    assert!(h == h, E_NO_ACCESS);
    assert!(
        groth16::verify_groth16_proof(
            &groth16::bn254(),
            &board.pvk,
            &groth16::public_proof_inputs_from_bytes(pubs),
            &groth16::proof_points_from_bytes(proof),
        ),
        E_NO_ACCESS,
    );
}

// === on-chain decrypt (SP-05 pairs, SP-06 exposure) ===

public fun slash_bad(gate: &mut Gate, key_indices: vector<u64>, derived_keys: vector<vector<u8>>) {
    let plain = open(&gate.sealed_bad, offer_id_of(gate), &key_indices, &derived_keys);
    assert!(!opens_mark_opt(&plain, gate.mark), E_HONEST);
    gate.slashed = true;
    gate.opened_len = plain_len(&plain);
}

public fun slash_honest(gate: &mut Gate, key_indices: vector<u64>, derived_keys: vector<vector<u8>>) {
    let plain = open(&gate.sealed_honest, offer_id_of(gate), &key_indices, &derived_keys);
    assert!(!opens_mark_opt(&plain, gate.mark), E_HONEST);
    gate.slashed = true;
    gate.opened_len = plain_len(&plain);
}

public fun prove_ct_fault_bad(gate: &mut Gate, key_indices: vector<u64>, derived_keys: vector<vector<u8>>) {
    let plain = open(&gate.sealed_bad, offer_id_of(gate), &key_indices, &derived_keys);
    assert!(!opens_mark_opt(&plain, gate.mark), E_NOT_FAULT);
    gate.faulted = true;
    gate.opened_len = plain_len(&plain);
}

public fun prove_ct_fault_honest(gate: &mut Gate, key_indices: vector<u64>, derived_keys: vector<vector<u8>>) {
    let plain = open(&gate.sealed_honest, offer_id_of(gate), &key_indices, &derived_keys);
    assert!(!opens_mark_opt(&plain, gate.mark), E_NOT_FAULT);
    gate.faulted = true;
}

fun offer_id_of(gate: &Gate): vector<u8> { offer_id(gate.loan_key, gate.round, gate.seq) }

fun open(
    sealed: &vector<u8>,
    id: vector<u8>,
    key_indices: &vector<u64>,
    derived_keys: &vector<vector<u8>>,
): Option<vector<u8>> {
    let e = bf::parse_encrypted_object(*sealed);
    assert!(*e.package_id() == package_id(), E_BAD);
    assert!(*e.id() == id, E_BAD);
    assert!(*e.services() == key_server_addrs(), E_BAD);
    assert!(e.threshold() == THRESHOLD, E_BAD);
    let responders = responder_keys(key_indices, derived_keys.length());
    let verified = bf::verify_derived_keys(
        &derived_keys.map_ref!(|k| g1_from_bytes(k)),
        package_id(),
        id,
        &responders,
    );
    bf::decrypt(&e, &verified, &pinned_public_keys())
}

fun responder_keys(key_indices: &vector<u64>, key_count: u64): vector<PublicKey> {
    assert!(key_indices.length() == key_count && key_count >= (THRESHOLD as u64), E_BAD);
    let (servers, pks) = (key_server_addrs(), public_key_bytes());
    let mut seen = vector[];
    key_indices.map_ref!(|i| {
        assert!(*i < servers.length() && !seen.contains(i), E_BAD);
        seen.push_back(*i);
        bf::new_public_key(servers[*i].to_id(), pks[*i])
    })
}

fun pinned_public_keys(): vector<PublicKey> {
    key_server_addrs().zip_map!(public_key_bytes(), |ks, pk| bf::new_public_key(ks.to_id(), pk))
}

fun key_server_addrs(): vector<address> { vector[KS_COMMITTEE, KS_NODEINFRA, KS_RUBY] }

fun public_key_bytes(): vector<vector<u8>> { vector[PK_COMMITTEE, PK_NODEINFRA, PK_RUBY] }

#[test_only]
public(package) fun gate_for_testing(
    loan_key: u256,
    round: u64,
    seq: u64,
    close_ms: u64,
    window_ms: u64,
    viewer: address,
    hb_expiry_ms: u64,
    floor: u64,
    ctx: &mut TxContext,
): Gate {
    Gate {
        id: object::new(ctx),
        loan_key,
        round,
        seq,
        close_ms,
        window_ms,
        viewer,
        hb_expiry_ms,
        floor,
        price_id: object::id_from_address(@0x1),
        sealed_honest: vector[],
        sealed_bad: vector[],
        mark: 0,
        slashed: false,
        faulted: false,
        opened_len: 0,
    }
}

#[test_only]
public(package) fun destroy_for_testing(gate: Gate) {
    let Gate { id, .. } = gate;
    id.delete();
}

public(package) fun opens_mark(plain: &vector<u8>, mark: u64): bool {
    if (plain.length() < 8) return false;
    bcs::new(*plain).peel_u64() == mark
}

fun opens_mark_opt(plain: &Option<vector<u8>>, mark: u64): bool {
    if (plain.is_none()) return false;
    opens_mark(plain.borrow(), mark)
}

fun plain_len(plain: &Option<vector<u8>>): u64 {
    if (plain.is_none()) 0 else plain.borrow().length()
}

#[test]
fun fixture_proof_verifies() {
    let pvk = groth16::prepare_verifying_key(&groth16::bn254(), &vk::vk());
    assert!(groth16::verify_groth16_proof(
        &groth16::bn254(),
        &pvk,
        &groth16::public_proof_inputs_from_bytes(vk::pubs()),
        &groth16::proof_points_from_bytes(vk::proof()),
    ));
}

#[test]
fun ids_are_32_and_distinct() {
    let w = window_id(7);
    let o = offer_id(7, 0, 1);
    let s = sale_id(7, 1);
    assert!(w.length() == 32 && o.length() == 32 && s.length() == 32);
    assert!(w != o && o != s && w != s);
    assert!(proof_id().length() == 32 && mutate_id().length() == 32);
    assert!(proof_id() != mutate_id());
}

#[test]
fun marker_detects_the_honest_prefix() {
    let mut p = bcs::to_bytes(&42u64);
    p.append(b"rest");
    assert!(opens_mark(&p, 42));
    assert!(!opens_mark(&p, 43));
    let mut short = vector[1u8, 2u8];
    assert!(!opens_mark(&short, 42));
}

#[test]
fun pinned_keys_are_96_bytes() {
    let pks = public_key_bytes();
    assert!(pks.length() == 3);
    assert!(pks[0].length() == 96 && pks[1].length() == 96 && pks[2].length() == 96);
}
