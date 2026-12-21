/// Membership v4 (V4-3, H9): the credential's expiry is a private input of the proof.
/// TEST-ONLY KEY: "ESSEY V4 TESTNET TEST-ONLY — NOT A CEREMONY", one single-party setup, testnet only.
/// Hashes in V4-TESTNET-NOTES.md. Mainnet needs the real ceremony key.
/// Gate 1: the verifying key is this module constant. A caller cannot pass one.
/// Gate 3: `from_proof` and `from_proof_seal` are the only constructors in published bytecode.
///
/// Statement: circuits/v4/membership/membership_v4.circom. Public lanes, in order:
/// tag, ctx, horizon_ms, epoch, issuerAx, issuerAy, nonce. Seven lanes (Sui's cap is 8).
/// ctx = Poseidon(DOM_MCTX, domain, roomLo, roomHi, bindLo, bindHi).
///   domain 1 SENDER and domain 3 KEEPER bind `ctx.sender()`.
///   domain 2 SPEND binds n0 as 32 bytes big-endian.
///   domain 4 SEAL binds a `SealContext`, which hashes the viewer. It proves on circuit lane 1: the circuit admits
///   only {1, 2, 3}, and a prefixed blake2b256 is no address preimage.
///
/// No entry takes an expiry or a time. `horizons` derives both accepted horizon lanes from the clock and
/// `assert_proved` runs the verifier on both, every time, so neither an argument nor the gas shows which one a
/// proof was made for. Each horizon is later than the clock and the circuit proves horizon_ms < expiry, so a
/// proof that verifies is from a credential that has not expired.
///
/// The issuer signs Poseidon(DOM_MCRED, commit, expiry, epoch, role), role 0 MEMBER or 1 KEEPER. Move supplies
/// `key.epoch`, so `bump_epoch` revokes older passes. An issuer key belongs for good to the role of the first
/// PassKey rotated to it (EIssuerKeyRole); a key and its negation (r - ax, ay) are one key for that claim.
module essey_v4_membership::membership;

use sui::address;
use sui::bcs;
use sui::clock::Clock;
use sui::dynamic_field as df;
use sui::groth16;
use sui::hash::blake2b256;
use sui::poseidon::poseidon_bn254;

const R: u256 = 21888242871839275222246405745257275088548364400416034343698204186575808495617;
const BJJ_A: u256 = 168700;
const BJJ_D: u256 = 168696;
const DOM_MCTX: u256 = 1871440201759651492984; // ess4/mctx

const DOMAIN_SENDER: u8 = 1;
const DOMAIN_SPEND: u8 = 2;
const DOMAIN_KEEPER: u8 = 3;
const DOMAIN_SEAL: u8 = 4;
const ROLE_MEMBER: u8 = 0;
const ROLE_KEEPER: u8 = 1;
const HORIZON_STEP_MS: u64 = 3_600_000;
/// Code runs only on a key at exactly this version, so a deprecated package's calls are refused cleanly (
/// 2026-12-19); `migrate` moves an older key here.
const VERSION: u16 = 1;
const SEAL_LIST: vector<u8> = b"essey-v4/seal/list";
const SEAL_BID: vector<u8> = b"essey-v4/seal/bid";
const SEAL_OFFER: vector<u8> = b"essey-v4/seal/offer";
const SEAL_FUNDS: vector<u8> = b"essey-v4/seal/funds";

const EBadProof: u64 = 41_101;
const EBadKey: u64 = 41_103;
const ENonCanonicalTag: u64 = 41_104;
const EWrongBinding: u64 = 41_105;
const ENonCanonicalN0: u64 = 41_106;
const ERoomNonce: u64 = 41_107;
const EWrongRole: u64 = 41_108;
const EIssuerKeyRole: u64 = 41_109;
const EVkUnset: u64 = 41_110;
const EBadLength: u64 = 41_111;
const EVersion: u64 = 41_112;

const SETUP_TEST_ONLY: bool = true;
const VK: vector<u8> = x"c7e253d6dbb0b365b15775ae9f8aa0ffcc1c8cde0bd7a4e8c0b376b0d92952a444d2615ebda233e141f4ca0a1270e1269680b20507d55f6872540af6c1bc2424dba1298a9727ff392b6f7f48b3e88e20cf925b7024be9992d3bbfae8820a0907edf692d95cbdde46ddda5ef7d422436779445c5e66006a42761e1f12efde0018c212f3aeb785e49712e7a9353349aaf1255dfb31b7bf60723a480d9293938e19925fb11dfeff01ac142e1fd15665d9d9598397d43293ba4b4d8626885a21422d06235d00b4f7ef2f95a49fce8eb9a2b58e0cddba23f0795ba8e8b1a7830ee0a60800000000000000a10bd5fc20f3bf27eba5766f794ebb726b3371e6ce81cbfa25f7c6349841468fe3cd222942ddd7f1162c33e222c9473a63d97fc79e52f809b3068ffcd127a50461a8428f777c5f89e3413cb58085a3b992e0b858ddf5e8ce7cc4c626467e050291aa7a9f11f9ea71af81434ca159e019e68389ca1fa3725dbf90acd7492491aa7db14fa61ffc928bfd858e7a3aae38194bc26f2618e550ae792ddc411883158d3cefa9982116284e2edd6c8dda7d0cebacd8f98425ac01d3ddcfc45f6b1f08a8c6ae83dcc372c7335fa4bbfb48f14f3692d14a6d443331372d996a2e7bb3ec8c158c587f7a11cdb7e3af0e97f58045048a7c6a3a9bd069f5b6d054afff9cb786";

public struct PassAdminCap has key, store { id: UID }

public struct IssuerKey has copy, drop, store { ax: u256, ay: u256 }

public struct PassKey has key {
    id: UID,
    ax: u256,
    ay: u256,
    version: u64,
    epoch: u64,
    role: u8,
    code_version: u16,
}

/// Neither constructor takes a `TxContext`: the caller passes the viewer.
public struct SealContext has copy, drop { room: ID, bind: vector<u8> }

public struct Membership {
    tag: u256,
    room: ID,
    n0: Option<u256>,
    nonce: u256,
    domain: u8,
    role: u8,
    seal: Option<SealContext>,
}

fun init(ctx: &mut TxContext) {
    transfer::transfer(PassAdminCap { id: object::new(ctx) }, ctx.sender());
    transfer::share_object(PassKey {
        id: object::new(ctx),
        ax: 0,
        ay: 0,
        version: 0,
        epoch: 0,
        role: ROLE_MEMBER,
        code_version: VERSION,
    });
}

public fun setup_test_only(): bool { SETUP_TEST_ONLY }

public fun domain_sender(): u8 { DOMAIN_SENDER }

public fun domain_spend(): u8 { DOMAIN_SPEND }

public fun domain_keeper(): u8 { DOMAIN_KEEPER }

public fun role_member(): u8 { ROLE_MEMBER }

public fun role_keeper(): u8 { ROLE_KEEPER }

public fun new_pass_key(_: &PassAdminCap, role: u8, ctx: &mut TxContext): ID {
    assert!(role == ROLE_MEMBER || role == ROLE_KEEPER, EBadKey);
    let key = PassKey {
        id: object::new(ctx),
        ax: 0,
        ay: 0,
        version: 0,
        epoch: 0,
        role,
        code_version: VERSION,
    };
    let id = object::id(&key);
    transfer::share_object(key);
    id
}

public fun rotate(cap: &mut PassAdminCap, key: &mut PassKey, ax: u256, ay: u256) {
    check_version(key);
    assert!(ax < R && ay < R, EBadKey);
    assert!(!(ax == 0 && ay == 1), EBadKey);
    assert!(on_curve(ax, ay), EBadKey);
    claim_issuer_key(cap, IssuerKey { ax: ax.min(R - ax), ay }, key.role);
    key.ax = ax;
    key.ay = ay;
    key.version = key.version + 1;
}

fun claim_issuer_key(cap: &mut PassAdminCap, issuer: IssuerKey, role: u8) {
    if (!df::exists(&cap.id, issuer)) return df::add(&mut cap.id, issuer, role);
    assert!(*df::borrow<IssuerKey, u8>(&cap.id, issuer) == role, EIssuerKeyRole);
}

public fun bump_epoch(_: &PassAdminCap, key: &mut PassKey) {
    check_version(key);
    key.epoch = key.epoch + 1;
}

public fun migrate(_: &PassAdminCap, key: &mut PassKey) {
    assert!(key.code_version < VERSION, EVersion);
    key.code_version = VERSION;
}

public fun code_version(key: &PassKey): u16 { key.code_version }

fun check_version(key: &PassKey) { assert!(key.code_version == VERSION, EVersion) }

public fun from_proof(
    key: &PassKey,
    tag: u256,
    proof: vector<u8>,
    room: ID,
    n0: Option<u256>,
    nonce: u256,
    domain: u8,
    clock: &Clock,
    ctx: &TxContext,
): Membership {
    assert!(tag < R, ENonCanonicalTag);
    assert!(nonce < R, ERoomNonce);
    assert!(domain == DOMAIN_SENDER || domain == DOMAIN_SPEND || domain == DOMAIN_KEEPER, EWrongBinding);
    let bind = if (domain == DOMAIN_SPEND) {
        assert!(n0.is_some(), EWrongBinding);
        let x = *n0.borrow();
        assert!(x < R, ENonCanonicalN0);
        address::from_u256(x).to_bytes()
    } else {
        assert!(n0.is_none(), EWrongBinding);
        if (domain == DOMAIN_KEEPER) assert!(key.role == ROLE_KEEPER, EWrongRole);
        address::to_bytes(ctx.sender())
    };
    assert_proved(key, tag, context_of((domain as u256), room, bind), nonce, &proof, clock);
    Membership { tag, room, n0, nonce, domain, role: key.role, seal: option::none() }
}

public fun seal_listing(room: ID, viewer: address): SealContext {
    let mut pre = SEAL_LIST;
    pre.append(room.to_bytes());
    pre.append(viewer.to_bytes());
    SealContext { room, bind: blake2b256(&pre) }
}

public fun seal_bid(room: ID, seq: u64, viewer: address): SealContext {
    let mut pre = SEAL_BID;
    pre.append(room.to_bytes());
    pre.append(bcs::to_bytes(&seq));
    pre.append(viewer.to_bytes());
    SealContext { room, bind: blake2b256(&pre) }
}

public fun seal_offer(room: ID, round: u64, seq: u64, viewer: address): SealContext {
    let mut pre = SEAL_OFFER;
    pre.append(room.to_bytes());
    pre.append(bcs::to_bytes(&round));
    pre.append(bcs::to_bytes(&seq));
    pre.append(viewer.to_bytes());
    SealContext { room, bind: blake2b256(&pre) }
}

/// The funds-read `(bind_lo, bind_hi)` of one Seal read. The nonce makes one proof serve one read.
public fun funds_bind(seal: &SealContext, nonce: u256): (u256, u256) {
    let mut pre = SEAL_FUNDS;
    pre.append(seal.bind);
    pre.append(bcs::to_bytes(&nonce));
    halves(&blake2b256(&pre))
}

public fun from_proof_seal(
    key: &PassKey,
    tag: u256,
    proof: vector<u8>,
    seal: SealContext,
    nonce: u256,
    clock: &Clock,
): Membership {
    assert!(tag < R, ENonCanonicalTag);
    assert!(nonce < R, ERoomNonce);
    assert_proved(key, tag, seal_lane(&seal), nonce, &proof, clock);
    Membership {
        tag,
        room: seal.room,
        n0: option::none(),
        nonce,
        domain: DOMAIN_SEAL,
        role: key.role,
        seal: option::some(seal),
    }
}

public fun consume_for_seal(m: Membership, expected: SealContext): (u256, ID) {
    let Membership { tag, room, n0: _, nonce: _, domain: _, role, seal } = m;
    assert!(role == ROLE_MEMBER, EWrongRole);
    assert!(seal == option::some(expected), EWrongBinding);
    (tag, room)
}

public fun consume(m: Membership): (u256, ID) {
    let Membership { tag, room, n0, nonce, domain, role, seal: _ } = m;
    assert!(role == ROLE_MEMBER, EWrongRole);
    assert!(domain != DOMAIN_SEAL, EWrongBinding);
    assert!(n0.is_none(), EWrongBinding);
    assert!(nonce == 0, ERoomNonce);
    (tag, room)
}

public fun consume_for_spend(m: Membership, spend_n0: u256): (u256, ID) {
    let Membership { tag, room, n0, nonce, domain: _, role, seal: _ } = m;
    assert!(role == ROLE_MEMBER, EWrongRole);
    assert!(n0 == option::some(spend_n0), EWrongBinding);
    assert!(nonce == 0, ERoomNonce);
    (tag, room)
}

public fun consume_for_deposit(m: Membership): (u256, ID) {
    let Membership { tag, room, n0, nonce: _, domain, role, seal: _ } = m;
    assert!(role == ROLE_MEMBER, EWrongRole);
    assert!(domain != DOMAIN_SEAL, EWrongBinding);
    assert!(n0.is_none(), EWrongBinding);
    (tag, room)
}

public fun consume_for_keeper(m: Membership, registry: ID): u256 {
    let Membership { tag, room, n0, nonce, domain, role, seal: _ } = m;
    assert!(role == ROLE_KEEPER, EWrongRole);
    assert!(domain == DOMAIN_KEEPER, EWrongBinding);
    assert!(room == registry, EWrongBinding);
    assert!(n0.is_none(), EWrongBinding);
    assert!(nonce == 0, ERoomNonce);
    tag
}

/// A keeper Seal read proves at a caller-chosen nonce, so each read shows a fresh tag. Nonce 0 is the badge
/// mint's (`consume_for_keeper`), so a read pass can never mint and a mint pass is never a read.
public fun consume_for_keeper_read(m: Membership, registry: ID) {
    let Membership { tag: _, room, n0, nonce, domain, role, seal: _ } = m;
    assert!(role == ROLE_KEEPER, EWrongRole);
    assert!(domain == DOMAIN_KEEPER, EWrongBinding);
    assert!(room == registry, EWrongBinding);
    assert!(n0.is_none(), EWrongBinding);
    assert!(nonce != 0, ERoomNonce);
}

/// The end of the clock's step and the end of the next one. A prover picks the later, so its proof stays good
/// for at least one whole step; the earlier is that same proof one step on.
fun horizons(now_ms: u64): (u64, u64) {
    let near = (now_ms / HORIZON_STEP_MS + 1) * HORIZON_STEP_MS;
    (near, near + HORIZON_STEP_MS)
}

/// Both verifications always run. Stopping at the first that passes would show, in gas, which horizon a proof used.
fun assert_proved(key: &PassKey, tag: u256, context: u256, nonce: u256, proof: &vector<u8>, clock: &Clock) {
    check_version(key);
    let vk = VK;
    assert!(!vk.is_empty(), EVkUnset);
    let pvk = groth16::prepare_verifying_key(&groth16::bn254(), &vk);
    let (near, far) = horizons(clock.timestamp_ms());
    let by_near = verify(&pvk, input_lanes(tag, context, near, key.epoch, key.ax, key.ay, nonce), proof);
    let by_far = verify(&pvk, input_lanes(tag, context, far, key.epoch, key.ax, key.ay, nonce), proof);
    assert!(by_near || by_far, EBadProof);
}

fun verify(pvk: &groth16::PreparedVerifyingKey, lanes: vector<u8>, proof: &vector<u8>): bool {
    groth16::verify_groth16_proof(
        &groth16::bn254(),
        pvk,
        &groth16::public_proof_inputs_from_bytes(lanes),
        &groth16::proof_points_from_bytes(*proof),
    )
}

fun context_of(domain: u256, room: ID, bind: vector<u8>): u256 {
    let (room_lo, room_hi) = halves(&room.to_bytes());
    let (bind_lo, bind_hi) = halves(&bind);
    poseidon_bn254(&vector[DOM_MCTX, domain, room_lo, room_hi, bind_lo, bind_hi])
}

fun seal_lane(seal: &SealContext): u256 {
    context_of((DOMAIN_SENDER as u256), seal.room, seal.bind)
}

fun input_lanes(
    tag: u256,
    context: u256,
    horizon_ms: u64,
    epoch: u64,
    ax: u256,
    ay: u256,
    nonce: u256,
): vector<u8> {
    let mut b = bcs::to_bytes(&tag);
    b.append(bcs::to_bytes(&context));
    b.append(bcs::to_bytes(&(horizon_ms as u256)));
    b.append(bcs::to_bytes(&(epoch as u256)));
    b.append(bcs::to_bytes(&ax));
    b.append(bcs::to_bytes(&ay));
    b.append(bcs::to_bytes(&nonce));
    b
}

/// `(lo, hi)` of 32 bytes: `lo` is the bottom 16, `hi` the top 16, both big-endian. The prover splits the same way.
fun halves(bytes: &vector<u8>): (u256, u256) {
    assert!(bytes.length() == 32, EBadLength);
    (be16(bytes, 16), be16(bytes, 0))
}

fun be16(bytes: &vector<u8>, from: u64): u256 {
    let mut acc = 0u256;
    let mut i = from;
    while (i < from + 16) {
        acc = (acc << 8) + (bytes[i] as u256);
        i = i + 1;
    };
    acc
}

fun on_curve(x: u256, y: u256): bool {
    let x2 = mulmod(x, x);
    let y2 = mulmod(y, y);
    let lhs = addmod(mulmod(BJJ_A, x2), y2);
    let rhs = addmod(1, mulmod(BJJ_D, mulmod(x2, y2)));
    lhs == rhs
}

fun addmod(a: u256, b: u256): u256 {
    let s = a + b;
    if (s >= R) s - R else s
}

fun mulmod(a: u256, b: u256): u256 {
    let mut acc = 0u256;
    let mut base = a % R;
    let mut k = b % R;
    while (k > 0) {
        if (k & 1 == 1) acc = addmod(acc, base);
        base = addmod(base, base);
        k = k >> 1;
    };
    acc
}

#[test_only]
public fun drop_for_testing(m: Membership) {
    let Membership { tag: _, room: _, n0: _, nonce: _, domain: _, role: _, seal: _ } = m;
}

/// A pass with no proof, for tests whose room or sender no fixture proof was made for.
#[test_only]
public fun mint_for_testing(
    tag: u256,
    room: ID,
    domain: u8,
    role: u8,
    n0: Option<u256>,
    nonce: u256,
): Membership {
    Membership { tag, room, n0, nonce, domain, role, seal: option::none() }
}

#[test_only]
public fun mint_seal_for_testing(tag: u256, seal: SealContext, role: u8, nonce: u256): Membership {
    Membership { tag, room: seal.room, n0: option::none(), nonce, domain: DOMAIN_SEAL, role, seal: option::some(seal) }
}

#[test_only]
public fun init_for_testing(ctx: &mut TxContext) { init(ctx) }

#[test_only]
public fun vk_bytes(): vector<u8> { VK }

#[test_only]
public fun set_code_version_for_testing(key: &mut PassKey, version: u16) { key.code_version = version }

#[test_only]
public fun horizons_for_testing(now_ms: u64): (u64, u64) { horizons(now_ms) }

#[test_only]
public fun context_for_testing(domain: u256, room: ID, bind: vector<u8>): u256 {
    context_of(domain, room, bind)
}

#[test_only]
public fun lanes_for_testing(
    tag: u256,
    context: u256,
    horizon_ms: u64,
    epoch: u64,
    ax: u256,
    ay: u256,
    nonce: u256,
): vector<u8> {
    input_lanes(tag, context, horizon_ms, epoch, ax, ay, nonce)
}
