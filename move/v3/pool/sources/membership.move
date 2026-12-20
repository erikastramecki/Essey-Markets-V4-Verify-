/// Membership v3, kind 30. TESTNET-DEV single-party. NOT A CEREMONY. NOT FOR VALUE.
/// TEST-ONLY: NOT A CEREMONY. NOT FOR VALUE.
/// Gate 1: the verifying key is this module constant. A caller cannot pass one.
/// Gate 3: `from_proof` and `from_proof_seal` are the only constructors in published bytecode.
/// VK_HASH blake2b256 7ae33cb08114898af53d587fa7775f52750703d93298ba96d92f97647d7d9ddd
///
/// Statement: circuits/v3/membership/membership.circom. Public lanes, in order:
/// tag, ctx, expiry, epoch, issuerAx, issuerAy, nonce. Seven lanes (SP-01 cap is 8).
/// ctx = Poseidon(domain, roomLo, roomHi, bindLo, bindHi).
///   domain 1 SENDER and domain 3 KEEPER bind `ctx.sender()`.
///   domain 2 SPEND binds n0 as 32 bytes big-endian.
///   domain 4 SEAL binds a `SealContext`, which hashes the viewer: the sale and loan-offer policies pass
///   `ctx.sender()`, the read's session address (0075 I1). It proves on circuit lane 1: the
///   circuit admits only {1, 2, 3}, and a prefixed blake2b256 is no address preimage (0069 §2).
///   `from_proof_seal` takes the tag nonce from the caller (0077-1): a fresh nonce gives a fresh tag.
/// The issuer signs Poseidon(commit, expiry, epoch, role), role 0 MEMBER or 1 KEEPER
/// (design decision 0067 §11). Domain is not in that message. Move supplies `key.epoch`,
/// so `bump_epoch` revokes older passes.
///
/// Roles are on the PassKey, not a public input. MEMBER is 0, KEEPER is 1.
/// Domain 3 requires a KEEPER key. Member consumers reject a KEEPER pass.
/// Abort codes are the V2 codes plus 41_100 (E-42). EWrongRole is 41_108.
/// An issuer key belongs for good to the role of the first PassKey rotated to it
/// (EIssuerKeyRole 41_109). The circuit ties the signed role to domain 3, so a member
/// credential proves no keeper pass; the claim stays (0067 §11 removes no guard).
/// A key and its negation (r - ax, ay) are one key for this claim (review #122).
///
/// This module does not call `pool::room_insert` or `pool::room_pay_relayer`.
/// Those stay gated by an allow-listed witness (E-26). Loan and sale keys are
/// `essey_v3_config::keys`.
module privacy_v3::membership;

use essey_v3_config::domains;
use privacy_v3::halves::split;
use sui::address;
use sui::bcs;
use sui::clock::Clock;
use sui::dynamic_field as df;
use sui::groth16;
use sui::hash::blake2b256;
use sui::poseidon::poseidon_bn254;

const BJJ_A: u256 = 168700;
const BJJ_D: u256 = 168696;

const DOMAIN_SENDER: u8 = 1;
const DOMAIN_SPEND: u8 = 2;
const DOMAIN_KEEPER: u8 = 3;
const DOMAIN_SEAL: u8 = 4;
const ROLE_MEMBER: u8 = 0;
const ROLE_KEEPER: u8 = 1;
const KIND: u8 = 30;
const SEAL_LIST: vector<u8> = b"essey-v3/seal/list";
const SEAL_BID: vector<u8> = b"essey-v3/seal/bid";
const SEAL_OFFER: vector<u8> = b"essey-v3/seal/offer";
const SEAL_FUNDS: vector<u8> = b"essey-v3/seal/funds";

const EBadProof: u64 = 41_101;
const EPassExpired: u64 = 41_102;
const EBadKey: u64 = 41_103;
const ENonCanonicalTag: u64 = 41_104;
const EWrongBinding: u64 = 41_105;
const ENonCanonicalN0: u64 = 41_106;
const ERoomNonce: u64 = 41_107;
const EWrongRole: u64 = 41_108;
const EIssuerKeyRole: u64 = 41_109;

const VK: vector<u8> = x"e2f26dbea299f5223b646cb1fb33eadb059d9407559d7441dfd902e3a79a4d2dabb73dc17fbc13021e2471e0c08bd67d8401f52b73d6d07483794cad4778180e0c06f33bbc4c79a9cadef253a68084d382f17788f885c9afd176f7cb2f036789edf692d95cbdde46ddda5ef7d422436779445c5e66006a42761e1f12efde0018c212f3aeb785e49712e7a9353349aaf1255dfb31b7bf60723a480d9293938e19e9793046723dc34c0a545aeda39346339101110a4def216d48e837b223273f2a53a409f1e4d74bbe0b7e783186e252212e92882de95ad698e1d28969d4ceed040800000000000000679fc315adec056ea5defa48a82dd23472f3ca5e526e25b03ade4327a180e42f1d8c2b4b3a17a253cbd43405bdb3acc18ffdfd90c0cae82dcd0f2033f572fc8d914eb2a96f520d8737affb49b0a1db258836146bf8c9859c96e44e5a5c10768e6416e80b03e638b2faa511e72c5d9b59263da01216e9484c3720152d8942c08a501ae32973b6318d8e8295db0d14c41c1c17be8f34142a3e653c82a29f3669aa65b69058232ec932c5dee76c782c8b0a3cb4655eb30139242c05da19b910be9b4838534b0917604556032b6f72f03db75f64ea64ae11ff7e6e312a806df40d2acdfc09494576ab3f2043829aa3673d0f018e88e3be8435278d710e9e3d138714";

public struct PassAdminCap has key { id: UID }

public struct IssuerKey has copy, drop, store { ax: u256, ay: u256 }

public struct PassKey has key {
    id: UID,
    ax: u256,
    ay: u256,
    version: u64,
    epoch: u64,
    role: u8,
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
    });
}

public fun kind(): u8 { KIND }

public fun domain_sender(): u8 { DOMAIN_SENDER }

public fun domain_spend(): u8 { DOMAIN_SPEND }

public fun domain_keeper(): u8 { DOMAIN_KEEPER }

public fun domain_seal(): u8 { DOMAIN_SEAL }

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
    };
    let id = object::id(&key);
    transfer::share_object(key);
    id
}

public fun rotate(cap: &mut PassAdminCap, key: &mut PassKey, ax: u256, ay: u256) {
    let r = domains::r();
    assert!(ax < r && ay < r, EBadKey);
    assert!(!(ax == 0 && ay == 1), EBadKey);
    assert!(on_curve(ax, ay), EBadKey);
    claim_issuer_key(cap, IssuerKey { ax: ax.min(r - ax), ay }, key.role);
    key.ax = ax;
    key.ay = ay;
    key.version = key.version + 1;
}

fun claim_issuer_key(cap: &mut PassAdminCap, issuer: IssuerKey, role: u8) {
    if (!df::exists(&cap.id, issuer)) return df::add(&mut cap.id, issuer, role);
    assert!(*df::borrow<IssuerKey, u8>(&cap.id, issuer) == role, EIssuerKeyRole);
}

public fun bump_epoch(_: &PassAdminCap, key: &mut PassKey) {
    key.epoch = key.epoch + 1;
}

public fun from_proof(
    key: &PassKey,
    tag: u256,
    expires_ms: u64,
    proof: vector<u8>,
    room: ID,
    n0: Option<u256>,
    nonce: u256,
    domain: u8,
    clock: &Clock,
    ctx: &TxContext,
): Membership {
    let r = domains::r();
    assert!(clock.timestamp_ms() < expires_ms, EPassExpired);
    assert!(tag < r, ENonCanonicalTag);
    assert!(nonce < r, ERoomNonce);
    assert!(domain == DOMAIN_SENDER || domain == DOMAIN_SPEND || domain == DOMAIN_KEEPER, EWrongBinding);
    let bind = if (domain == DOMAIN_SPEND) {
        assert!(n0.is_some(), EWrongBinding);
        let x = *n0.borrow();
        assert!(x < r, ENonCanonicalN0);
        address::from_u256(x).to_bytes()
    } else {
        assert!(n0.is_none(), EWrongBinding);
        if (domain == DOMAIN_KEEPER) assert!(key.role == ROLE_KEEPER, EWrongRole);
        address::to_bytes(ctx.sender())
    };
    let context = context_of((domain as u256), room, bind);
    let lanes = input_lanes(tag, context, expires_ms, key.epoch, key.ax, key.ay, nonce);
    assert!(verify(&lanes, &proof), EBadProof);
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

/// A loan offer's read (design decision 0172 § 0217 G5): `round` is the loan's current round and `seq` the offer index.
public fun seal_offer(room: ID, round: u64, seq: u64, viewer: address): SealContext {
    let mut pre = SEAL_OFFER;
    pre.append(room.to_bytes());
    pre.append(bcs::to_bytes(&round));
    pre.append(bcs::to_bytes(&seq));
    pre.append(viewer.to_bytes());
    SealContext { room, bind: blake2b256(&pre) }
}

/// Z1 freeze §6.6: the funds_read `(bind_lo, bind_hi)` of one Seal read. The nonce makes one proof serve one read.
public fun funds_bind(seal: &SealContext, nonce: u256): (u256, u256) {
    let mut pre = SEAL_FUNDS;
    pre.append(seal.bind);
    pre.append(bcs::to_bytes(&nonce));
    split(&blake2b256(&pre))
}

public fun from_proof_seal(
    key: &PassKey,
    tag: u256,
    expires_ms: u64,
    proof: vector<u8>,
    seal: SealContext,
    nonce: u256,
    clock: &Clock,
): Membership {
    assert!(clock.timestamp_ms() < expires_ms, EPassExpired);
    assert!(tag < domains::r(), ENonCanonicalTag);
    assert!(nonce < domains::r(), ERoomNonce);
    let lanes = input_lanes(tag, seal_lane(&seal), expires_ms, key.epoch, key.ax, key.ay, nonce);
    assert!(verify(&lanes, &proof), EBadProof);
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

/// PRV-16: a keeper Seal read proves at a caller-chosen nonce, so each read shows a fresh tag. Nonce 0 is the
/// badge mint's (`consume_for_keeper`), so a read pass can never mint and a mint pass is never a read.
public fun consume_for_keeper_read(m: Membership, registry: ID) {
    let Membership { tag: _, room, n0, nonce, domain, role, seal: _ } = m;
    assert!(role == ROLE_KEEPER, EWrongRole);
    assert!(domain == DOMAIN_KEEPER, EWrongBinding);
    assert!(room == registry, EWrongBinding);
    assert!(n0.is_none(), EWrongBinding);
    assert!(nonce != 0, ERoomNonce);
}

public fun version(key: &PassKey): u64 { key.version }

public fun epoch(key: &PassKey): u64 { key.epoch }

public fun pass_role(key: &PassKey): u8 { key.role }

public fun issuer(key: &PassKey): (u256, u256) { (key.ax, key.ay) }

public fun credential_domain(m: &Membership): u8 { m.domain }

public fun credential_role(m: &Membership): u8 { m.role }

fun context_of(domain: u256, room: ID, bind: vector<u8>): u256 {
    let (room_lo, room_hi) = split(&room.to_bytes());
    let (bind_lo, bind_hi) = split(&bind);
    poseidon_bn254(&vector[domain, room_lo, room_hi, bind_lo, bind_hi])
}

fun seal_lane(seal: &SealContext): u256 {
    context_of((DOMAIN_SENDER as u256), seal.room, seal.bind)
}

fun input_lanes(
    tag: u256,
    context: u256,
    expires_ms: u64,
    epoch: u64,
    ax: u256,
    ay: u256,
    nonce: u256,
): vector<u8> {
    let mut b = bcs::to_bytes(&tag);
    b.append(bcs::to_bytes(&context));
    b.append(bcs::to_bytes(&(expires_ms as u256)));
    b.append(bcs::to_bytes(&(epoch as u256)));
    b.append(bcs::to_bytes(&ax));
    b.append(bcs::to_bytes(&ay));
    b.append(bcs::to_bytes(&nonce));
    b
}

fun verify(lanes: &vector<u8>, proof: &vector<u8>): bool {
    let vk = VK;
    let pvk = groth16::prepare_verifying_key(&groth16::bn254(), &vk);
    groth16::verify_groth16_proof(
        &groth16::bn254(),
        &pvk,
        &groth16::public_proof_inputs_from_bytes(*lanes),
        &groth16::proof_points_from_bytes(*proof),
    )
}

/// A BabyJubJub point a Move caller may take (design decision 0174 § 0220 G3, 0176 § 0224): both coordinates below R, not the
/// identity (0, 1), and on the curve. No subgroup check.
public fun valid_point(x: u256, y: u256): bool {
    let r = domains::r();
    x < r && y < r && !(x == 0 && y == 1) && on_curve(x, y)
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
    let r = domains::r();
    if (s >= r) s - r else s
}

fun mulmod(a: u256, b: u256): u256 {
    let r = domains::r();
    let mut acc = 0u256;
    let mut base = a % r;
    let mut k = b % r;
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

/// A SEAL-domain pass over `seal` with no proof, for policies whose proof fixture does not exist yet.
#[test_only]
public fun mint_seal_for_testing(tag: u256, seal: SealContext, role: u8): Membership {
    Membership { tag, room: seal.room, n0: option::none(), nonce: 0, domain: DOMAIN_SEAL, role, seal: option::some(seal) }
}

#[test_only]
public fun init_for_testing(ctx: &mut TxContext) { init(ctx) }

#[test_only]
public fun vk_bytes(): vector<u8> { VK }

#[test_only]
public fun on_curve_for_testing(x: u256, y: u256): bool { on_curve(x, y) }

#[test_only]
public fun context_for_testing(domain: u256, room: ID, bind: vector<u8>): u256 {
    context_of(domain, room, bind)
}

#[test_only]
public fun seal_lane_for_testing(seal: &SealContext): u256 { seal_lane(seal) }
