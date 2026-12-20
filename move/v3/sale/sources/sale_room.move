/// Sealed sale room (C §9.1 under E-2, E-19, E-20, E-22, E-26, E-33, E-34, E-37). Here: `open`,
/// `seal_approve_listing`, `finish`, `expire` and `cancel`. A bid is a plain `pool::transfer` into a Lock5
/// leaf under `sale_key` and is reclaimed through the loan package's one `reclaim` entry (Z1 freeze D15,
/// D21), so the room holds no bid, count or pick. The Seal policy reads `ctx.sender()` as the read's
/// session address, which the SEAL pass must bind (design decision 0075 I1).
module essey_v3_sale::sale_room;

use essey_v3_config::domains;
use essey_v3_config::fee_config::{Self, FeeConfig};
use essey_v3_config::keys::{Self, KeyRegistry};
use essey_v3_config::seal_servers;
use essey_v3_sale::rows;
use essey_v3_sale::sale_vk;
use essey_v3_sale::vault::{Self, ItemVault};
use privacy_v3::funds_read_vk;
use privacy_v3::membership::{Self, Membership, PassKey};
use privacy_v3::pool::{Self, Pool};
use seal::bf_hmac_encryption::{Self as bf, EncryptedObject};
use std::type_name;
use sui::address;
use sui::bcs;
use sui::clock::Clock;
use sui::event;
use sui::hash::blake2b256;

const OPEN: u8 = 0;
const SETTLED: u8 = 1;
const EXPIRED: u8 = 2;
const CANCELLED: u8 = 3;

const E_NOT_OPEN: u64 = 44_001;
const E_NOT_CLOSED: u64 = 44_003;
const E_FINISH_WINDOW: u64 = 44_004;
const E_BAD_SEALED: u64 = 44_007;
const E_NOT_SELLER: u64 = 44_008;
const E_WRONG_POOL: u64 = 44_010;
const E_PASS_ROOM: u64 = 44_012;
const E_BAD_PROOF: u64 = 44_017;
const E_WRONG_FEE: u64 = 44_022;
const E_WRONG_VAULT: u64 = 44_023;
const E_BAD_COMMIT: u64 = 44_025;
const E_NO_ACCESS: u64 = 44_027;
const E_ITEM_SYSTEM_PACKAGE: u64 = 44_033;
const E_ITEM_NOT_LISTED: u64 = 44_034;
const E_BAD_MEMO: u64 = 44_036;
const E_OFF_GRID: u64 = 44_041;

/// PRV-27 (b): `deployments/essey-v3.testnet.json` `closeStepMs`. Windows are counted in these steps
/// (DECISION-R1-SALE-GRID.md), the sets `packages/sdk-v3/src/v3/time-grid.ts` sends.
const CLOSE_STEP_MS: u64 = 300_000;
const BID_WINDOW_STEPS: vector<u64> = vector[1, 6, 24, 72];
const FINISH_WINDOW_STEPS: vector<u64> = vector[6, 24, 72];
/// PRV-36 (c): every open carries a memo of exactly this many bytes (R1-LANE-P-INTERFACE.md).
const MEMO_LEN: u64 = 384;
/// Raw listing input cap (design decision 0039 Q1a).
const MAX_LISTING_LEN: u64 = 2048;
/// Every listing's Seal blob is exactly this long: the client pads the plaintext to it, so the length
/// does not leak (AUD-SALE-OPEN-R2 L3, design decision 0071-1, C §7.1). An encoding that needs more goes
/// back to the reviewer with the encoding and a new fixed size.
const LISTING_BLOB_LEN: u64 = 1024;
/// Byte offsets of a Seal `EncryptedObject`: version, package (32), then the id's length byte, the
/// 32-byte id, and the services count. The id and services are pinned, so both bytes are known.
const CT_ID_LEN_AT: u64 = 33;
const CT_SERVICES_AT: u64 = 66;
const KEY_ID_LEN: u8 = 32;

/// Pool room witness. Packed only in this module.
public struct SaleW has drop {}

public struct SaleRoom<phantom C> has key {
    id: UID,
    /// `roomField` of every sale circuit (E-2, E-34): the field of every bid's lock.
    sale_key: u256,
    /// The seller pass's tag, which `cancel` requires again (E-34).
    seller_tag: u256,
    /// Next seller-pass action nonce (file U, D2).
    nonce: u64,
    pool_id: ID,
    seller_commit: u256,
    seller_item_fallback: u256,
    /// PRV-24 A: `Poseidon3(DOM_BID, price, s*)`, the price SaleSettle charges.
    posted_commit: u256,
    /// Pinned at `open` to this package, `listing_key_id(sale_key)` and the Seal set (0039 Q1b).
    listing: Option<EncryptedObject>,
    memo: vector<u8>,
    close_ms: u64,
    finish_by_ms: u64,
    state: u8,
}

public struct RoomUpdated has copy, drop { id: ID }

/// The sponsored item edge (E-34): the item enters a new vault and the room opens in one call.
/// Authority is the seller pass, consumed for the action "open" at nonce 0 over every stored
/// argument in struct order (file U, D1; 0039 Q1c), scoped to `id_of_key(sale_key)`. The
/// pass tag becomes `seller_tag`. `sale_key` is registered against this room's `UID`, so it is
/// used once. No fee is snapshotted (E-20).
public fun open<C, T: key + store>(
    reg: &mut KeyRegistry,
    pool: &mut Pool<C>,
    pass: Membership,
    item: T,
    sale_key: u256,
    seller_commit: u256,
    seller_item_fallback: u256,
    posted_commit: u256,
    listing: Option<vector<u8>>,
    memo: vector<u8>,
    close_ms: u64,
    finish_by_ms: u64,
    clock: &Clock,
    ctx: &mut TxContext,
): ID {
    let bound = object::id(&item).to_bytes();
    open_bound(
        reg, pool, pass, item, sale_key, seller_commit, seller_item_fallback, posted_commit, listing, memo, close_ms,
        finish_by_ms, b"open", bound, clock, ctx,
    )
}

/// D1 (2026-12-02): `open` for an item made in this same transaction, whose id no pass can name. The pass
/// binds `ctx.sender()` where `open` binds the item id, under its own action kind, so only the sender's
/// signature opens with it. The item type stays bound.
public fun open_by_sender<C, T: key + store>(
    reg: &mut KeyRegistry,
    pool: &mut Pool<C>,
    pass: Membership,
    item: T,
    sale_key: u256,
    seller_commit: u256,
    seller_item_fallback: u256,
    posted_commit: u256,
    listing: Option<vector<u8>>,
    memo: vector<u8>,
    close_ms: u64,
    finish_by_ms: u64,
    clock: &Clock,
    ctx: &mut TxContext,
): ID {
    let bound = ctx.sender().to_bytes();
    open_bound(
        reg, pool, pass, item, sale_key, seller_commit, seller_item_fallback, posted_commit, listing, memo, close_ms,
        finish_by_ms, b"open_by_sender", bound, clock, ctx,
    )
}

fun open_bound<C, T: key + store>(
    reg: &mut KeyRegistry,
    pool: &mut Pool<C>,
    pass: Membership,
    item: T,
    sale_key: u256,
    seller_commit: u256,
    seller_item_fallback: u256,
    posted_commit: u256,
    listing: Option<vector<u8>>,
    memo: vector<u8>,
    close_ms: u64,
    finish_by_ms: u64,
    kind: vector<u8>,
    bound: vector<u8>,
    clock: &Clock,
    ctx: &mut TxContext,
): ID {
    in_field(vector[seller_commit, seller_item_fallback, posted_commit]);
    check_grid(clock.timestamp_ms(), close_ms, finish_by_ms);
    assert!(memo.length() == MEMO_LEN, E_BAD_MEMO);
    // design decision 0079-1(b), 0153 §6 Q3, 0158 §0196, 0161: a `Coin` and every other type of package 0x2, 0x3, 0xb or 0xdee9.
    assert!(!keys::system_item<T>(), E_ITEM_SYSTEM_PACKAGE);
    assert!(keys::item_allowed<T>(reg), E_ITEM_NOT_LISTED);
    let id = object::new(ctx);
    keys::register_sale(reg, sale_key, &id, SaleW {});
    let room_id = id.to_inner();
    let mut room = SaleRoom<C> {
        id,
        sale_key,
        seller_tag: 0,
        nonce: 0,
        pool_id: object::id(pool),
        seller_commit,
        seller_item_fallback,
        posted_commit,
        listing: pin_listing(sale_key, &listing),
        memo,
        close_ms,
        finish_by_ms,
        state: OPEN,
    };
    let item_type = type_name::with_original_ids<T>().into_string().into_bytes();
    let args = open_args(&room, &listing, bound, item_type);
    let action = next_action(&mut room, kind, args);
    let (tag, scope) = membership::consume_for_spend(pass, action);
    assert!(scope == keys::id_of_key(sale_key), E_PASS_ROOM);
    room.seller_tag = tag;
    // A room reserves nothing; `room_release` of 0 pairs is where a paused or unwired pool refuses (41_001, 41_008).
    pool::room_release(pool, SaleW {}, room_id, 0);
    vault::create(room_id, sale_key, item, ctx);
    event::emit(RoomUpdated { id: room_id });
    transfer::share_object(room);
    room_id
}

/// Seal key for the listing: any member's SEAL-domain pass over `seal_listing` of this sale's scope
/// while the room is OPEN (design decision 0061 §2.5, 0069 §2), plus a funds proof (PRV-22 a): a note of
/// at least `10 * fee_min` of the sale coin in the pool's tree at a known `root`, the floor read from
/// the fee opening `fee_commit` binds (`circuits/v3/funds_read`, freeze D14, ruling Q3). `id` is re-derived from
/// `room.sale_key` (0039 Q1b). `nonce` is the caller's, fresh per call and never 0 (0077-1); the funds
/// bind folds it, so one funds proof serves one read.
entry fun seal_approve_listing<C>(
    id: vector<u8>,
    room: &SaleRoom<C>,
    pool: &Pool<C>,
    cfg: &FeeConfig<C>,
    key: &PassKey,
    tag: u256,
    expires_ms: u64,
    proof: vector<u8>,
    nonce: u256,
    root: u256,
    fee_commit: u256,
    funds_proof: vector<u8>,
    clock: &Clock,
    ctx: &TxContext,
) {
    assert!(room.state == OPEN && room.listing.is_some(), E_NO_ACCESS);
    assert!(id == listing_key_id(room.sale_key), E_NO_ACCESS);
    assert!(nonce != 0, E_NO_ACCESS);
    in_field(vector[root, fee_commit]);
    check_pool(room, pool, cfg);
    assert!(pool::is_known_root(pool, root), E_NO_ACCESS);
    assert!(fee_config::acceptable(cfg, fee_commit, clock), E_NO_ACCESS);
    let seal = membership::seal_listing(keys::id_of_key(room.sale_key), ctx.sender());
    let pass = membership::from_proof_seal(key, tag, expires_ms, proof, seal, nonce, clock);
    let (_, _) = membership::consume_for_seal(pass, seal);
    let (lo, hi) = membership::funds_bind(&seal, nonce);
    let publics = rows::public_inputs_bytes(vector[root, fee_commit, lo, hi]);
    assert!(funds_read_vk::verify(publics, funds_proof), E_NO_ACCESS);
}

/// Permissionless: the SaleSettle proof is the authority (freeze D11, D23). It opens one bid's Lock5
/// leaf under `sale_key` at the pool `root` and pays the posted price, so a room settles only with a
/// winner; a room with no usable bid ends through `expire` (ruling Q4). The lock nullifier lands in the
/// pool's one table (`pool::room_apply`), so of this and the bid's `reclaim` the second aborts 41_004.
public fun finish<C, T: key + store>(
    room: &mut SaleRoom<C>,
    vault: &mut ItemVault<T>,
    pool: &mut Pool<C>,
    cfg: &FeeConfig<C>,
    proof: vector<u8>,
    root: u256,
    n_lock: u256,
    n_dummy: u256,
    seller_out: u256,
    fee_out: u256,
    change: u256,
    item_claim: u256,
    pad: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    fee_commit: u256,
    encs: vector<vector<u8>>,
    clock: &Clock,
) {
    check_finish(room, vault, pool, cfg, clock);
    let publics = finish_publics(
        room, cfg, root, n_lock, n_dummy, seller_out, fee_out, change, item_claim, pad, eph_x, eph_y,
        fee_ct, fee_commit, &encs, clock,
    );
    assert!(sale_vk::verify_sale_settle(publics, proof), E_BAD_PROOF);
    settle(room, vault, pool, root, n_lock, n_dummy, seller_out, fee_out, change, pad, encs, item_claim);
}

/// Anyone, once the finish window has passed with no settlement. The item goes back to the seller's
/// fallback claim. Bids reclaim their locks through the loan package at their own `unlock_s`.
public fun expire<C, T: key + store>(
    room: &mut SaleRoom<C>,
    vault: &mut ItemVault<T>,
    pool: &mut Pool<C>,
    clock: &Clock,
) {
    assert!(room.state == OPEN, E_NOT_OPEN);
    assert!(clock.timestamp_ms() >= room.finish_by_ms, E_FINISH_WINDOW);
    assert!(vault.room_of() == room.id.to_inner(), E_WRONG_VAULT);
    assert!(object::id(pool) == room.pool_id, E_WRONG_POOL);
    pool::room_release(pool, SaleW {}, room.id.to_inner(), 0);
    vault.set_claim(room.seller_item_fallback);
    end(room, EXPIRED);
}

/// The seller's pass, while OPEN. The action is "cancel" at the room's next nonce with no arguments
/// (file U, D2). The room cannot see bids, so a cancel leaves bidders where a seller who never
/// finishes leaves them: each lock comes back whole at its `unlock_s`.
public fun cancel<C, T: key + store>(
    room: &mut SaleRoom<C>,
    vault: &mut ItemVault<T>,
    pool: &mut Pool<C>,
    pass: Membership,
) {
    assert!(room.state == OPEN, E_NOT_OPEN);
    assert!(vault.room_of() == room.id.to_inner(), E_WRONG_VAULT);
    assert!(object::id(pool) == room.pool_id, E_WRONG_POOL);
    let action = next_action(room, b"cancel", vector[]);
    let (tag, scope) = membership::consume_for_spend(pass, action);
    assert!(scope == keys::id_of_key(room.sale_key), E_PASS_ROOM);
    assert!(tag == room.seller_tag, E_NOT_SELLER);
    pool::room_release(pool, SaleW {}, room.id.to_inner(), 0);
    vault.set_claim(room.seller_item_fallback);
    end(room, CANCELLED);
}

public fun state<C>(r: &SaleRoom<C>): u8 { r.state }

public fun close_ms<C>(r: &SaleRoom<C>): u64 { r.close_ms }

public fun finish_by_ms<C>(r: &SaleRoom<C>): u64 { r.finish_by_ms }

public fun posted_commit<C>(r: &SaleRoom<C>): u256 { r.posted_commit }

public fun memo<C>(r: &SaleRoom<C>): vector<u8> { r.memo }

fun check_finish<C, T: key + store>(
    room: &SaleRoom<C>,
    vault: &ItemVault<T>,
    pool: &Pool<C>,
    cfg: &FeeConfig<C>,
    clock: &Clock,
) {
    assert!(room.state == OPEN, E_NOT_OPEN);
    let now = clock.timestamp_ms();
    assert!(now >= room.close_ms, E_NOT_CLOSED);
    assert!(now < room.finish_by_ms, E_FINISH_WINDOW);
    assert!(vault.room_of() == room.id.to_inner(), E_WRONG_VAULT);
    check_pool(room, pool, cfg);
}

/// `[root, nLock, nDummy, hCtx, hOut]` (freeze §3.5). hCtx carries relayer @0x0 and fee 0 inside
/// `rows::fold_settle_ctx`, so a proof made for any other relayer fails, and the hash of `encs`, so a
/// proof made for other ciphertexts fails.
public(package) fun finish_publics<C>(
    room: &SaleRoom<C>,
    cfg: &FeeConfig<C>,
    root: u256,
    n_lock: u256,
    n_dummy: u256,
    seller_out: u256,
    fee_out: u256,
    change: u256,
    item_claim: u256,
    pad: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    fee_commit: u256,
    encs: &vector<vector<u8>>,
    clock: &Clock,
): vector<u8> {
    in_field(vector[
        root, n_lock, n_dummy, seller_out, fee_out, change, item_claim, pad, eph_x, eph_y, fee_ct,
    ]);
    let h_ctx = rows::fold_settle_ctx(
        room.posted_commit,
        room.seller_commit,
        fee_config::accept(cfg, fee_commit, clock),
        room.sale_key,
        rows::enc_hash(encs),
    );
    let h_out = rows::fold_settle_out(seller_out, fee_out, change, item_claim, pad, eph_x, eph_y, fee_ct);
    rows::public_inputs_bytes(vector[root, n_lock, n_dummy, h_ctx, h_out])
}

/// Nullifiers `[n_lock, n_dummy]` and leaves `[seller_out, fee_out, change, pad]` (freeze §4); the item
/// claim goes to the vault, not the tree.
fun settle<C, T: key + store>(
    room: &mut SaleRoom<C>,
    vault: &mut ItemVault<T>,
    pool: &mut Pool<C>,
    root: u256,
    n_lock: u256,
    n_dummy: u256,
    seller_out: u256,
    fee_out: u256,
    change: u256,
    pad: u256,
    encs: vector<vector<u8>>,
    item_claim: u256,
) {
    let nulls = vector[n_lock, n_dummy];
    let leaves = vector[seller_out, fee_out, change, pad];
    pool::room_apply(pool, SaleW {}, root, nulls, leaves, encs);
    vault.set_claim(item_claim);
    end(room, SETTLED);
}

fun check_pool<C>(room: &SaleRoom<C>, pool: &Pool<C>, cfg: &FeeConfig<C>) {
    assert!(object::id(pool) == room.pool_id, E_WRONG_POOL);
    assert!(object::id(cfg) == pool.fee_cfg_id(), E_WRONG_FEE);
}

fun in_field(xs: vector<u256>) {
    let r = domains::r();
    assert!(xs.all!(|x| *x < r), E_BAD_COMMIT);
}

/// PRV-27 (b): close on the step grid, a whole number of steps from `now` rounded up, both windows
/// from their public sets, so neither time tells one seller's room from another.
fun check_grid(now: u64, close_ms: u64, finish_by_ms: u64) {
    assert!(close_ms > now && close_ms % CLOSE_STEP_MS == 0, E_OFF_GRID);
    let (bid_set, finish_set) = (BID_WINDOW_STEPS, FINISH_WINDOW_STEPS);
    let bid_steps = (close_ms - now.div_ceil(CLOSE_STEP_MS) * CLOSE_STEP_MS) / CLOSE_STEP_MS;
    assert!(bid_set.contains(&bid_steps), E_OFF_GRID);
    assert!(finish_by_ms > close_ms && (finish_by_ms - close_ms) % CLOSE_STEP_MS == 0, E_OFF_GRID);
    assert!(finish_set.contains(&((finish_by_ms - close_ms) / CLOSE_STEP_MS)), E_OFF_GRID);
}

fun next_action<C>(room: &mut SaleRoom<C>, kind: vector<u8>, args: vector<u8>): u256 {
    let h = action_hash(room.sale_key, room.nonce, kind, args);
    room.nonce = room.nonce + 1;
    h
}

/// E-38: `blake2b256("ess3/act/" ‖ kind ‖ "/" ‖ bcs(sale_key) ‖ bcs(nonce) ‖ args) mod R`, the
/// encoding of `essey_v3::loan::action_hash` (file U, D1).
public(package) fun action_hash(sale_key: u256, nonce: u64, kind: vector<u8>, args: vector<u8>): u256 {
    let mut b = b"ess3/act/";
    b.append(kind);
    b.append(b"/");
    b.append(bcs::to_bytes(&sale_key));
    b.append(bcs::to_bytes(&nonce));
    b.append(args);
    address::from_bytes(blake2b256(&b)).to_u256() % domains::r()
}

/// 0039 Q1c, struct order: `bcs(sale_key) ‖ pool_id ‖ bcs(seller_commit) ‖ bcs(seller_item_fallback) ‖
/// bcs(posted_commit) ‖ blake2b256(listing) ‖ memo ‖ bcs(close_ms) ‖ bcs(finish_by_ms)`, then the item:
/// `bound ‖ bcs(type bytes of T)`, `bound` the item id's 32 bytes for `open` (AUD-SALE-OPEN-R2 L1), so the pass
/// opens this object only, and the sender's 32 bytes for `open_by_sender`. A `none`
/// listing hashes as `b""`, which `some` cannot carry. The memo is its 384 raw bytes.
fun open_args<C>(
    room: &SaleRoom<C>,
    listing: &Option<vector<u8>>,
    bound: vector<u8>,
    item_type: vector<u8>,
): vector<u8> {
    let mut b = bcs::to_bytes(&room.sale_key);
    b.append(room.pool_id.to_bytes());
    b.append(bcs::to_bytes(&room.seller_commit));
    b.append(bcs::to_bytes(&room.seller_item_fallback));
    b.append(bcs::to_bytes(&room.posted_commit));
    b.append(blake2b256(&listing.get_with_default(vector[])));
    b.append(room.memo);
    b.append(bcs::to_bytes(&room.close_ms));
    b.append(bcs::to_bytes(&room.finish_by_ms));
    b.append(bound);
    b.append(bcs::to_bytes(&item_type));
    b
}

/// 0039 Q1a-b as amended by design decision 0061 §2.1: 44_007 covers the length and the bytes Move
/// can read before parsing (version 0, a 32-byte id, the pinned services count). Bytes that pass
/// those and are still malformed abort inside Seal's parser, `sui::bcs` or the G2 check.
fun pin_listing(sale_key: u256, listing: &Option<vector<u8>>): Option<EncryptedObject> {
    if (listing.is_none()) return option::none();
    let bytes = *listing.borrow();
    pre_parse(&bytes, MAX_LISTING_LEN);
    let e = bf::parse_encrypted_object(bytes);
    let pinned = *e.package_id() == package_id()
        && *e.id() == listing_key_id(sale_key)
        && e.blob().length() == LISTING_BLOB_LEN
        && pinned_servers(&e);
    assert!(pinned, E_BAD_SEALED);
    option::some(e)
}

fun pinned_servers(e: &EncryptedObject): bool {
    let servers = seal_servers::key_servers();
    e.threshold() == seal_servers::threshold()
        && e.services().length() == servers.length()
        && servers.all!(|s| e.services().contains(s))
}

/// 44_007 for what Move reads before Seal's parser (design decision 0061 §2.1): the length, version 0,
/// a 32-byte id and the pinned services count.
fun pre_parse(bytes: &vector<u8>, max_len: u64) {
    assert!(bytes.length() > CT_SERVICES_AT && bytes.length() <= max_len, E_BAD_SEALED);
    assert!(bytes[0] == 0 && bytes[CT_ID_LEN_AT] == KEY_ID_LEN, E_BAD_SEALED);
    assert!(bytes[CT_SERVICES_AT] as u64 == seal_servers::key_servers().length(), E_BAD_SEALED);
}

/// E-36 form (V3-MASTER-WORK-PACKAGES.md:80) over 0039 Q1b's bytes:
/// `blake2b256(b"list3" ‖ bcs(sale_key))`.
public(package) fun listing_key_id(sale_key: u256): vector<u8> {
    let mut b = b"list3";
    b.append(bcs::to_bytes(&sale_key));
    blake2b256(&b)
}

public(package) fun package_id(): address {
    address::from_ascii_bytes(type_name::with_original_ids<SaleW>().address_string().as_bytes())
}

fun end<C>(room: &mut SaleRoom<C>, state: u8) {
    room.state = state;
    event::emit(RoomUpdated { id: room.id.to_inner() });
}

#[test_only]
public fun new_for_testing<C>(
    sale_key: u256,
    pool_id: ID,
    seller_commit: u256,
    seller_item_fallback: u256,
    close_ms: u64,
    finish_by_ms: u64,
    ctx: &mut TxContext,
): SaleRoom<C> {
    SaleRoom {
        id: object::new(ctx),
        sale_key,
        seller_tag: 0,
        nonce: 0,
        pool_id,
        seller_commit,
        seller_item_fallback,
        posted_commit: 0,
        listing: option::none(),
        memo: vector::tabulate!(MEMO_LEN, |_| 0),
        close_ms,
        finish_by_ms,
        state: OPEN,
    }
}

/// `finish` after its proof: the same checks and the same `settle`, for rooms whose SaleSettle proof
/// needs the Z1 key (the design decision 0039 Q5 seam pattern). Every caller is a test.
#[test_only]
public fun settle_for_testing<C, T: key + store>(
    room: &mut SaleRoom<C>,
    vault: &mut ItemVault<T>,
    pool: &mut Pool<C>,
    cfg: &FeeConfig<C>,
    root: u256,
    n_lock: u256,
    n_dummy: u256,
    leaves: vector<u256>,
    encs: vector<vector<u8>>,
    item_claim: u256,
    clock: &Clock,
) {
    check_finish(room, vault, pool, cfg, clock);
    let (seller_out, fee_out, change, pad) = (leaves[0], leaves[1], leaves[2], leaves[3]);
    settle(room, vault, pool, root, n_lock, n_dummy, seller_out, fee_out, change, pad, encs, item_claim);
}

#[test_only]
public fun set_posted_for_testing<C>(room: &mut SaleRoom<C>, posted_commit: u256) {
    room.posted_commit = posted_commit;
}

#[test_only]
public fun grid_for_testing(): (u64, vector<u64>, vector<u64>, u64) {
    (CLOSE_STEP_MS, BID_WINDOW_STEPS, FINISH_WINDOW_STEPS, MEMO_LEN)
}

#[test_only]
public fun nonce_for_testing<C>(r: &SaleRoom<C>): u64 { r.nonce }

#[test_only]
public fun seller_tag_for_testing<C>(r: &SaleRoom<C>): u256 { r.seller_tag }

#[test_only]
public fun listing_for_testing<C>(r: &SaleRoom<C>): Option<EncryptedObject> { r.listing }

/// Every stored `open` argument but the listing, in struct order.
#[test_only]
public fun stored_for_testing<C>(r: &SaleRoom<C>): (u256, ID, u256, u256, u256, u64, u64) {
    (r.sale_key, r.pool_id, r.seller_commit, r.seller_item_fallback, r.posted_commit, r.close_ms, r.finish_by_ms)
}

#[test_only]
public fun witness_for_testing(): SaleW { SaleW {} }

#[test_only]
public fun seal_approve_listing_for_testing<C>(
    id: vector<u8>,
    room: &SaleRoom<C>,
    pool: &Pool<C>,
    cfg: &FeeConfig<C>,
    key: &PassKey,
    tag: u256,
    expires_ms: u64,
    proof: vector<u8>,
    nonce: u256,
    root: u256,
    fee_commit: u256,
    funds_proof: vector<u8>,
    clock: &Clock,
    ctx: &TxContext,
) {
    seal_approve_listing(
        id, room, pool, cfg, key, tag, expires_ms, proof, nonce, root, fee_commit, funds_proof, clock, ctx,
    );
}

#[test_only]
public fun abort_codes_for_testing(): vector<u64> {
    vector[
        E_NOT_OPEN, E_NOT_CLOSED, E_FINISH_WINDOW, E_BAD_SEALED, E_NOT_SELLER, E_WRONG_POOL, E_PASS_ROOM,
        E_BAD_PROOF, E_WRONG_FEE, E_WRONG_VAULT, E_BAD_COMMIT, E_NO_ACCESS, E_ITEM_SYSTEM_PACKAGE,
        E_ITEM_NOT_LISTED, E_BAD_MEMO, E_OFF_GRID,
    ]
}
