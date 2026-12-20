/// V4's own shielded pool package (2026-12-08 Q2), from V3 pool v5. No other package's pool code can take its
/// objects, and every entry checks `version` from the first release.
module essey_v4_pool::pool;

use essey_v3_config::domains;
use essey_v3_config::fee_config::{Self, FeeConfig};
use essey_v4_pool::merkle_tree::{Self, Tree};
use essey_v4_pool::pool_vk::{Self, VerifyingKey};
use std::option::{Self, Option};
use std::type_name::{Self, TypeName};
use sui::balance::{Self, Balance};
use sui::bcs;
use sui::coin::{Self, Coin};
use sui::coin_registry::Currency;
use sui::dynamic_field;
use sui::event;
use sui::groth16::PreparedVerifyingKey;
use sui::hash::keccak256;
use sui::poseidon::poseidon_bn254;
use sui::table::{Self, Table};
use sui::vec_set::{Self, VecSet};
use sui::clock::Clock;

const DEPTH: u64 = 20;
const CAP_LEAVES: u64 = 1048576; // 2^20
/// Leaves new business may not fill (0061:10; `transfer` included, 0070:11): a pool full for
/// new business still takes 16 heartbeats, and exits and settlements need only their own leaves.
const HEARTBEAT_RESERVE: u64 = 64;
const NEW_BUSINESS: bool = true;
const EXIT: bool = false;
const ENC_LEN: u64 = 128;
/// Code of this version runs on a pool at this version or below, so the upgrade works before `migrate`, and a
/// later `migrate` past it retires this code and every package linked to it, the loan rooms included. Inserts alone
/// need the exact version (`insert_leaves`): one pool's leaves never mix untagged v1 events with tagged ones.
const VERSION: u16 = 2;
/// Wind-down: `MODE_EXIT_ONLY` refuses new pool business (deposit, grant, transfer, lock, reserve) and keeps every
/// exit; `MODE_CLOSED` refuses every value call.
const MODE_LIVE: u8 = 0;
const MODE_EXIT_ONLY: u8 = 1;
const MODE_CLOSED: u8 = 2;
/// INFERRED: A §6 names the ext fields and not the kind numbers. Transfer is 1, withdraw is 2.
const EXT_TRANSFER: u8 = 1;
const EXT_WITHDRAW: u8 = 2;
/// `transfer2`'s `now_s` is on this grid and at most the window behind the clock, the rule of `essey_v4::action`.
const NOW_STEP_S: u64 = 15;
const NOW_WINDOW_S: u64 = 120;
/// ess4/js2 as a big-endian integer. Kept here: `essey_v3_config::domains` is a shared package, left as published.
const DOM_JS2: u256 = 7310313288123446066;
const E_CLOSED: u64 = 41_001;
const E_UNKNOWN_ROOT: u64 = 41_002;
const E_DUP_NULLIFIER: u64 = 41_003;
const E_SPENT: u64 = 41_004;
const E_BAD_PROOF: u64 = 41_005;
const E_FEE_COMMIT: u64 = 41_006;
const E_CAPACITY: u64 = 41_007;
const E_ROOM_NOT_ALLOWED: u64 = 41_008;
const E_RESERVATION: u64 = 41_009;
const E_LEAVES_ODD: u64 = 41_010;
const E_AMOUNT: u64 = 41_011;
const E_INSOLVENT: u64 = 41_012;
const E_VK_KIND: u64 = 41_013;
const E_FIELD: u64 = 41_014;
const E_RELAYER_FEE: u64 = 41_015;
const E_FEE_CFG: u64 = 41_016;
const E_ENC_LEN: u64 = 41_017;
const E_NO_RELAYER: u64 = 41_018;
const E_VK_UNPINNED: u64 = 41_019;
const E_VERSION: u64 = 41_020;
const E_TREE_NOT_FULL: u64 = 41_021;
const E_NULL_COUNT: u64 = 41_022;
const E_DENOM: u64 = 41_023;
const E_DECIMALS: u64 = 41_024;
const E_NO_GRANT: u64 = 41_027;
const E_NOT_CLOSED: u64 = 41_028;
const E_EXIT_ONLY: u64 = 41_029;
const E_MODE: u64 = 41_030;
const E_NOW_STEP: u64 = 41_031;
const E_NOW: u64 = 41_032;
const E_CAP_CT: u64 = 41_033;

/// Closeout H1/H2: the only amounts a coin may enter or leave the pool in, fixed by the coin's decimals. A change
/// ships as a package upgrade; no admin call can split a pool's anonymity set (V4 scope decision 3).
const DENOMS_6: vector<u64> = vector[100_000, 1_000_000, 10_000_000, 100_000_000];
const DENOMS_9: vector<u64> = vector[10_000_000, 100_000_000, 1_000_000_000];
/// DOS-01: a leaf of tree `k` is announced at index `k << TREE_SHIFT | position`; tree 0 keeps plain positions.
const TREE_SHIFT: u8 = 32;
public struct Pool<phantom T> has key {
    id: UID,
    version: u16,
    tree: Tree,
    nullifiers: Table<u256, bool>,
    balance: Balance<T>,
    faucet: Balance<T>,
    reserved_pairs: u64,
    room_reserved: Table<ID, u64>,
    allowed_rooms: VecSet<TypeName>,
    mode: u8,
    fee_cfg: ID,
    relayer_fee: u64,
    pvk_js: Option<PreparedVerifyingKey>,
    pvk_dep: Option<PreparedVerifyingKey>,
    vk_js_version: u64,
    vk_dep_version: u64,
    vk_js_hash: vector<u8>,
    vk_dep_hash: vector<u8>,
    /// Published flows leave this false. Only `enable_stub_for_testing` sets it, and that
    /// function is `#[test_only]`, so it is not in published bytecode.
    stub: bool,
}

public struct PoolAdminCap has key, store { id: UID }

public struct EdgeFeeKey has copy, drop, store {}

public struct DenomsKey has copy, drop, store {}

public struct GrantKey has copy, drop, store {}

/// Version 3's name for kind 12's pinned key, never written on chain. Kept declared: an upgrade may not drop a struct.
public struct CapsVkKey has copy, drop, store {}

/// Kind 12's pinned key is filed under this name from version 4. Version 3's `transfer2` emits no `Transfer2Call`
/// and reads `CapsVkKey`, which no version from 4 on writes, so it aborts 41_019 whatever is pinned here.
public struct CapsPinKey has copy, drop, store {}

/// Kind 12's pinned key, a dynamic field because an upgrade may not add a field to `Pool`. While it is absent
/// `transfer2` aborts 41_019: pinning it is the only switch, since anyone may call `transfer2` directly.
public struct CapsVk has store {
    pvk: PreparedVerifyingKey,
    version: u64,
    hash: vector<u8>,
}

/// DOS-01. `Pool.tree` stays tree 0. Tree `k >= 1` is the one `ActiveTreeKey` holds while `TreeNoKey` is `k`.
public struct TreeNoKey has copy, drop, store {}

public struct ActiveTreeKey has copy, drop, store {}

/// A root of a rolled tree `k >= 1`, kept for good. Tree 0's roots stay in `Pool.tree`'s own ring.
public struct OldRootKey has copy, drop, store { root: u256 }

public struct TreeRolled has copy, drop { tree: u64 }

/// TESTNET only (D-REQ-7). Held by the relayer. Gates `faucet_grant`.
public struct FaucetCap has key, store { id: UID }

/// Version 1's leaf event, never emitted since version 2. Kept declared: an upgrade may not drop a struct.
public struct NewCommitment has copy, drop {
    index: u64,
    commitment: u256,
    enc: vector<u8>,
}

/// E-27. `enc` is 128 bytes. No amount and no address. `pool` and `T` name the tree the leaf joined.
public struct PoolCommitment<phantom T> has copy, drop {
    pool: ID,
    index: u64,
    commitment: u256,
    enc: vector<u8>,
}

public struct NewNullifier has copy, drop { nullifier: u256 }

/// One per `transfer2`, capped or plain alike: the call's own public arguments that a cap is read from, so a reader
/// takes them from the pool and never from a transaction's inputs. Nothing here that the call did not already show.
public struct Transfer2Call<phantom T> has copy, drop {
    pool: ID,
    n0: u256,
    n1: u256,
    outs: vector<u256>,
    eph_x: u256,
    now_s: u64,
    cap_ct: vector<u256>,
}

public struct PoolEvent has copy, drop { id: ID }

/// A §6 `ext = {relayer_fee, recipient, relayer, nonce_or_round, kind}`.
/// `extHash = keccak256(bcs(ext)) mod R`. A kind that pays no one puts @0x0 in `recipient`.
/// A self-submitted call puts @0x0 in `relayer`.
public struct Ext has copy, drop {
    relayer_fee: u64,
    recipient: address,
    relayer: address,
    nonce_or_round: u64,
    kind: u8,
}

fun init(ctx: &mut TxContext) {
    transfer::public_transfer(PoolAdminCap { id: object::new(ctx) }, ctx.sender());
    transfer::public_transfer(FaucetCap { id: object::new(ctx) }, ctx.sender());
}

/// E-25, 0098 F2 (B): the pool's one public relayer fee in `T`, fixed here. No function sets it later.
public fun new_pool<T>(
    _cap: &PoolAdminCap,
    cfg: &FeeConfig<T>,
    relayer_fee: u64,
    currency: &Currency<T>,
    ctx: &mut TxContext,
) {
    create(cfg, relayer_fee, denoms_for(currency.decimals()), ctx)
}

fun create<T>(cfg: &FeeConfig<T>, relayer_fee: u64, denoms: vector<u64>, ctx: &mut TxContext) {
    let mut pool = Pool<T> {
        id: object::new(ctx),
        version: VERSION,
        tree: merkle_tree::new(DEPTH),
        nullifiers: table::new(ctx),
        balance: balance::zero(),
        faucet: balance::zero(),
        reserved_pairs: 0,
        room_reserved: table::new(ctx),
        allowed_rooms: vec_set::empty(),
        mode: MODE_LIVE,
        fee_cfg: object::id(cfg),
        relayer_fee,
        pvk_js: option::none<PreparedVerifyingKey>(),
        pvk_dep: option::none<PreparedVerifyingKey>(),
        vk_js_version: 0,
        vk_dep_version: 0,
        vk_js_hash: vector[],
        vk_dep_hash: vector[],
        stub: false,
    };
    dynamic_field::add(&mut pool.id, DenomsKey {}, denoms);
    event::emit(PoolEvent { id: object::id(&pool) });
    transfer::share_object(pool);
}

public fun allow_room<T, W: drop>(_cap: &PoolAdminCap, p: &mut Pool<T>) {
    check_version(p);
    let w = type_name::with_defining_ids<W>();
    if (!vec_set::contains(&p.allowed_rooms, &w)) vec_set::insert(&mut p.allowed_rooms, w);
}

/// Retires a room package: every room call with `W` then aborts 41_008, in every pool code version, because
/// each one reads `allowed_rooms` (`witness`). Whatever `W`'s rooms still lock stays locked until `allow_room`.
public fun deny_room<T, W: drop>(_cap: &PoolAdminCap, p: &mut Pool<T>) {
    check_version(p);
    let w = type_name::with_defining_ids<W>();
    if (vec_set::contains(&p.allowed_rooms, &w)) vec_set::remove(&mut p.allowed_rooms, &w);
}

public fun migrate<T>(_cap: &PoolAdminCap, p: &mut Pool<T>) {
    assert!(p.version < VERSION, E_VERSION);
    p.version = VERSION;
}

/// The one grant `faucet_grant` pays, so no transaction names an amount (closeout H2, Q7).
public fun set_faucet_grant<T>(_cap: &PoolAdminCap, p: &mut Pool<T>, value: u64) {
    check_version(p);
    assert!(value > 0, E_AMOUNT);
    if (dynamic_field::exists(&p.id, GrantKey {})) *dynamic_field::borrow_mut(&mut p.id, GrantKey {}) = value
    else dynamic_field::add(&mut p.id, GrantKey {}, value);
}

/// PRV-02 O5: deposit, faucet, transfer and withdraw take the edge config once one is set. `fee_cfg` stays the
/// config every loan and sale reads (`fee_cfg_id`), in every package version, so it is the one held at rate 0.
public fun set_edge_fee_cfg<T>(_cap: &PoolAdminCap, p: &mut Pool<T>, cfg: &FeeConfig<T>) {
    check_version(p);
    let id = object::id(cfg);
    assert!(id != p.fee_cfg, E_FEE_CFG);
    if (dynamic_field::exists(&p.id, EdgeFeeKey {})) *dynamic_field::borrow_mut(&mut p.id, EdgeFeeKey {}) = id
    else dynamic_field::add(&mut p.id, EdgeFeeKey {}, id);
}

public fun set_mode<T>(_cap: &PoolAdminCap, p: &mut Pool<T>, mode: u8) {
    check_version(p);
    assert!(mode <= MODE_CLOSED, E_MODE);
    p.mode = mode
}

public fun fund_faucet<T>(_cap: &PoolAdminCap, p: &mut Pool<T>, c: Coin<T>) {
    check_version(p);
    p.faucet.join(coin::into_balance(c));
}

/// Moves a closed pool's faucet reserve to its successor. Only `faucet`: `balance` backs notes and leaves by proof alone.
public fun take_faucet<T>(_cap: &PoolAdminCap, p: &mut Pool<T>, ctx: &mut TxContext): Coin<T> {
    check_version(p);
    assert!(p.mode == MODE_CLOSED, E_NOT_CLOSED);
    coin::from_balance(p.faucet.withdraw_all(), ctx)
}

/// Shares a version-1 key. Kind 10, 11 or 12. The bytes are prepared once here.
public fun issue_vk(
    _cap: &PoolAdminCap,
    kind: u8,
    vk_bytes: vector<u8>,
    ctx: &mut TxContext,
): ID {
    assert!(known_kind(kind), E_VK_KIND);
    let vk = pool_vk::issue(kind, vk_bytes, ctx);
    let id = object::id(&vk);
    pool_vk::share(vk);
    id
}

public fun replace_vk(_cap: &PoolAdminCap, vk: &mut VerifyingKey, vk_bytes: vector<u8>) {
    pool_vk::replace(vk, vk_bytes);
}

/// Copies the prepared key onto the pool. Later `replace_vk` calls do nothing until the next pin.
public fun pin_vk<T>(_cap: &PoolAdminCap, p: &mut Pool<T>, vk: &VerifyingKey) {
    check_version(p);
    let kind = vk.kind();
    assert!(known_kind(kind), E_VK_KIND);
    if (kind == pool_vk::kind_js4()) {
        p.pvk_js = option::some(vk.pvk());
        p.vk_js_version = vk.version();
        p.vk_js_hash = vk.vk_hash();
    } else if (kind == pool_vk::kind_dep()) {
        p.pvk_dep = option::some(vk.pvk());
        p.vk_dep_version = vk.version();
        p.vk_dep_hash = vk.vk_hash();
    } else pin_caps_vk(p, vk)
}

fun pin_caps_vk<T>(p: &mut Pool<T>, vk: &VerifyingKey) {
    if (!caps_pinned(p)) {
        let first = CapsVk { pvk: vk.pvk(), version: vk.version(), hash: vk.vk_hash() };
        dynamic_field::add(&mut p.id, CapsPinKey {}, first);
        return
    };
    let pinned: &mut CapsVk = dynamic_field::borrow_mut(&mut p.id, CapsPinKey {});
    pinned.pvk = vk.pvk();
    pinned.version = vk.version();
    pinned.hash = vk.vk_hash();
}

/// DEP, kind 11. One verify. The coin's value is the public edge; `note` carries no pubkey (D-REQ-4).
/// `_ctx` is unused: deposit pays no relayer fee, and the sender is not an authority.
public fun deposit<T>(
    p: &mut Pool<T>,
    cfg: &FeeConfig<T>,
    coin: Coin<T>,
    proof: vector<u8>,
    note: u256,
    fee_note: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    fee_commit: u256,
    enc_note: vector<u8>,
    enc_fee: vector<u8>,
    clock: &Clock,
    _ctx: &mut TxContext,
) {
    live_new(p);
    let value = coin.value();
    assert_denom(p, value);
    let leaves = vector[note, fee_note];
    let encs = vector[enc_note, enc_fee];
    leaves_ok(&leaves, &encs);
    in_field(eph_x);
    in_field(eph_y);
    in_field(fee_ct);
    assert!(room_for(p, p.reserved_pairs as u128, 1, NEW_BUSINESS), E_CAPACITY);
    let (commit, version) = accept_fee(p, cfg, fee_commit, clock);
    let h_ctx = h_ctx_dep(value as u256, dep_fee_base(false, value), commit, eph_x, eph_y, fee_ct, version);
    verify(p, pool_vk::kind_dep(), pack(&vector[note, fee_note, h_ctx]), proof);
    p.balance.join(coin::into_balance(coin));
    insert_leaves(p, &leaves, &encs);
}

/// DEP, kind 11, with fee base pinned to 0 (E-21). The grant is the pool's `set_faucet_grant` value, still bound in
/// `hCtx`, so a non-zero `fee_bps` cannot take a fee: `fee_lane` sees base 0. The whole grant joins `balance`.
public fun faucet_grant<T>(
    p: &mut Pool<T>,
    _cap: &FaucetCap,
    cfg: &FeeConfig<T>,
    proof: vector<u8>,
    note: u256,
    fee_note: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    fee_commit: u256,
    enc_note: vector<u8>,
    enc_fee: vector<u8>,
    clock: &Clock,
) {
    live_new(p);
    let value = faucet_grant_value(p);
    assert!(p.faucet.value() >= value, E_INSOLVENT);
    let leaves = vector[note, fee_note];
    let encs = vector[enc_note, enc_fee];
    leaves_ok(&leaves, &encs);
    in_field(eph_x);
    in_field(eph_y);
    in_field(fee_ct);
    assert!(room_for(p, p.reserved_pairs as u128, 1, NEW_BUSINESS), E_CAPACITY);
    let (commit, version) = accept_fee(p, cfg, fee_commit, clock);
    let h_ctx = h_ctx_dep(value as u256, dep_fee_base(true, value), commit, eph_x, eph_y, fee_ct, version);
    verify(p, pool_vk::kind_dep(), pack(&vector[note, fee_note, h_ctx]), proof);
    p.balance.join(balance::split(&mut p.faucet, value));
    insert_leaves(p, &leaves, &encs);
}

/// JS4, kind 10, public amount 0. Inserts the four leaves `(out0, out1, fee_note, pad)`.
/// The proof binds `relayer` through `ext`; `ctx.sender()` is neither payee nor authority.
public fun transfer<T>(
    p: &mut Pool<T>,
    cfg: &FeeConfig<T>,
    proof: vector<u8>,
    root: u256,
    n0: u256,
    n1: u256,
    outs: vector<u256>,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    fee_commit: u256,
    relayer: address,
    relayer_fee: u64,
    encs: vector<vector<u8>>,
    clock: &Clock,
    ctx: &mut TxContext,
) {
    joinsplit(
        p, cfg, proof, root, n0, n1, outs, eph_x, eph_y, fee_ct, fee_commit,
        relayer_fee, @0x0, relayer, 0, encs, EXT_TRANSFER, clock,
    );
    pay(p, relayer_fee, relayer, ctx);
}

/// JS4C, kind 12: `transfer` with `now_s` and the two `cap_ct` fields bound into the proof's digest (`h_ctx_js2`).
/// Move cannot tell a capped spend from a plain one: one proof, two nullifiers, four leaves, as `transfer`.
public fun transfer2<T>(
    p: &mut Pool<T>,
    cfg: &FeeConfig<T>,
    proof: vector<u8>,
    root: u256,
    n0: u256,
    n1: u256,
    outs: vector<u256>,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    fee_commit: u256,
    relayer: address,
    relayer_fee: u64,
    encs: vector<vector<u8>>,
    now_s: u64,
    cap_ct: vector<u256>,
    clock: &Clock,
    ctx: &mut TxContext,
) {
    joinsplit2(
        p, cfg, proof, root, n0, n1, outs, eph_x, eph_y, fee_ct, fee_commit, relayer, relayer_fee, encs,
        now_s, cap_ct, clock,
    );
    pay(p, relayer_fee, relayer, ctx);
}

/// JS4, kind 10. `publicAmount = -amount` (mod R). `recipient` is the fresh-address edge (D-REQ-2).
/// The proof binds `recipient` and `relayer` through `ext`, so a submitter cannot redirect either.
public fun withdraw<T>(
    p: &mut Pool<T>,
    cfg: &FeeConfig<T>,
    proof: vector<u8>,
    root: u256,
    n0: u256,
    n1: u256,
    outs: vector<u256>,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    fee_commit: u256,
    amount: u64,
    recipient: address,
    relayer: address,
    relayer_fee: u64,
    encs: vector<vector<u8>>,
    clock: &Clock,
    ctx: &mut TxContext,
) {
    assert_denom(p, amount);
    assert!(p.balance.value() >= amount, E_INSOLVENT);
    assert!(p.balance.value() - amount >= relayer_fee, E_INSOLVENT);
    joinsplit(
        p, cfg, proof, root, n0, n1, outs, eph_x, eph_y, fee_ct, fee_commit,
        relayer_fee, recipient, relayer, public_amount_withdraw(amount), encs, EXT_WITHDRAW, clock,
    );
    pay(p, amount, recipient, ctx);
    pay(p, relayer_fee, relayer, ctx);
}

/// Nullify two notes, insert the `(change, fee_note)` pair, reserve one pair. No verify.
public fun room_lock_spend<T, W: drop>(
    p: &mut Pool<T>,
    _w: W,
    room: ID,
    root: u256,
    n0: u256,
    n1: u256,
    change: u256,
    fee_note: u256,
    enc_change: vector<u8>,
    enc_fee: vector<u8>,
) {
    live_new(p);
    witness<T, W>(p);
    let leaves = vector[change, fee_note];
    let encs = vector[enc_change, enc_fee];
    leaves_ok(&leaves, &encs);
    let reserved_after = (p.reserved_pairs as u128) + 1;
    assert!(room_for(p, reserved_after, 1, NEW_BUSINESS), E_CAPACITY);
    mark_spent(p, root, n0, n1);
    insert_leaves(p, &leaves, &encs);
    credit_reserved(p, room, 1);
}

/// Nullify two notes and insert an even leaf vector. No reserve and no verify. A settlement
/// (repay, `repay.move`): it admits no new value, so it needs only its own leaves (0061:10).
public fun room_spend<T, W: drop>(
    p: &mut Pool<T>,
    _w: W,
    root: u256,
    n0: u256,
    n1: u256,
    leaves: vector<u256>,
    encs: vector<vector<u8>>,
) {
    live(p);
    witness<T, W>(p);
    leaves_ok(&leaves, &encs);
    let pairs = (leaves.length() / 2) as u128;
    assert!(room_for(p, p.reserved_pairs as u128, pairs, EXIT), E_CAPACITY);
    mark_spent(p, root, n0, n1);
    insert_leaves(p, &leaves, &encs);
}

/// Z1: every hidden room action spends 2 nullifiers and inserts 4 leaves, here. Exit class like the R1 settlements;
/// a caller adding value (collateral lock, top-up) calls `assert_new_business_room(p, 2)` first. A lock's nullifier
/// lands in the one table like a note's, so of a settle and a reclaim of one lock the second aborts 41_004.
public fun room_apply<T, W: drop>(
    p: &mut Pool<T>,
    _w: W,
    root: u256,
    nulls: vector<u256>,
    leaves: vector<u256>,
    encs: vector<vector<u8>>,
) {
    live(p);
    witness<T, W>(p);
    assert!(nulls.length() == 2, E_NULL_COUNT);
    assert!(leaves.length() == 4, E_LEAVES_ODD);
    leaves_ok(&leaves, &encs);
    assert!(room_for(p, p.reserved_pairs as u128, 2, EXIT), E_CAPACITY);
    mark_spent(p, root, nulls[0], nulls[1]);
    insert_leaves(p, &leaves, &encs);
}

/// Insert an even leaf vector, consuming `from_reserved` of `room`'s reservation. No verify.
/// Gated by `witness`: only the module that declares `W` can pack it, and `W` must have been
/// `allow_room`'d. An outside package cannot construct that witness. Left `public` so `essey_v3`
/// and `essey_v3_sale` can call it; `public(package)` would block them until a later upgrade.
public fun room_insert<T, W: drop>(
    p: &mut Pool<T>,
    _w: W,
    room: ID,
    leaves: vector<u256>,
    encs: vector<vector<u8>>,
    from_reserved: u64,
) {
    live(p);
    witness<T, W>(p);
    leaves_ok(&leaves, &encs);
    let pairs = leaves.length() / 2;
    let held = room_reserved(p, room);
    assert!(from_reserved <= held && from_reserved <= pairs, E_RESERVATION);
    let reserved_after = (p.reserved_pairs as u128) - (from_reserved as u128);
    assert!(room_for(p, reserved_after, pairs as u128, EXIT), E_CAPACITY);
    insert_leaves(p, &leaves, &encs);
    debit_reserved(p, room, from_reserved);
}

/// HEARTBEAT: one pair leaves `room`'s reservation and one is reserved again, so the room still
/// holds what it held. Like an exit it needs only its own 2 leaves, so it may use the reserve.
public fun room_heartbeat<T, W: drop>(
    p: &mut Pool<T>,
    _w: W,
    room: ID,
    leaves: vector<u256>,
    encs: vector<vector<u8>>,
) {
    live(p);
    witness<T, W>(p);
    leaves_ok(&leaves, &encs);
    assert!(leaves.length() == 2, E_LEAVES_ODD);
    assert!(room_reserved(p, room) >= 1, E_RESERVATION);
    assert!(room_for(p, p.reserved_pairs as u128, 1, EXIT), E_CAPACITY);
    debit_reserved(p, room, 1);
    insert_leaves(p, &leaves, &encs);
    credit_reserved(p, room, 1);
}

/// The new-business rule of `room_for` for a caller that then inserts through an exit-class call (top-up).
/// Capacity only, never the mode: V4 calls it on every priced action, repay and liquidation among them, because the
/// action kind is hidden (`essey_v4` `action.move`). V4's loan wind-down is market ltv 0.
public fun assert_new_business_room<T>(p: &Pool<T>, pairs: u64) {
    assert!(room_for(p, p.reserved_pairs as u128, pairs as u128, NEW_BUSINESS), E_CAPACITY);
}

public fun room_reserve<T, W: drop>(p: &mut Pool<T>, _w: W, room: ID, pairs: u64) {
    live_new(p);
    witness<T, W>(p);
    let reserved_after = (p.reserved_pairs as u128) + (pairs as u128);
    assert!(room_for(p, reserved_after, 0, NEW_BUSINESS), E_CAPACITY);
    credit_reserved(p, room, pairs);
}

public fun room_release<T, W: drop>(p: &mut Pool<T>, _w: W, room: ID, pairs: u64) {
    live(p);
    witness<T, W>(p);
    assert!(room_reserved(p, room) >= pairs, E_RESERVATION);
    if (pairs == 0) return;
    debit_reserved(p, room, pairs);
}

/// Pays the relayer fee fixed at `new` to `ctx.sender()`. A different `fee` aborts 41_015.
/// Same witness gate as `room_insert`: an outside package cannot pack an allowed `W`.
public fun room_pay_relayer<T, W: drop>(p: &mut Pool<T>, _w: W, fee: u64, ctx: &mut TxContext) {
    live(p);
    witness<T, W>(p);
    assert!(fee == p.relayer_fee, E_RELAYER_FEE);
    pay(p, fee, ctx.sender(), ctx);
}

/// DOS-01, permissionless: once the active tree cannot take one more new-business pair, anyone may start the next
/// one. Notes in a rolled tree stay spendable against its kept roots (`known_root`). Older pool code still sees
/// only tree 0, so after the first roll it can insert at most into tree 0's last free leaves.
public fun roll_tree<T>(p: &mut Pool<T>) {
    live(p);
    assert!(!room_for(p, p.reserved_pairs as u128, 1, NEW_BUSINESS), E_TREE_NOT_FULL);
    let k = tree_no(p);
    if (k == 0) dynamic_field::add(&mut p.id, TreeNoKey {}, 1u64)
    else {
        let old: Tree = dynamic_field::remove(&mut p.id, ActiveTreeKey {});
        keep_roots(p, &old);
        *dynamic_field::borrow_mut(&mut p.id, TreeNoKey {}) = k + 1;
    };
    dynamic_field::add(&mut p.id, ActiveTreeKey {}, merkle_tree::new(DEPTH));
    event::emit(TreeRolled { tree: k + 1 });
}

public fun is_known_root<T>(p: &Pool<T>, r: u256): bool { known_root(p, r) }

public fun is_spent<T>(p: &Pool<T>, n: u256): bool { table::contains(&p.nullifiers, n) }

public fun root<T>(p: &Pool<T>): u256 { merkle_tree::root(active(p)) }

/// The next position in the active tree, not counting rolled trees.
public fun next_index<T>(p: &Pool<T>): u64 { merkle_tree::next_index(active(p)) }

public fun tree_no<T>(p: &Pool<T>): u64 {
    if (dynamic_field::exists(&p.id, TreeNoKey {})) *dynamic_field::borrow(&p.id, TreeNoKey {}) else 0
}

public fun balance<T>(p: &Pool<T>): u64 { p.balance.value() }

public fun faucet_balance<T>(p: &Pool<T>): u64 { p.faucet.value() }

public fun reserved_pairs<T>(p: &Pool<T>): u64 { p.reserved_pairs }

public fun room_reserved<T>(p: &Pool<T>, room: ID): u64 {
    if (table::contains(&p.room_reserved, room)) *table::borrow(&p.room_reserved, room) else 0
}

public fun mode<T>(p: &Pool<T>): u8 { p.mode }

public fun version<T>(p: &Pool<T>): u16 { p.version }

public fun fee_cfg_id<T>(p: &Pool<T>): ID { p.fee_cfg }

public fun edge_fee_cfg_id<T>(p: &Pool<T>): ID {
    if (dynamic_field::exists(&p.id, EdgeFeeKey {})) *dynamic_field::borrow(&p.id, EdgeFeeKey {})
    else p.fee_cfg
}

public fun relayer_fee<T>(p: &Pool<T>): u64 { p.relayer_fee }

public fun denominations<T>(p: &Pool<T>): vector<u64> { *dynamic_field::borrow(&p.id, DenomsKey {}) }

public fun faucet_grant_value<T>(p: &Pool<T>): u64 {
    assert!(dynamic_field::exists(&p.id, GrantKey {}), E_NO_GRANT);
    *dynamic_field::borrow(&p.id, GrantKey {})
}

public fun denoms_for(decimals: u8): vector<u64> {
    if (decimals == 6) DENOMS_6
    else if (decimals == 9) DENOMS_9
    else abort E_DECIMALS
}

public fun vk_version<T>(p: &Pool<T>, kind: u8): u64 {
    if (kind == pool_vk::kind_js4()) p.vk_js_version
    else if (kind == pool_vk::kind_dep()) p.vk_dep_version
    else if (kind != pool_vk::kind_js4c()) abort E_VK_KIND
    else if (caps_pinned(p)) caps_vk(p).version
    else 0
}

public fun vk_hash<T>(p: &Pool<T>, kind: u8): vector<u8> {
    if (kind == pool_vk::kind_js4()) p.vk_js_hash
    else if (kind == pool_vk::kind_dep()) p.vk_dep_hash
    else if (kind != pool_vk::kind_js4c()) abort E_VK_KIND
    else if (caps_pinned(p)) caps_vk(p).hash
    else vector[]
}

public fun room_allowed<T, W>(p: &Pool<T>): bool {
    vec_set::contains(&p.allowed_rooms, &type_name::with_defining_ids<W>())
}

public fun ext_kind_transfer(): u8 { EXT_TRANSFER }

public fun ext_kind_withdraw(): u8 { EXT_WITHDRAW }

public fun enc_len(): u64 { ENC_LEN }

public fun depth(): u64 { DEPTH }

public fun cap_leaves(): u64 { CAP_LEAVES }

public fun heartbeat_reserve(): u64 { HEARTBEAT_RESERVE }

/// E-21. Deposit passes `false` (base = value). Faucet passes `true` (base = 0).
public fun dep_fee_base(is_faucet: bool, value: u64): u256 {
    if (is_faucet) 0 else (value as u256)
}

/// `hCtx = Poseidon8(DOM_DEP, value, base, fee_commit, ephX, ephY, fee_ct, cfg_version)`.
/// Still one digest. Groth16 public inputs stay `note, fee_note, hCtx` (3).
public fun h_ctx_dep(
    value: u256,
    base: u256,
    fee_commit: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    cfg_version: u256,
): u256 {
    poseidon_bn254(&vector[
        domains::dom_dep(), value, base, fee_commit, eph_x, eph_y, fee_ct, cfg_version,
    ])
}

/// `hOut = Poseidon5(DOM_JSO, out0, out1, fee_note, pad)`.
public fun h_out_js(out0: u256, out1: u256, fee_note: u256, pad: u256): u256 {
    poseidon_bn254(&vector[domains::dom_jso(), out0, out1, fee_note, pad])
}

/// `hCtx = Poseidon9(DOM_JS, publicAmount, extHash, fee_commit, ephX, ephY, fee_ct, cfg_version,
/// relayer_fee)`. E-22 inserts `fee_ct` after `ephY`. JS4 folds the `relayer_fee` its conservation
/// used as the ninth term, so `relayer_fee` here must be the amount the caller pays out: a proof
/// made with a different fee then fails `verify`. `ext_hash` alone does not do this, because the
/// circuit takes `extHash` as an opaque input.
public fun h_ctx_js(
    public_amount: u256,
    ext_hash: u256,
    fee_commit: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    cfg_version: u256,
    relayer_fee: u256,
): u256 {
    poseidon_bn254(&vector[
        domains::dom_js(), public_amount, ext_hash, fee_commit, eph_x, eph_y, fee_ct, cfg_version,
        relayer_fee,
    ])
}

/// `hCtx2 = Poseidon12(DOM_JS2, the eight terms of `h_ctx_js`, now_s, cap_ct0, cap_ct1)`.
public fun h_ctx_js2(
    public_amount: u256,
    ext_hash: u256,
    fee_commit: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    cfg_version: u256,
    relayer_fee: u256,
    now_s: u256,
    cap_ct0: u256,
    cap_ct1: u256,
): u256 {
    poseidon_bn254(&vector[
        DOM_JS2, public_amount, ext_hash, fee_commit, eph_x, eph_y, fee_ct, cfg_version, relayer_fee,
        now_s, cap_ct0, cap_ct1,
    ])
}

public fun public_amount_withdraw(amount: u64): u256 {
    if (amount == 0) 0 else domains::r() - (amount as u256)
}

public fun ext_hash(
    relayer_fee: u64,
    recipient: address,
    relayer: address,
    nonce_or_round: u64,
    kind: u8,
): u256 {
    let ext = Ext { relayer_fee, recipient, relayer, nonce_or_round, kind };
    sui::address::from_bytes(keccak256(&bcs::to_bytes(&ext))).to_u256() % domains::r()
}

/// INFERRED: during grace the opening that `accept` returns was committed at `version - 1`,
/// because `update` bumps the version by one and Poseidon9 binds `cfg_version` into `fee_commit`.
public fun folded_fee_version<T>(cfg: &FeeConfig<T>, claimed: u256, clock: &Clock): u256 {
    assert!(fee_config::acceptable(cfg, claimed, clock), E_FEE_COMMIT);
    let v = fee_config::version(cfg);
    let used = if (claimed == fee_config::commit(cfg)) v else v - 1;
    used as u256
}

fun joinsplit<T>(
    p: &mut Pool<T>,
    cfg: &FeeConfig<T>,
    proof: vector<u8>,
    root: u256,
    n0: u256,
    n1: u256,
    outs: vector<u256>,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    fee_commit: u256,
    relayer_fee: u64,
    recipient: address,
    relayer: address,
    public_amount: u256,
    encs: vector<vector<u8>>,
    kind: u8,
    clock: &Clock,
) {
    if (kind == EXT_TRANSFER) live_new(p) else live(p);
    assert!(relayer_fee == p.relayer_fee, E_RELAYER_FEE);
    assert!(relayer != @0x0 || relayer_fee == 0, E_NO_RELAYER);
    // JS4 always inserts two pairs. A length other than 4 is the wrong shape (D-REQ-6).
    assert!(outs.length() == 4, E_LEAVES_ODD);
    leaves_ok(&outs, &encs);
    in_field(eph_x);
    in_field(eph_y);
    in_field(fee_ct);
    in_field(public_amount);
    // 0070:11: a transfer is new business, a withdraw stays an exit.
    assert!(room_for(p, p.reserved_pairs as u128, 2, kind == EXT_TRANSFER), E_CAPACITY);
    check_spend(p, root, n0, n1);
    let (commit, version) = accept_fee(p, cfg, fee_commit, clock);
    let ext = ext_hash(relayer_fee, recipient, relayer, 0, kind);
    let h_out = h_out_js(outs[0], outs[1], outs[2], outs[3]);
    let h_ctx = h_ctx_js(
        public_amount, ext, commit, eph_x, eph_y, fee_ct, version, relayer_fee as u256,
    );
    verify(p, pool_vk::kind_js4(), pack(&vector[root, n0, n1, h_out, h_ctx]), proof);
    mark_spent(p, root, n0, n1);
    insert_leaves(p, &outs, &encs);
}

/// `joinsplit` for a transfer, with the kind-12 key and digest. `joinsplit` itself is left as published.
fun joinsplit2<T>(
    p: &mut Pool<T>,
    cfg: &FeeConfig<T>,
    proof: vector<u8>,
    root: u256,
    n0: u256,
    n1: u256,
    outs: vector<u256>,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    fee_commit: u256,
    relayer: address,
    relayer_fee: u64,
    encs: vector<vector<u8>>,
    now_s: u64,
    cap_ct: vector<u256>,
    clock: &Clock,
) {
    live_new(p);
    assert!(relayer_fee == p.relayer_fee, E_RELAYER_FEE);
    assert!(relayer != @0x0 || relayer_fee == 0, E_NO_RELAYER);
    assert!(outs.length() == 4, E_LEAVES_ODD);
    leaves_ok(&outs, &encs);
    in_field(eph_x);
    in_field(eph_y);
    in_field(fee_ct);
    assert!(cap_ct.length() == 2, E_CAP_CT);
    in_field(cap_ct[0]);
    in_field(cap_ct[1]);
    assert_now(now_s, clock);
    assert!(room_for(p, p.reserved_pairs as u128, 2, NEW_BUSINESS), E_CAPACITY);
    check_spend(p, root, n0, n1);
    let (commit, version) = accept_fee(p, cfg, fee_commit, clock);
    let ext = ext_hash(relayer_fee, @0x0, relayer, 0, EXT_TRANSFER);
    let h_out = h_out_js(outs[0], outs[1], outs[2], outs[3]);
    let h_ctx = h_ctx_js2(
        0, ext, commit, eph_x, eph_y, fee_ct, version, relayer_fee as u256, now_s as u256, cap_ct[0], cap_ct[1],
    );
    verify(p, pool_vk::kind_js4c(), pack(&vector[root, n0, n1, h_out, h_ctx]), proof);
    mark_spent(p, root, n0, n1);
    insert_leaves(p, &outs, &encs);
    event::emit(Transfer2Call<T> { pool: object::id(p), n0, n1, outs, eph_x, now_s, cap_ct });
}

fun assert_now(now_s: u64, clock: &Clock) {
    assert!(now_s % NOW_STEP_S == 0, E_NOW_STEP);
    let clock_s = clock.timestamp_ms() / 1000;
    assert!(now_s <= clock_s && clock_s - now_s <= NOW_WINDOW_S, E_NOW);
}

fun accept_fee<T>(p: &Pool<T>, cfg: &FeeConfig<T>, claimed: u256, clock: &Clock): (u256, u256) {
    assert!(object::id(cfg) == edge_fee_cfg_id(p), E_FEE_CFG);
    assert!(claimed < domains::r(), E_FIELD);
    assert!(fee_config::acceptable(cfg, claimed, clock), E_FEE_COMMIT);
    let accepted = fee_config::accept(cfg, claimed, clock);
    (accepted, folded_fee_version(cfg, accepted, clock))
}

fun verify<T>(p: &Pool<T>, kind: u8, pubs: vector<u8>, proof: vector<u8>) {
    if (p.stub) return;
    let pvk = prepared(p, kind);
    assert!(pool_vk::verify(pvk, pubs, proof), E_BAD_PROOF);
}

fun prepared<T>(p: &Pool<T>, kind: u8): &PreparedVerifyingKey {
    if (kind == pool_vk::kind_js4()) {
        assert!(option::is_some(&p.pvk_js), E_VK_UNPINNED);
        option::borrow(&p.pvk_js)
    } else if (kind == pool_vk::kind_dep()) {
        assert!(option::is_some(&p.pvk_dep), E_VK_UNPINNED);
        option::borrow(&p.pvk_dep)
    } else if (kind == pool_vk::kind_js4c()) {
        assert!(caps_pinned(p), E_VK_UNPINNED);
        &caps_vk(p).pvk
    } else abort E_VK_KIND
}

fun known_kind(kind: u8): bool {
    kind == pool_vk::kind_js4() || kind == pool_vk::kind_dep() || kind == pool_vk::kind_js4c()
}

fun caps_pinned<T>(p: &Pool<T>): bool { dynamic_field::exists(&p.id, CapsPinKey {}) }

fun caps_vk<T>(p: &Pool<T>): &CapsVk { dynamic_field::borrow(&p.id, CapsPinKey {}) }

fun live<T>(p: &Pool<T>) {
    check_version(p);
    assert!(p.mode != MODE_CLOSED, E_CLOSED)
}

fun live_new<T>(p: &Pool<T>) {
    live(p);
    assert!(p.mode == MODE_LIVE, E_EXIT_ONLY)
}

fun check_version<T>(p: &Pool<T>) { assert!(p.version <= VERSION, E_VERSION) }

fun assert_denom<T>(p: &Pool<T>, amount: u64) { assert!(denominations(p).contains(&amount), E_DENOM) }

/// `W` is a witness, not a free argument. Move packs a struct only in the module that declares
/// it, so another package cannot build an allowed `W`. `allow_room` names the modules that may
/// call the room API. The entry points stay `public` because loan and sale live in other packages.
fun witness<T, W>(p: &Pool<T>) {
    assert!(vec_set::contains(&p.allowed_rooms, &type_name::with_defining_ids<W>()), E_ROOM_NOT_ALLOWED);
}

fun in_field(x: u256) { assert!(x < domains::r(), E_FIELD) }

fun enc_ok(e: &vector<u8>) { assert!(e.length() == ENC_LEN, E_ENC_LEN) }

fun leaves_ok(leaves: &vector<u256>, encs: &vector<vector<u8>>) {
    let n = leaves.length();
    assert!(n == encs.length(), E_ENC_LEN);
    assert!(n % 2 == 0, E_LEAVES_ODD);
    let mut i = 0;
    while (i < n) {
        in_field(leaves[i]);
        enc_ok(&encs[i]);
        i = i + 1;
    }
}

/// Inserted leaves plus two per reserved pair, after the call. New business must leave
/// `HEARTBEAT_RESERVE` leaves free; an exit or a heartbeat may fill the tree.
fun room_for<T>(p: &Pool<T>, reserved_after: u128, insert_pairs: u128, new_business: bool): bool {
    let after = (merkle_tree::next_index(active(p)) as u128) + 2 * reserved_after + 2 * insert_pairs;
    let keep = if (new_business) HEARTBEAT_RESERVE else 0;
    after + (keep as u128) <= (CAP_LEAVES as u128)
}

fun check_spend<T>(p: &Pool<T>, root: u256, n0: u256, n1: u256) {
    in_field(n0);
    in_field(n1);
    assert!(known_root(p, root), E_UNKNOWN_ROOT);
    assert!(n0 != n1, E_DUP_NULLIFIER);
    assert!(!table::contains(&p.nullifiers, n0) && !table::contains(&p.nullifiers, n1), E_SPENT);
}

fun mark_spent<T>(p: &mut Pool<T>, root: u256, n0: u256, n1: u256) {
    check_spend(p, root, n0, n1);
    table::add(&mut p.nullifiers, n0, true);
    table::add(&mut p.nullifiers, n1, true);
    event::emit(NewNullifier { nullifier: n0 });
    event::emit(NewNullifier { nullifier: n1 });
}

fun insert_leaves<T>(p: &mut Pool<T>, leaves: &vector<u256>, encs: &vector<vector<u8>>) {
    assert!(p.version == VERSION, E_VERSION);
    let pool = object::id(p);
    let n = leaves.length();
    let base = tree_no(p) << TREE_SHIFT;
    let mut i = 0;
    while (i < n) {
        let index = base | merkle_tree::insert_pair(active_mut(p), leaves[i], leaves[i + 1]);
        event::emit(PoolCommitment<T> { pool, index, commitment: leaves[i], enc: encs[i] });
        event::emit(PoolCommitment<T> { pool, index: index + 1, commitment: leaves[i + 1], enc: encs[i + 1] });
        i = i + 2;
    }
}

fun active<T>(p: &Pool<T>): &Tree {
    if (tree_no(p) == 0) &p.tree else dynamic_field::borrow(&p.id, ActiveTreeKey {})
}

fun active_mut<T>(p: &mut Pool<T>): &mut Tree {
    if (tree_no(p) == 0) &mut p.tree else dynamic_field::borrow_mut(&mut p.id, ActiveTreeKey {})
}

/// Tree 0's ring is read live even after a roll: older pool code may still insert there.
fun known_root<T>(p: &Pool<T>, r: u256): bool {
    if (merkle_tree::is_known_root(active(p), r)) return true;
    if (tree_no(p) == 0) return false;
    merkle_tree::is_known_root(&p.tree, r) || dynamic_field::exists(&p.id, OldRootKey { root: r })
}

fun keep_roots<T>(p: &mut Pool<T>, tree: &Tree) {
    let roots = merkle_tree::roots(tree);
    let mut i = 0;
    while (i < roots.length()) {
        let key = OldRootKey { root: roots[i] };
        if (roots[i] != 0 && !dynamic_field::exists(&p.id, key)) dynamic_field::add(&mut p.id, key, true);
        i = i + 1;
    }
}

fun credit_reserved<T>(p: &mut Pool<T>, room: ID, pairs: u64) {
    if (table::contains(&p.room_reserved, room)) {
        let n = table::borrow_mut(&mut p.room_reserved, room);
        *n = *n + pairs;
    } else {
        table::add(&mut p.room_reserved, room, pairs);
    };
    p.reserved_pairs = p.reserved_pairs + pairs;
}

fun debit_reserved<T>(p: &mut Pool<T>, room: ID, pairs: u64) {
    if (pairs == 0) return;
    let n = table::borrow_mut(&mut p.room_reserved, room);
    *n = *n - pairs;
    p.reserved_pairs = p.reserved_pairs - pairs;
}

fun pay<T>(p: &mut Pool<T>, amount: u64, to: address, ctx: &mut TxContext) {
    if (amount == 0) return;
    assert!(p.balance.value() >= amount, E_INSOLVENT);
    transfer::public_transfer(coin::from_balance(balance::split(&mut p.balance, amount), ctx), to);
}

fun pack(xs: &vector<u256>): vector<u8> {
    let mut out = vector[];
    let mut i = 0;
    while (i < xs.length()) {
        out.append(bcs::to_bytes(&xs[i]));
        i = i + 1;
    };
    out
}

#[test_only]
public fun init_for_testing(ctx: &mut TxContext) { init(ctx) }

/// `new_pool` without a `Currency`, which tests cannot share: the denominations of a coin of `decimals`.
#[test_only]
public fun new_for_testing<T>(
    _cap: &PoolAdminCap,
    cfg: &FeeConfig<T>,
    relayer_fee: u64,
    decimals: u8,
    ctx: &mut TxContext,
) {
    create(cfg, relayer_fee, denoms_for(decimals), ctx)
}

/// Adds `amount` to a test pool's denominations, for tests whose point is not the amount (fixed real-proof
/// fixtures, solvency sweeps). The rule itself is tested on pools that keep `denoms_for` exactly.
#[test_only]
public fun allow_amount_for_testing<T>(p: &mut Pool<T>, amount: u64) {
    let d: &mut vector<u64> = dynamic_field::borrow_mut(&mut p.id, DenomsKey {});
    if (!d.contains(&amount)) d.push_back(amount);
}

#[test_only]
public fun enable_stub_for_testing<T>(p: &mut Pool<T>) { p.stub = true }

#[test_only]
public fun disable_stub_for_testing<T>(p: &mut Pool<T>) { p.stub = false }

/// Kept for tests that move one pool from fee 0 to a fee mid-run (a08 ledger, sale, loan worlds).
/// `#[test_only]`, so published code has no writer of `relayer_fee` besides `new`.
#[test_only]
public fun set_relayer_fee_for_testing<T>(p: &mut Pool<T>, fee: u64) { p.relayer_fee = fee }

/// Read by the Sui Prover specs in `formal/specs/pool_specs` (spec state accessors, not in published bytecode).
#[test_only]
#[ext(pure)]
public fun balance_value_for_spec<T>(p: &Pool<T>): u64 { p.balance.value() }

#[test_only]
#[ext(pure)]
public fun is_spent_for_spec<T>(p: &Pool<T>, n: u256): bool { p.nullifiers.contains(n) }

#[test_only]
#[ext(pure)]
public fun mode_for_spec<T>(p: &Pool<T>): u8 { p.mode }

#[test_only]
#[ext(pure)]
public fun faucet_value_for_spec<T>(p: &Pool<T>): u64 { p.faucet.value() }

#[test_only]
public fun set_next_index_for_testing<T>(p: &mut Pool<T>, next_index: u64) {
    merkle_tree::set_next_index_for_testing(active_mut(p), next_index);
}

#[test_only]
public fun verify_pinned_for_testing<T>(
    p: &Pool<T>,
    kind: u8,
    pubs: vector<u8>,
    proof: vector<u8>,
): bool {
    pool_vk::verify(prepared(p, kind), pubs, proof)
}

#[test_only]
public fun commitment_parts<T>(e: &PoolCommitment<T>): (u64, u256, vector<u8>) {
    (e.index, e.commitment, e.enc)
}

#[test_only]
public fun commitment_pool<T>(e: &PoolCommitment<T>): ID { e.pool }

#[test_only]
public fun nullifier_of(e: &NewNullifier): u256 { e.nullifier }

#[test_only]
public fun transfer2_call_spend<T>(e: &Transfer2Call<T>): (ID, u256, u256, vector<u256>) {
    (e.pool, e.n0, e.n1, e.outs)
}

#[test_only]
public fun transfer2_call_cap<T>(e: &Transfer2Call<T>): (u256, u64, vector<u256>) { (e.eph_x, e.now_s, e.cap_ct) }

#[test_only]
public fun version_3_caps_key_exists_for_testing<T>(p: &Pool<T>): bool {
    dynamic_field::exists(&p.id, CapsVkKey {})
}

#[test_only]
public fun pool_event_id(e: &PoolEvent): ID { e.id }

#[test_only]
public fun abort_codes_for_testing(): vector<u64> {
    vector[
        E_CLOSED, E_UNKNOWN_ROOT, E_DUP_NULLIFIER, E_SPENT, E_BAD_PROOF, E_FEE_COMMIT,
        E_CAPACITY, E_ROOM_NOT_ALLOWED, E_RESERVATION, E_LEAVES_ODD, E_AMOUNT, E_INSOLVENT,
        E_VK_KIND, E_FIELD, E_RELAYER_FEE, E_FEE_CFG, E_ENC_LEN, E_NO_RELAYER, E_VK_UNPINNED, E_VERSION,
        E_TREE_NOT_FULL, E_NULL_COUNT, E_DENOM, E_DECIMALS, E_NO_GRANT, E_NOT_CLOSED, E_EXIT_ONLY, E_MODE,
    ]
}

#[test_only]
public fun rolled_tree(e: &TreeRolled): u64 { e.tree }

/// Inserts one pair into tree 0 the way pool code older than DOS-01 does, whatever tree is active.
#[test_only]
public fun insert_into_tree_0_for_testing<T>(p: &mut Pool<T>, left: u256, right: u256) {
    merkle_tree::insert_pair(&mut p.tree, left, right);
}

#[test_only]
public fun tree_0_root_for_testing<T>(p: &Pool<T>): u256 { merkle_tree::root(&p.tree) }

#[test_only]
public fun set_version_for_testing<T>(p: &mut Pool<T>, version: u16) { p.version = version }

#[test_only]
public fun modes_for_testing(): (u8, u8, u8) { (MODE_LIVE, MODE_EXIT_ONLY, MODE_CLOSED) }
