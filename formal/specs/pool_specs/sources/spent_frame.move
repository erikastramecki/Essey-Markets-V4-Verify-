/// L1.10 for `pool.move`: every function that takes `&mut Pool` leaves each spent nullifier spent. `n` is any
/// nullifier, so each clause reads "if `n` was spent before the call and the call returns, `n` is spent after it".
/// These specs name no target: each calls its entry and the prover renders the entry's own body.
module essey_v4_pool_specs::spent_frame;

use essey_v3_config::fee_config::FeeConfig;
use essey_v4_pool::pool::{Self, FaucetCap, Pool, PoolAdminCap};
use essey_v4_pool::pool_vk::VerifyingKey;
use specs::transfer_spec::{SpecTransferAddress, SpecTransferAddressExists};
use sui::clock::Clock;
use sui::coin::Coin;

#[mode(spec), ext(spec_only)]
use prover::prover::{clone, ensures};
#[mode(spec), ext(spec_only)]
use prover::ghost;

#[mode(spec), ext(spec(prove, ignore_abort))]
fun allow_room_keeps_spent<T, W: drop>(
    cap: &PoolAdminCap,
    p: &mut Pool<T>,
    n: u256,
) {
    let old = clone!(p);
    pool::allow_room<T, W>(cap, p);
    ensures(!old.is_spent_for_spec(n) || p.is_spent_for_spec(n));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun deny_room_keeps_spent<T, W: drop>(
    cap: &PoolAdminCap,
    p: &mut Pool<T>,
    n: u256,
) {
    let old = clone!(p);
    pool::deny_room<T, W>(cap, p);
    ensures(!old.is_spent_for_spec(n) || p.is_spent_for_spec(n));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun migrate_keeps_spent<T>(
    cap: &PoolAdminCap,
    p: &mut Pool<T>,
    n: u256,
) {
    let old = clone!(p);
    pool::migrate(cap, p);
    ensures(!old.is_spent_for_spec(n) || p.is_spent_for_spec(n));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun set_faucet_grant_keeps_spent<T>(
    cap: &PoolAdminCap,
    p: &mut Pool<T>,
    value: u64,
    n: u256,
) {
    let old = clone!(p);
    pool::set_faucet_grant(cap, p, value);
    ensures(!old.is_spent_for_spec(n) || p.is_spent_for_spec(n));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun set_edge_fee_cfg_keeps_spent<T>(
    cap: &PoolAdminCap,
    p: &mut Pool<T>,
    cfg: &FeeConfig<T>,
    n: u256,
) {
    let old = clone!(p);
    pool::set_edge_fee_cfg(cap, p, cfg);
    ensures(!old.is_spent_for_spec(n) || p.is_spent_for_spec(n));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun set_mode_keeps_spent<T>(
    cap: &PoolAdminCap,
    p: &mut Pool<T>,
    mode: u8,
    n: u256,
) {
    let old = clone!(p);
    pool::set_mode(cap, p, mode);
    ensures(!old.is_spent_for_spec(n) || p.is_spent_for_spec(n));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun fund_faucet_keeps_spent<T>(
    cap: &PoolAdminCap,
    p: &mut Pool<T>,
    c: Coin<T>,
    n: u256,
) {
    let old = clone!(p);
    pool::fund_faucet(cap, p, c);
    ensures(!old.is_spent_for_spec(n) || p.is_spent_for_spec(n));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun take_faucet_keeps_spent<T>(
    cap: &PoolAdminCap,
    p: &mut Pool<T>,
    ctx: &mut TxContext,
    n: u256,
): Coin<T> {
    let old = clone!(p);
    let coin = pool::take_faucet(cap, p, ctx);
    ensures(!old.is_spent_for_spec(n) || p.is_spent_for_spec(n));
    coin
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun pin_vk_keeps_spent<T>(
    cap: &PoolAdminCap,
    p: &mut Pool<T>,
    vk: &VerifyingKey,
    n: u256,
) {
    let old = clone!(p);
    pool::pin_vk(cap, p, vk);
    ensures(!old.is_spent_for_spec(n) || p.is_spent_for_spec(n));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun deposit_keeps_spent<T>(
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
    ctx: &mut TxContext,
    n: u256,
) {
    let old = clone!(p);
    pool::deposit(p, cfg, coin, proof, note, fee_note, eph_x, eph_y, fee_ct, fee_commit, enc_note, enc_fee, clock, ctx);
    ensures(!old.is_spent_for_spec(n) || p.is_spent_for_spec(n));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun faucet_grant_keeps_spent<T>(
    p: &mut Pool<T>,
    cap: &FaucetCap,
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
    n: u256,
) {
    let old = clone!(p);
    pool::faucet_grant(p, cap, cfg, proof, note, fee_note, eph_x, eph_y, fee_ct, fee_commit, enc_note, enc_fee, clock);
    ensures(!old.is_spent_for_spec(n) || p.is_spent_for_spec(n));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun transfer_keeps_spent<T>(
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
    n: u256,
) {
    ghost::declare_global_mut<SpecTransferAddressExists, bool>();
    ghost::declare_global_mut<SpecTransferAddress, address>();
    let old = clone!(p);
    pool::transfer(
        p, cfg, proof, root, n0, n1, outs, eph_x, eph_y, fee_ct, fee_commit, relayer, relayer_fee, encs,
        clock, ctx,
    );
    ensures(!old.is_spent_for_spec(n) || p.is_spent_for_spec(n));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun transfer2_keeps_spent<T>(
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
    n: u256,
) {
    ghost::declare_global_mut<SpecTransferAddressExists, bool>();
    ghost::declare_global_mut<SpecTransferAddress, address>();
    let old = clone!(p);
    pool::transfer2(
        p, cfg, proof, root, n0, n1, outs, eph_x, eph_y, fee_ct, fee_commit, relayer, relayer_fee, encs,
        now_s, cap_ct, clock, ctx,
    );
    ensures(!old.is_spent_for_spec(n) || p.is_spent_for_spec(n));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun withdraw_keeps_spent<T>(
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
    n: u256,
) {
    ghost::declare_global_mut<SpecTransferAddressExists, bool>();
    ghost::declare_global_mut<SpecTransferAddress, address>();
    let old = clone!(p);
    pool::withdraw(
        p, cfg, proof, root, n0, n1, outs, eph_x, eph_y, fee_ct, fee_commit, amount, recipient, relayer,
        relayer_fee, encs, clock, ctx,
    );
    ensures(!old.is_spent_for_spec(n) || p.is_spent_for_spec(n));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun room_lock_spend_keeps_spent<T, W: drop>(
    p: &mut Pool<T>,
    w: W,
    room: ID,
    root: u256,
    n0: u256,
    n1: u256,
    change: u256,
    fee_note: u256,
    enc_change: vector<u8>,
    enc_fee: vector<u8>,
    n: u256,
) {
    let old = clone!(p);
    pool::room_lock_spend(p, w, room, root, n0, n1, change, fee_note, enc_change, enc_fee);
    ensures(!old.is_spent_for_spec(n) || p.is_spent_for_spec(n));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun room_spend_keeps_spent<T, W: drop>(
    p: &mut Pool<T>,
    w: W,
    root: u256,
    n0: u256,
    n1: u256,
    leaves: vector<u256>,
    encs: vector<vector<u8>>,
    n: u256,
) {
    let old = clone!(p);
    pool::room_spend(p, w, root, n0, n1, leaves, encs);
    ensures(!old.is_spent_for_spec(n) || p.is_spent_for_spec(n));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun room_apply_keeps_spent<T, W: drop>(
    p: &mut Pool<T>,
    w: W,
    root: u256,
    nulls: vector<u256>,
    leaves: vector<u256>,
    encs: vector<vector<u8>>,
    n: u256,
) {
    let old = clone!(p);
    pool::room_apply(p, w, root, nulls, leaves, encs);
    ensures(!old.is_spent_for_spec(n) || p.is_spent_for_spec(n));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun room_insert_keeps_spent<T, W: drop>(
    p: &mut Pool<T>,
    w: W,
    room: ID,
    leaves: vector<u256>,
    encs: vector<vector<u8>>,
    from_reserved: u64,
    n: u256,
) {
    let old = clone!(p);
    pool::room_insert(p, w, room, leaves, encs, from_reserved);
    ensures(!old.is_spent_for_spec(n) || p.is_spent_for_spec(n));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun room_heartbeat_keeps_spent<T, W: drop>(
    p: &mut Pool<T>,
    w: W,
    room: ID,
    leaves: vector<u256>,
    encs: vector<vector<u8>>,
    n: u256,
) {
    let old = clone!(p);
    pool::room_heartbeat(p, w, room, leaves, encs);
    ensures(!old.is_spent_for_spec(n) || p.is_spent_for_spec(n));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun room_reserve_keeps_spent<T, W: drop>(
    p: &mut Pool<T>,
    w: W,
    room: ID,
    pairs: u64,
    n: u256,
) {
    let old = clone!(p);
    pool::room_reserve(p, w, room, pairs);
    ensures(!old.is_spent_for_spec(n) || p.is_spent_for_spec(n));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun room_release_keeps_spent<T, W: drop>(
    p: &mut Pool<T>,
    w: W,
    room: ID,
    pairs: u64,
    n: u256,
) {
    let old = clone!(p);
    pool::room_release(p, w, room, pairs);
    ensures(!old.is_spent_for_spec(n) || p.is_spent_for_spec(n));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun room_pay_relayer_keeps_spent<T, W: drop>(
    p: &mut Pool<T>,
    w: W,
    fee: u64,
    ctx: &mut TxContext,
    n: u256,
) {
    ghost::declare_global_mut<SpecTransferAddressExists, bool>();
    ghost::declare_global_mut<SpecTransferAddress, address>();
    let old = clone!(p);
    pool::room_pay_relayer(p, w, fee, ctx);
    ensures(!old.is_spent_for_spec(n) || p.is_spent_for_spec(n));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun roll_tree_keeps_spent<T>(
    p: &mut Pool<T>,
    n: u256,
) {
    let old = clone!(p);
    pool::roll_tree(p);
    ensures(!old.is_spent_for_spec(n) || p.is_spent_for_spec(n));
}
