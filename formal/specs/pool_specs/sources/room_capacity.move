/// L1.23 and L1.24: the capacity check each room entry passes before it inserts, and the bound
/// `next_index + 2·reserved_pairs <= 2^20` it leaves. Each `ensures` holds whenever the entry returns (`ignore_abort`),
/// so a clause over the old state reads "the entry aborts unless it holds". `next` and `r` are read before the call.
module essey_v4_pool_specs::room_capacity;

use essey_v3_config::fee_config::FeeConfig;
use essey_v4_pool::pool::{Self, Pool, FaucetCap};
use sui::clock::Clock;
use sui::coin::Coin;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

const CAP_LEAVES: u64 = 1048576;
const HEARTBEAT_RESERVE: u64 = 64;

#[mode(spec), ext(spec_only)]
fun leaves_after<T>(p: &Pool<T>): std::integer::Integer {
    p.next_index().to_int().add(2u64.to_int().mul(p.reserved_pairs().to_int()))
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun room_lock_spend_cap<T, W: drop>(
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
) {
    let next = p.next_index();
    let r = p.reserved_pairs();
    pool::room_lock_spend(p, w, room, root, n0, n1, change, fee_note, enc_change, enc_fee);
    ensures(
        next.to_int().add(2u64.to_int().mul(r.to_int().add(1u64.to_int()))).add(2u64.to_int())
            .add(HEARTBEAT_RESERVE.to_int()).lte(CAP_LEAVES.to_int()),
    );
    ensures(leaves_after(p).lte(CAP_LEAVES.to_int()));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun room_spend_cap<T, W: drop>(
    p: &mut Pool<T>,
    w: W,
    root: u256,
    n0: u256,
    n1: u256,
    leaves: vector<u256>,
    encs: vector<vector<u8>>,
) {
    let next = p.next_index();
    let r = p.reserved_pairs();
    let pairs = leaves.length() / 2;
    pool::room_spend(p, w, root, n0, n1, leaves, encs);
    ensures(
        next.to_int().add(2u64.to_int().mul(r.to_int())).add(2u64.to_int().mul(pairs.to_int()))
            .lte(CAP_LEAVES.to_int()),
    );
    ensures(leaves_after(p).lte(CAP_LEAVES.to_int()));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun room_apply_cap<T, W: drop>(
    p: &mut Pool<T>,
    w: W,
    root: u256,
    nulls: vector<u256>,
    leaves: vector<u256>,
    encs: vector<vector<u8>>,
) {
    let next = p.next_index();
    let r = p.reserved_pairs();
    pool::room_apply(p, w, root, nulls, leaves, encs);
    ensures(
        next.to_int().add(2u64.to_int().mul(r.to_int())).add(4u64.to_int()).lte(CAP_LEAVES.to_int()),
    );
    ensures(leaves_after(p).lte(CAP_LEAVES.to_int()));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun room_insert_cap<T, W: drop>(
    p: &mut Pool<T>,
    w: W,
    room: ID,
    leaves: vector<u256>,
    encs: vector<vector<u8>>,
    from_reserved: u64,
) {
    let next = p.next_index();
    let r = p.reserved_pairs();
    let pairs = leaves.length() / 2;
    pool::room_insert(p, w, room, leaves, encs, from_reserved);
    ensures(from_reserved <= r);
    ensures(
        next.to_int().add(2u64.to_int().mul(r.to_int().sub(from_reserved.to_int())))
            .add(2u64.to_int().mul(pairs.to_int())).lte(CAP_LEAVES.to_int()),
    );
    ensures(leaves_after(p).lte(CAP_LEAVES.to_int()));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun room_heartbeat_cap<T, W: drop>(
    p: &mut Pool<T>,
    w: W,
    room: ID,
    leaves: vector<u256>,
    encs: vector<vector<u8>>,
) {
    let next = p.next_index();
    let r = p.reserved_pairs();
    pool::room_heartbeat(p, w, room, leaves, encs);
    ensures(
        next.to_int().add(2u64.to_int().mul(r.to_int())).add(2u64.to_int()).lte(CAP_LEAVES.to_int()),
    );
    ensures(leaves_after(p).lte(CAP_LEAVES.to_int()));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun room_reserve_cap<T, W: drop>(p: &mut Pool<T>, w: W, room: ID, pairs: u64) {
    let next = p.next_index();
    let r = p.reserved_pairs();
    pool::room_reserve(p, w, room, pairs);
    ensures(
        next.to_int().add(2u64.to_int().mul(r.to_int().add(pairs.to_int())))
            .add(HEARTBEAT_RESERVE.to_int()).lte(CAP_LEAVES.to_int()),
    );
    ensures(leaves_after(p).lte(CAP_LEAVES.to_int()));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun deposit_cap<T>(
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
) {
    pool::deposit(
        p, cfg, coin, proof, note, fee_note, eph_x, eph_y, fee_ct, fee_commit, enc_note, enc_fee, clock, ctx,
    );
    ensures(leaves_after(p).lte(CAP_LEAVES.to_int()));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun faucet_grant_cap<T>(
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
) {
    pool::faucet_grant(
        p, cap, cfg, proof, note, fee_note, eph_x, eph_y, fee_ct, fee_commit, enc_note, enc_fee, clock,
    );
    ensures(leaves_after(p).lte(CAP_LEAVES.to_int()));
}
