/// Reclaim, kind 3 (Z1 freeze §3.6, D21; coordinator ruling Q2): the one entry for offer AND bid locks. It takes the
/// pool and no loan or room, so a losing reclaim names neither and an offer cannot be told from a bid by the call.
module essey_v3::reclaim;

use essey_v3::loan;
use essey_v3::loan_vk;
use essey_v3::rows;
use essey_v3::settle;
use essey_v3_config::domains;
use essey_v3_config::fee_config::{Self, FeeConfig};
use privacy_v3::pool::{Self, Pool};
use sui::clock::Clock;

const E_BAD_PROOF: u64 = 42_010;
const E_FIELD: u64 = 42_018;
const E_LOAN_FEE_CFG: u64 = 42_027;
const E_LOAN_NO_RELAYER: u64 = 42_028;
const E_RELAYER_NOT_SENDER: u64 = 42_029;

/// Returns one lock leaf of `pool`'s tree at `root` to its owner as `refund`, with the fee note and two pads. The
/// proof opens the lock under its private field with the owner key and publishes its nullifier `n_lock`, the one
/// settle, refi settle and sale finish publish, so `pool::room_apply` lets exactly one of them land (PRV-28
/// condition 5). `hCtx` folds `now_s`, which `settle::assert_now` holds to the clock: the circuit charges the bond F
/// when `now_s` is before the lock's `unlock_s` and 0 after (condition 4, `circuits/v3/reclaim/reclaim.circom`).
/// `relayer` and `relayer_fee` are folded too (0339Z 1); a direct call passes @0x0 and 0. The witness is
/// `LoanW3`, so every pool that holds offer or bid locks must `allow_room` it.
public fun reclaim<T>(
    pool: &mut Pool<T>,
    cfg: &FeeConfig<T>,
    proof: vector<u8>,
    root: u256,
    n_lock: u256,
    n_dummy: u256,
    refund: u256,
    fee_note: u256,
    pad0: u256,
    pad1: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    fee_commit: u256,
    now_s: u64,
    relayer: address,
    relayer_fee: u64,
    encs: vector<vector<u8>>,
    clock: &Clock,
    ctx: &mut TxContext,
) {
    reclaim_by!(
        pool, cfg, proof, root, n_lock, n_dummy, refund, fee_note, pad0, pad1, eph_x, eph_y, fee_ct, fee_commit, now_s,
        relayer, relayer_fee, encs, clock, ctx, |publics, proof| loan_vk::verify_reclaim(publics, proof),
    )
}

macro fun reclaim_by<$T>(
    $pool: &mut Pool<$T>,
    $cfg: &FeeConfig<$T>,
    $proof: vector<u8>,
    $root: u256,
    $n_lock: u256,
    $n_dummy: u256,
    $refund: u256,
    $fee_note: u256,
    $pad0: u256,
    $pad1: u256,
    $eph_x: u256,
    $eph_y: u256,
    $fee_ct: u256,
    $fee_commit: u256,
    $now_s: u64,
    $relayer: address,
    $relayer_fee: u64,
    $encs: vector<vector<u8>>,
    $clock: &Clock,
    $ctx: &mut TxContext,
    $verify: |vector<u8>, vector<u8>| -> bool,
) {
    let (pool, cfg, proof, root, n_lock, n_dummy) = ($pool, $cfg, $proof, $root, $n_lock, $n_dummy);
    let (refund, fee_note, pad0, pad1, eph_x, eph_y, fee_ct) = ($refund, $fee_note, $pad0, $pad1, $eph_x, $eph_y, $fee_ct);
    let (fee_commit, now_s, relayer, relayer_fee) = ($fee_commit, $now_s, $relayer, $relayer_fee);
    let (encs, clock, ctx) = ($encs, $clock, $ctx);
    assert!(object::id(cfg) == pool::fee_cfg_id(pool), E_LOAN_FEE_CFG);
    assert!(relayer != @0x0 || relayer_fee == 0, E_LOAN_NO_RELAYER);
    // `pool::room_pay_relayer` pays the sender. A fee may leave only to the relayer the proof binds.
    assert!(relayer_fee == 0 || relayer == ctx.sender(), E_RELAYER_NOT_SENDER);
    settle::assert_now(now_s, clock);
    let q = domains::r();
    let folded = vector[root, n_lock, n_dummy, refund, fee_note, pad0, pad1, eph_x, eph_y, fee_ct];
    assert!(folded.all!(|x| *x < q), E_FIELD);
    let h_ctx = rows::fold_reclaim_ctx(
        fee_config::accept(cfg, fee_commit, clock),
        domains::addr_field(relayer),
        relayer_fee,
        now_s,
        rows::enc_hash(&encs),
    );
    let h_out = rows::fold_reclaim_out(refund, fee_note, pad0, pad1, eph_x, eph_y, fee_ct);
    let publics = rows::public_inputs_bytes(vector[root, n_lock, n_dummy, h_ctx, h_out]);
    assert!($verify(publics, proof), E_BAD_PROOF);
    let leaves = vector[refund, fee_note, pad0, pad1];
    pool::room_apply(pool, loan::witness(), root, vector[n_lock, n_dummy], leaves, encs);
    pool::room_pay_relayer(pool, loan::witness(), relayer_fee, ctx);
}

/// `reclaim` with the Groth16 check replaced by "accept", returning the publics it would have checked. No proof
/// under the Z1 kind-3 key exists before the ceremony; every other line of the entry runs as published.
#[test_only]
public fun reclaim_unverified_for_testing<T>(
    pool: &mut Pool<T>,
    cfg: &FeeConfig<T>,
    proof: vector<u8>,
    root: u256,
    n_lock: u256,
    n_dummy: u256,
    refund: u256,
    fee_note: u256,
    pad0: u256,
    pad1: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    fee_commit: u256,
    now_s: u64,
    relayer: address,
    relayer_fee: u64,
    encs: vector<vector<u8>>,
    clock: &Clock,
    ctx: &mut TxContext,
): vector<u8> {
    let mut seen = vector[];
    reclaim_by!(
        pool, cfg, proof, root, n_lock, n_dummy, refund, fee_note, pad0, pad1, eph_x, eph_y, fee_ct, fee_commit, now_s,
        relayer, relayer_fee, encs, clock, ctx, |publics, _| {
            seen = publics;
            true
        },
    );
    seen
}
