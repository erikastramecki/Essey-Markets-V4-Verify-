/// A3 LoanRepay, kind 14: anyone holding the terms opening pays `owed` to the lender (A §6.6, §7.3; Z1 freeze D19).
module essey_v3::repay;

use essey_v3::loan::{Self, ShieldedLoan};
use essey_v3::loan_repay_vk;
use essey_v3::rows;
use essey_v3_config::domains;
use privacy_v3::pool::{Self, Pool};

const KIND: u8 = 14;

const E_STATE: u64 = 42_001;
const E_BAD_PROOF: u64 = 42_010;
const E_FIELD: u64 = 42_018;
const E_WRONG_POOL: u64 = 42_023;
const E_LOAN_NO_RELAYER: u64 = 42_028;
const E_RELAYER_NOT_SENDER: u64 = 42_029;

/// Spends two tree notes into `[lender_note, change, fee_note, pad]` through one `pool::room_apply`. Authority is
/// the proof: it opens the loan's stored `terms_commit`, and `hCtx` folds the `fee_commit` the loan stored at
/// open (1408Z 5a, COLL-RECLAIM-2 2d) and the relayer fee paid out here (1408Z 5b).
public fun repay<C, L>(
    l: &mut ShieldedLoan<C, L>,
    pool_l: &mut Pool<L>,
    proof: vector<u8>,
    root: u256,
    n0: u256,
    n1: u256,
    lender_note: u256,
    change: u256,
    fee_note: u256,
    pad: u256,
    eph_l: vector<u256>,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    relayer: address,
    relayer_fee: u64,
    encs: vector<vector<u8>>,
    ctx: &mut TxContext,
) {
    repay_by!(
        l, pool_l, proof, root, n0, n1, lender_note, change, fee_note, pad, eph_l, eph_x, eph_y, fee_ct, relayer,
        relayer_fee, encs, ctx, |publics, proof| loan_repay_vk::verify(publics, proof),
    )
}

macro fun repay_by<$C, $L>(
    $l: &mut ShieldedLoan<$C, $L>,
    $pool_l: &mut Pool<$L>,
    $proof: vector<u8>,
    $root: u256,
    $n0: u256,
    $n1: u256,
    $lender_note: u256,
    $change: u256,
    $fee_note: u256,
    $pad: u256,
    $eph_l: vector<u256>,
    $eph_x: u256,
    $eph_y: u256,
    $fee_ct: u256,
    $relayer: address,
    $relayer_fee: u64,
    $encs: vector<vector<u8>>,
    $ctx: &mut TxContext,
    $verify: |vector<u8>, vector<u8>| -> bool,
) {
    let (l, pool_l, proof, root, n0, n1) = ($l, $pool_l, $proof, $root, $n0, $n1);
    let (lender_note, change, fee_note, pad, eph_l) = ($lender_note, $change, $fee_note, $pad, $eph_l);
    let (eph_x, eph_y, fee_ct, relayer, relayer_fee, encs, ctx) = ($eph_x, $eph_y, $fee_ct, $relayer, $relayer_fee, $encs, $ctx);
    l.check_version();
    assert!(object::id(pool_l) == l.pool_l(), E_WRONG_POOL);
    let refi = l.state() == loan::state_refi_bidding();
    assert!(l.state() == loan::state_active() || refi, E_STATE);
    assert!(relayer != @0x0 || relayer_fee == 0, E_LOAN_NO_RELAYER);
    // `pool::room_pay_relayer` pays the sender. A fee may leave only to the relayer the proof binds.
    assert!(relayer_fee == 0 || relayer == ctx.sender(), E_RELAYER_NOT_SENDER);
    let r = domains::r();
    assert!(eph_l.length() == 2 && eph_l[0] < r && eph_l[1] < r, E_FIELD);
    assert!(eph_x < r && eph_y < r && fee_ct < r, E_FIELD);
    let ext = rows::loan_ext(KIND, l.id(), l.pool_l(), l.round(), relayer, &encs, vector[]);
    let h_ctx = rows::fold_a3_ctx(
        l.terms_commit(), l.fee_commit(), eph_l[0], eph_l[1], eph_x, eph_y, fee_ct, ext, relayer_fee,
    );
    let publics = rows::public_inputs_bytes(vector[lender_note, change, fee_note, pad, h_ctx, root, n0, n1]);
    assert!($verify(publics, proof), E_BAD_PROOF);
    if (refi) l.cancel_open_round();
    let leaves = vector[lender_note, change, fee_note, pad];
    pool::room_apply(pool_l, loan::witness(), root, vector[n0, n1], leaves, encs);
    pool::room_pay_relayer(pool_l, loan::witness(), relayer_fee, ctx);
    l.set_repaid(eph_l);
    l.emit_updated();
}

public fun kind(): u8 { KIND }

/// `repay` with the Groth16 check replaced by "accept", returning the publics it would have checked. No proof
/// under the Z1 kind-14 key exists before the ceremony; every other line of the entry runs as published.
#[test_only]
public fun repay_unverified_for_testing<C, L>(
    l: &mut ShieldedLoan<C, L>,
    pool_l: &mut Pool<L>,
    proof: vector<u8>,
    root: u256,
    n0: u256,
    n1: u256,
    lender_note: u256,
    change: u256,
    fee_note: u256,
    pad: u256,
    eph_l: vector<u256>,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    relayer: address,
    relayer_fee: u64,
    encs: vector<vector<u8>>,
    ctx: &mut TxContext,
): vector<u8> {
    let mut seen = vector[];
    repay_by!(
        l, pool_l, proof, root, n0, n1, lender_note, change, fee_note, pad, eph_l, eph_x, eph_y, fee_ct, relayer,
        relayer_fee, encs, ctx, |publics, _| {
            seen = publics;
            true
        },
    );
    seen
}
