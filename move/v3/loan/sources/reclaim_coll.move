/// ReclaimColl, kind 17: the borrower takes back the collateral of a CANCELLED loan (A §6.5a; Z1 freeze §3.7, D22).
module essey_v3::reclaim_coll;

use essey_v3::loan::{Self, ShieldedLoan};
use essey_v3::reclaim_coll_vk;
use essey_v3::rows;
use essey_v3_config::domains;
use privacy_v3::pool::{Self, Pool};

const E_BAD_PROOF: u64 = 42_010;
const E_FIELD: u64 = 42_018;
const E_WRONG_POOL: u64 = 42_023;

/// Returns the whole locked collateral as the tree leaf `out_note`, with the fee note and two pads, through one
/// `pool::room_apply` under `[n, n_dummy]` at the pool's current root (the proof has no tree path). Authority is the
/// proof: it opens `Collateral.coll_note` with the borrower key. No relayer or relayer fee is an argument, and no
/// sender is read. `hCtx` folds the collateral fee commit the loan stored at open, never the live config (
/// 1408Z 2c), and the hash of `encs` (1d).
public fun reclaim_coll<C, L>(
    l: &mut ShieldedLoan<C, L>,
    pool_c: &mut Pool<C>,
    proof: vector<u8>,
    n: u256,
    n_dummy: u256,
    out_note: u256,
    fee_note: u256,
    pad0: u256,
    pad1: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    encs: vector<vector<u8>>,
) {
    reclaim_coll_by!(
        l, pool_c, proof, n, n_dummy, out_note, fee_note, pad0, pad1, eph_x, eph_y, fee_ct, encs,
        |publics, proof| reclaim_coll_vk::verify(publics, proof),
    )
}

macro fun reclaim_coll_by<$C, $L>(
    $l: &mut ShieldedLoan<$C, $L>,
    $pool_c: &mut Pool<$C>,
    $proof: vector<u8>,
    $n: u256,
    $n_dummy: u256,
    $out_note: u256,
    $fee_note: u256,
    $pad0: u256,
    $pad1: u256,
    $eph_x: u256,
    $eph_y: u256,
    $fee_ct: u256,
    $encs: vector<vector<u8>>,
    $verify: |vector<u8>, vector<u8>| -> bool,
) {
    let (l, pool_c, proof, n, n_dummy, out_note, fee_note) = ($l, $pool_c, $proof, $n, $n_dummy, $out_note, $fee_note);
    let (pad0, pad1, eph_x, eph_y, fee_ct, encs) = ($pad0, $pad1, $eph_x, $eph_y, $fee_ct, $encs);
    l.check_version();
    assert!(object::id(pool_c) == l.pool_c(), E_WRONG_POOL);
    let q = domains::r();
    let folded = vector[n, n_dummy, out_note, fee_note, pad0, pad1, eph_x, eph_y, fee_ct];
    assert!(folded.all!(|x| *x < q), E_FIELD);
    let loan_key = l.loan_key();
    let lock = l.reclaim_collateral();
    let h_out = rows::fold_reclaim_coll_out(out_note, fee_note, pad0, pad1);
    let h_ctx = rows::fold_reclaim_coll_ctx(loan_key, l.coll_fee_commit(), eph_x, eph_y, fee_ct, rows::enc_hash(&encs));
    let publics = rows::public_inputs_bytes(vector[lock, n, n_dummy, loan_key, h_out, h_ctx]);
    assert!($verify(publics, proof), E_BAD_PROOF);
    let root = pool::root(pool_c);
    let leaves = vector[out_note, fee_note, pad0, pad1];
    pool::room_apply(pool_c, loan::witness(), root, vector[n, n_dummy], leaves, encs);
    l.emit_updated();
}

/// `reclaim_coll` with the Groth16 check replaced by "accept", returning the publics it would have checked. No
/// proof under the Z1 kind-17 key exists before the ceremony; every other line of the entry runs as published.
#[test_only]
public fun reclaim_coll_unverified_for_testing<C, L>(
    l: &mut ShieldedLoan<C, L>,
    pool_c: &mut Pool<C>,
    proof: vector<u8>,
    n: u256,
    n_dummy: u256,
    out_note: u256,
    fee_note: u256,
    pad0: u256,
    pad1: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    encs: vector<vector<u8>>,
): vector<u8> {
    let mut seen = vector[];
    reclaim_coll_by!(
        l, pool_c, proof, n, n_dummy, out_note, fee_note, pad0, pad1, eph_x, eph_y, fee_ct, encs, |publics, _| {
            seen = publics;
            true
        },
    );
    seen
}
