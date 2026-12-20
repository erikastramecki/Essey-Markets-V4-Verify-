/// A2 LoanSettle, kind 13 (Z1 freeze §3.1, D17): the borrower settles round 0 on one offer lock it chose from the
/// pool tree (PRV-28 B+C). No relayer is paid and no function reads `ctx.sender()`.
module essey_v3::settle;

use essey_v3::collateral;
use essey_v3::loan::{Self, ShieldedLoan};
use essey_v3::loan_settle_vk;
use essey_v3::request;
use essey_v3::rows;
use essey_v3_config::domains;
use essey_v3_market::market::{Self, Market};
use essey_v3_market::price::Reading;
use privacy_v3::membership::Membership;
use privacy_v3::pool::{Self, Pool};
use sui::bcs;
use sui::clock::Clock;
use sui::hash::blake2b256;

const KIND: u8 = 13;

const E_STATE: u64 = 42_001;
const E_NOT_BORROWER: u64 = 42_003;
const E_NOT_CLOSED: u64 = 42_007;
const E_WINDOW: u64 = 42_008;
const E_BAD_PROOF: u64 = 42_010;
const E_FIELD: u64 = 42_018;
const E_WRONG_POOL: u64 = 42_023;
const E_SETTLE_NOW: u64 = 42_033;
const E_PRICE_WINDOW: u64 = 42_035;
const E_MARKET: u64 = 42_036;
const E_NO_LTV: u64 = 42_037;
const E_NOW_STEP: u64 = 42_047;

/// How many seconds the `now_s` a settle proof was built for may trail the clock.
const SETTLE_NOW_WINDOW_S: u64 = 120;
/// PRV-27 (b): `now_s` is on the SDK's 15 s grid (`packages/sdk-v3/src/v3/time-grid.ts:4`).
const NOW_STEP_S: u64 = 15;

/// The proof opens the request stored at open and a lock leaf of the loan pool's tree at `root` under round 0's
/// field, and publishes that lock's nullifier `n_lock`. `pool::room_apply` puts it in the pool's one nullifier
/// table, so a reclaim of the same lock aborts after this and this aborts after the reclaim (PRV-28
/// condition 5). `hCtx` folds the `fee_commit` and `cfg_version` the loan stored at open and a price digest over
/// `p_claim` at the lower of the stored and the live ltv (PRV-03 B, the rows of `refi::settle_refi`), and that bound
/// is stored, so later Health proofs use the limit this settle proved (`loan::lower_ltv_bps`).
public fun settle<C, L>(
    l: &mut ShieldedLoan<C, L>,
    pool_l: &mut Pool<L>,
    m: &Market<C, L>,
    r: &Reading,
    pass: Membership,
    proof: vector<u8>,
    root: u256,
    n_lock: u256,
    n_dummy: u256,
    terms_commit: u256,
    principal_note: u256,
    fee_note: u256,
    pad0: u256,
    pad1: u256,
    d: vector<u256>,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    p_claim: u64,
    keeper_ct: vector<u8>,
    encs: vector<vector<u8>>,
    now_s: u64,
    memo: vector<u8>,
    clock: &Clock,
) {
    settle_by!(
        l, pool_l, m, r, pass, proof, root, n_lock, n_dummy, terms_commit, principal_note, fee_note, pad0, pad1, d,
        eph_x, eph_y, fee_ct, p_claim, keeper_ct, encs, now_s, memo, clock,
        |publics, proof| loan_settle_vk::verify(publics, proof),
    )
}

macro fun settle_by<$C, $L>(
    $l: &mut ShieldedLoan<$C, $L>,
    $pool_l: &mut Pool<$L>,
    $m: &Market<$C, $L>,
    $r: &Reading,
    $pass: Membership,
    $proof: vector<u8>,
    $root: u256,
    $n_lock: u256,
    $n_dummy: u256,
    $terms_commit: u256,
    $principal_note: u256,
    $fee_note: u256,
    $pad0: u256,
    $pad1: u256,
    $d: vector<u256>,
    $eph_x: u256,
    $eph_y: u256,
    $fee_ct: u256,
    $p_claim: u64,
    $keeper_ct: vector<u8>,
    $encs: vector<vector<u8>>,
    $now_s: u64,
    $memo: vector<u8>,
    $clock: &Clock,
    $verify: |vector<u8>, vector<u8>| -> bool,
) {
    let (l, pool_l, m, r, proof, root, n_lock, n_dummy) = ($l, $pool_l, $m, $r, $proof, $root, $n_lock, $n_dummy);
    let (terms_commit, principal_note, fee_note, pad0, pad1) = ($terms_commit, $principal_note, $fee_note, $pad0, $pad1);
    let (d, eph_x, eph_y, fee_ct, p_claim) = ($d, $eph_x, $eph_y, $fee_ct, $p_claim);
    let (keeper_ct, encs, now_s, memo, clock) = ($keeper_ct, $encs, $now_s, $memo, $clock);
    l.check_version();
    assert!(object::id(pool_l) == l.pool_l(), E_WRONG_POOL);
    assert!(object::id(m) == l.market_id(), E_MARKET);
    assert!(l.state() == loan::state_bidding(), E_STATE);
    assert_window(l, now_s, clock);
    loan::check_memo(&memo);
    m.assert_reading(r);
    assert!(market::open_price_ok(r, p_claim, p_claim), E_PRICE_WINDOW);
    let ltv_bps = l.ltv_bps().min(m.ltv_limit());
    assert!(ltv_bps > 0, E_NO_LTV);
    assert!(d.length() == 4, E_FIELD);
    let q = domains::r();
    let folded = vector[
        root, n_lock, n_dummy, terms_commit, principal_note, fee_note, pad0, pad1, eph_x, eph_y, fee_ct,
    ];
    assert!(folded.all!(|x| *x < q) && d.all!(|x| *x < q), E_FIELD);
    let args = settle_args(
        l.id(), l.pool_l(), l.market_id(), r, &proof, root, n_lock, n_dummy, terms_commit, principal_note,
        fee_note, pad0, pad1, &d, eph_x, eph_y, fee_ct, p_claim, &keeper_ct, &encs, now_s, &memo,
    );
    let tag = request::borrower_pass(l, $pass, b"settle", args);
    assert!(tag == l.borrower_tag(), E_NOT_BORROWER);
    let ext = rows::loan_ext(KIND, l.id(), l.pool_l(), 0, @0x0, &encs, blake2b256(&keeper_ct));
    let (c_dec, l_dec) = m.decimals();
    let price = rows::price_digest(p_claim, r.expo(), c_dec, l_dec, ltv_bps);
    let h_ctx = rows::fold_a2_ctx(
        l.req_commit(), loan::lock_field(l.loan_key(), 0), now_s, l.fee_commit(), l.cfg_version(), ext, price,
    );
    let publics = rows::public_inputs_bytes(vector[
        root,
        n_lock,
        n_dummy,
        h_ctx,
        rows::fold_a2_out(terms_commit, principal_note, fee_note, pad0, pad1),
        rows::fold_a2_del(&d, eph_x, eph_y, fee_ct),
    ]);
    assert!($verify(publics, proof), E_BAD_PROOF);
    l.activate(terms_commit, d, memo);
    l.lower_ltv_bps(ltv_bps);
    let leaves = vector[principal_note, fee_note, pad0, pad1];
    pool::room_apply(pool_l, loan::witness(), root, vector[n_lock, n_dummy], leaves, encs);
    collateral::write_ct(l.coll_mut(), keeper_ct, true);
    l.coll_mut().start_grace(clock.timestamp_ms());
    l.emit_updated();
}

/// Every argument in declaration order, shared objects by id, the pass and the clock left out. The reading is bound
/// by its feed id only (F-B, superseding 0033 Q2): `open_price_ok` checks `p_claim` against the live reading, so
/// a feed refresh between proving and sending no longer moves the binding (41_105).
public fun settle_args(
    loan: ID,
    pool_l: ID,
    market: ID,
    r: &Reading,
    proof: &vector<u8>,
    root: u256,
    n_lock: u256,
    n_dummy: u256,
    terms_commit: u256,
    principal_note: u256,
    fee_note: u256,
    pad0: u256,
    pad1: u256,
    d: &vector<u256>,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    p_claim: u64,
    keeper_ct: &vector<u8>,
    encs: &vector<vector<u8>>,
    now_s: u64,
    memo: &vector<u8>,
): vector<u8> {
    let mut b = loan.to_bytes();
    b.append(pool_l.to_bytes());
    b.append(market.to_bytes());
    b.append(r.feed_id().to_bytes());
    b.append(bcs::to_bytes(proof));
    vector[root, n_lock, n_dummy, terms_commit, principal_note, fee_note, pad0, pad1].do!(|x| {
        b.append(bcs::to_bytes(&x))
    });
    b.append(bcs::to_bytes(d));
    b.append(bcs::to_bytes(&eph_x));
    b.append(bcs::to_bytes(&eph_y));
    b.append(bcs::to_bytes(&fee_ct));
    b.append(bcs::to_bytes(&p_claim));
    b.append(bcs::to_bytes(keeper_ct));
    b.append(bcs::to_bytes(encs));
    b.append(bcs::to_bytes(&now_s));
    b.append(bcs::to_bytes(memo));
    b
}

/// The settle-time window, one rule for `settle` and `refi::settle_refi` (design decision 0150 §0188
/// item 7): the clock is inside `[close_ms, settle_by_ms]`, `now_s` passes `assert_now` and is not before close.
public(package) fun assert_window<C, L>(l: &ShieldedLoan<C, L>, now_s: u64, clock: &Clock) {
    assert_now(now_s, clock);
    let now = clock.timestamp_ms();
    assert!(now >= l.close_ms(), E_NOT_CLOSED);
    assert!(now <= l.settle_by_ms(), E_WINDOW);
    assert!(now_s * 1000 >= l.close_ms(), E_NOT_CLOSED);
}

/// `now_s` is on the `NOW_STEP_S` grid, not ahead of the clock's second and at most `SETTLE_NOW_WINDOW_S` behind it:
/// the time rows of `assert_window`, and all of `reclaim::reclaim`'s (Z1 freeze D21).
public(package) fun assert_now(now_s: u64, clock: &Clock) {
    assert!(now_s % NOW_STEP_S == 0, E_NOW_STEP);
    let clock_s = clock.timestamp_ms() / 1000;
    assert!(now_s <= clock_s && clock_s - now_s <= SETTLE_NOW_WINDOW_S, E_SETTLE_NOW);
}

/// design decision 0065 §3: every built entry that folds clock seconds into a proof shares this window.
public(package) fun now_window_s(): u64 { SETTLE_NOW_WINDOW_S }

public fun kind(): u8 { KIND }

/// `settle` with the Groth16 check replaced by "accept", returning the publics it would have checked. No proof under
/// the Z1 kind-13 key exists before the ceremony; every other line of the entry runs as published.
#[test_only]
public fun settle_unverified_for_testing<C, L>(
    l: &mut ShieldedLoan<C, L>,
    pool_l: &mut Pool<L>,
    m: &Market<C, L>,
    r: &Reading,
    pass: Membership,
    proof: vector<u8>,
    root: u256,
    n_lock: u256,
    n_dummy: u256,
    terms_commit: u256,
    principal_note: u256,
    fee_note: u256,
    pad0: u256,
    pad1: u256,
    d: vector<u256>,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    p_claim: u64,
    keeper_ct: vector<u8>,
    encs: vector<vector<u8>>,
    now_s: u64,
    memo: vector<u8>,
    clock: &Clock,
): vector<u8> {
    let mut seen = vector[];
    settle_by!(
        l, pool_l, m, r, pass, proof, root, n_lock, n_dummy, terms_commit, principal_note, fee_note, pad0, pad1, d,
        eph_x, eph_y, fee_ct, p_claim, keeper_ct, encs, now_s, memo, clock,
        |publics, _| {
            seen = publics;
            true
        },
    );
    seen
}
