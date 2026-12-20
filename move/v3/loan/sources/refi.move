/// `open_refi` (A §7.3): the borrower of an ACTIVE loan opens refi round r+1. `settle_refi`, A6 LoanRefiSettle,
/// kind 15 (Z1 freeze §3.2, D18): the borrower settles that round on one offer lock of the pool tree (PRV-28 B+C).
/// No relayer is paid and no function reads `ctx.sender()`.
module essey_v3::refi;

use essey_v3::collateral;
use essey_v3::loan::{Self, ShieldedLoan};
use essey_v3::loan_refi_vk;
use essey_v3::request;
use essey_v3::rows;
use essey_v3::settle;
use essey_v3_config::domains;
use essey_v3_market::market::{Self, Market};
use essey_v3_market::price::Reading;
use privacy_v3::membership::Membership;
use privacy_v3::pool::{Self, Pool};
use sui::bcs;
use sui::clock::Clock;
use sui::hash::blake2b256;

const KIND: u8 = 15;

const E_STATE: u64 = 42_001;
const E_NOT_BORROWER: u64 = 42_003;
const E_WINDOW: u64 = 42_008;
const E_BAD_PROOF: u64 = 42_010;
const E_BAD_SEALED: u64 = 42_014;
const E_FIELD: u64 = 42_018;
const E_WRONG_POOL: u64 = 42_023;
const E_REFI_PRICE_WINDOW: u64 = 42_035;
const E_REFI_MARKET: u64 = 42_036;
const E_REFI_NO_LTV: u64 = 42_037;
const E_REFI_FAULTED: u64 = 42_043;
const E_REFI_OPEN_FAULTED: u64 = 42_044;

/// The pass binds every argument (0033 Q2). No pool pair is reserved: `settle_refi` inserts through
/// `pool::room_apply`, which takes no reservation. `memo` is the round's request memo, held to `loan::check_memo`
/// as `request::new_request`'s is, so the borrower reads its own refi request back from the chain.
public fun open_refi<C, L>(
    l: &mut ShieldedLoan<C, L>,
    pass: Membership,
    req_commit: u256,
    req_sealed: vector<u8>,
    memo: vector<u8>,
    close_ms: u64,
    clock: &Clock,
) {
    l.check_version();
    assert!(!l.coll().faulted(), E_REFI_OPEN_FAULTED);
    let now = clock.timestamp_ms();
    loan::check_close(close_ms, now);
    assert!(req_sealed.length() <= loan::sealed_req_max(), E_BAD_SEALED);
    loan::check_memo(&memo);
    assert!(req_commit < domains::r(), E_FIELD);
    let args = open_refi_args(l.id(), l.pool_l(), req_commit, &req_sealed, &memo, close_ms);
    let tag = request::borrower_pass(l, pass, b"refi", args);
    assert!(tag == l.borrower_tag(), E_NOT_BORROWER);
    l.open_refi_round(req_commit, req_sealed, memo, now, close_ms);
    l.emit_updated();
}

/// 0033 Q2, the rule of `request::new_request`: every argument in declaration order, shared
/// objects by id, the pass, the clock and the context left out, vectors as bcs. The loan pool's id stays in
/// the preimage, as the loan stores it.
public fun open_refi_args(
    loan: ID,
    pool_l: ID,
    req_commit: u256,
    req_sealed: &vector<u8>,
    memo: &vector<u8>,
    close_ms: u64,
): vector<u8> {
    let mut b = loan.to_bytes();
    b.append(pool_l.to_bytes());
    b.append(bcs::to_bytes(&req_commit));
    b.append(bcs::to_bytes(req_sealed));
    b.append(bcs::to_bytes(memo));
    b.append(bcs::to_bytes(&close_ms));
    b
}

/// The lock at `root` pays the old lender `owed_old`, the fee and the rest to the borrower (A §6.7), and its
/// nullifier `n_lock` goes into the loan pool's table with `n_dummy` (PRV-28 condition 5); the loan keeps
/// no pointer to it (condition 6). `hOld` folds the stored `terms_commit`, the locked collateral note and a price
/// digest over `p_claim`, the reading's exponent, the market's decimals and the ltv bound: the lower of the
/// `ltv_bps` the loan stores, lowered to this bound here, and the live one, never 0 (0151 §0189 Q2). `p_claim`
/// is at most 0.5% under min(spot, EMA) of `r` (0033 Q7). The four leaves `[borrower_note, fee_note,
/// payoff_note, pad]` go in through one `pool::room_apply`, `encs` in that order. The heartbeat cover proven
/// against the old debt is cleared and the keeper grace restarts (0151 §0189 Q1; PRV-25 a). The window is
/// `settle::assert_window` (design decision 0150 §0188 item 7).
public fun settle_refi<C, L>(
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
    borrower_note: u256,
    fee_note: u256,
    d: vector<u256>,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    payoff_note: u256,
    pad: u256,
    eph_p: vector<u256>,
    p_claim: u64,
    keeper_ct: vector<u8>,
    encs: vector<vector<u8>>,
    now_s: u64,
    memo: vector<u8>,
    clock: &Clock,
) {
    settle_refi_by!(
        l, pool_l, m, r, pass, proof, root, n_lock, n_dummy, terms_commit, borrower_note, fee_note, d, eph_x, eph_y,
        fee_ct, payoff_note, pad, eph_p, p_claim, keeper_ct, encs, now_s, memo, clock,
        |publics, proof| loan_refi_vk::verify(publics, proof),
    )
}

macro fun settle_refi_by<$C, $L>(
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
    $borrower_note: u256,
    $fee_note: u256,
    $d: vector<u256>,
    $eph_x: u256,
    $eph_y: u256,
    $fee_ct: u256,
    $payoff_note: u256,
    $pad: u256,
    $eph_p: vector<u256>,
    $p_claim: u64,
    $keeper_ct: vector<u8>,
    $encs: vector<vector<u8>>,
    $now_s: u64,
    $memo: vector<u8>,
    $clock: &Clock,
    $verify: |vector<u8>, vector<u8>| -> bool,
) {
    let (l, pool_l, m, r, proof, root, n_lock, n_dummy) = ($l, $pool_l, $m, $r, $proof, $root, $n_lock, $n_dummy);
    let (terms_commit, borrower_note, fee_note, d) = ($terms_commit, $borrower_note, $fee_note, $d);
    let (eph_x, eph_y, fee_ct, payoff_note, pad, eph_p) = ($eph_x, $eph_y, $fee_ct, $payoff_note, $pad, $eph_p);
    let (p_claim, keeper_ct, encs, now_s, memo, clock) = ($p_claim, $keeper_ct, $encs, $now_s, $memo, $clock);
    l.check_version();
    assert!(object::id(pool_l) == l.pool_l(), E_WRONG_POOL);
    assert!(object::id(m) == l.market_id(), E_REFI_MARKET);
    assert!(l.state() == loan::state_refi_bidding(), E_STATE);
    assert!(!l.coll().faulted(), E_REFI_FAULTED);
    settle::assert_window(l, now_s, clock);
    m.assert_reading(r);
    assert!(market::open_price_ok(r, p_claim, p_claim), E_REFI_PRICE_WINDOW);
    let ltv_bps = l.ltv_bps().min(m.ltv_limit());
    assert!(ltv_bps > 0, E_REFI_NO_LTV);
    loan::check_memo(&memo);
    assert!(d.length() == 4 && eph_p.length() == 2, E_FIELD);
    let q = domains::r();
    let folded = vector[
        root, n_lock, n_dummy, terms_commit, borrower_note, fee_note, eph_x, eph_y, fee_ct, payoff_note, pad,
    ];
    assert!(folded.all!(|x| *x < q) && d.all!(|x| *x < q) && eph_p.all!(|x| *x < q), E_FIELD);
    let args = settle_refi_args(
        l.id(), l.pool_l(), l.market_id(), r, &proof, root, n_lock, n_dummy, terms_commit, borrower_note, fee_note,
        &d, eph_x, eph_y, fee_ct, payoff_note, pad, &eph_p, p_claim, &keeper_ct, &encs, now_s, &memo,
    );
    let tag = request::borrower_pass(l, $pass, b"settle_refi", args);
    assert!(tag == l.borrower_tag(), E_NOT_BORROWER);
    let ext = rows::loan_ext(KIND, l.id(), l.pool_l(), l.round(), @0x0, &encs, blake2b256(&keeper_ct));
    let h_ctx = rows::fold_a6_ctx(
        l.req_commit(), loan::lock_field(l.loan_key(), l.round()), now_s, l.fee_commit(), l.cfg_version(), ext,
    );
    let (c_dec, l_dec) = m.decimals();
    let price = rows::price_digest(p_claim, r.expo(), c_dec, l_dec, ltv_bps);
    let coll_note = l.coll_mut().coll_note();
    let publics = rows::public_inputs_bytes(vector[
        root,
        n_lock,
        n_dummy,
        h_ctx,
        rows::fold_a6_out(terms_commit, borrower_note, fee_note, payoff_note, pad),
        rows::fold_a6_del(&d, eph_x, eph_y, fee_ct, &eph_p),
        rows::fold_a6_old(l.terms_commit(), coll_note, price),
    ]);
    assert!($verify(publics, proof), E_BAD_PROOF);
    l.activate(terms_commit, d, memo);
    l.lower_ltv_bps(ltv_bps);
    l.push_payoff_eph(eph_p);
    let leaves = vector[borrower_note, fee_note, payoff_note, pad];
    pool::room_apply(pool_l, loan::witness(), root, vector[n_lock, n_dummy], leaves, encs);
    collateral::write_ct(l.coll_mut(), keeper_ct, true);
    l.coll_mut().start_grace(clock.timestamp_ms());
    l.emit_updated();
}

/// `settle::settle_args`' rule: every argument in declaration order, the market by id as the loan and the pool, the
/// reading by its feed id only (F-B), and only the pass and the clock left out.
public fun settle_refi_args(
    loan: ID,
    pool_l: ID,
    market: ID,
    r: &Reading,
    proof: &vector<u8>,
    root: u256,
    n_lock: u256,
    n_dummy: u256,
    terms_commit: u256,
    borrower_note: u256,
    fee_note: u256,
    d: &vector<u256>,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    payoff_note: u256,
    pad: u256,
    eph_p: &vector<u256>,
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
    vector[root, n_lock, n_dummy, terms_commit, borrower_note, fee_note].do!(|x| b.append(bcs::to_bytes(&x)));
    b.append(bcs::to_bytes(d));
    vector[eph_x, eph_y, fee_ct, payoff_note, pad].do!(|x| b.append(bcs::to_bytes(&x)));
    b.append(bcs::to_bytes(eph_p));
    b.append(bcs::to_bytes(&p_claim));
    b.append(bcs::to_bytes(keeper_ct));
    b.append(bcs::to_bytes(encs));
    b.append(bcs::to_bytes(&now_s));
    b.append(bcs::to_bytes(memo));
    b
}

public fun kind(): u8 { KIND }

/// The borrower's pass at any time, or anyone with no pass once the settle window has passed, the
/// rule of `request::cancel`. `loan::cancel_open_round` refuses every state but REFI_BIDDING; terms,
/// collateral and keeper ciphertext stay as stored.
public fun cancel_refi<C, L>(l: &mut ShieldedLoan<C, L>, pass: Option<Membership>, clock: &Clock) {
    l.check_version();
    if (pass.is_some()) {
        let args = cancel_refi_args(l.id(), l.pool_l());
        let tag = request::borrower_pass(l, pass.destroy_some(), b"cancel_refi", args);
        assert!(tag == l.borrower_tag(), E_NOT_BORROWER);
    } else {
        pass.destroy_none();
        assert!(clock.timestamp_ms() > l.settle_by_ms(), E_WINDOW);
    };
    l.cancel_open_round();
    l.set_state(loan::state_active());
    l.emit_updated();
}

/// 0033 Q2: the loan and the pool by id; the pass and the clock are left out.
public fun cancel_refi_args(loan: ID, pool_l: ID): vector<u8> {
    let mut b = loan.to_bytes();
    b.append(pool_l.to_bytes());
    b
}

/// `settle_refi` with the Groth16 check replaced by "accept", returning the publics it would have checked. No
/// proof under the Z1 kind-15 key exists before the ceremony; every other line of the entry runs as published.
#[test_only]
public fun settle_refi_unverified_for_testing<C, L>(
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
    borrower_note: u256,
    fee_note: u256,
    d: vector<u256>,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    payoff_note: u256,
    pad: u256,
    eph_p: vector<u256>,
    p_claim: u64,
    keeper_ct: vector<u8>,
    encs: vector<vector<u8>>,
    now_s: u64,
    memo: vector<u8>,
    clock: &Clock,
): vector<u8> {
    let mut seen = vector[];
    settle_refi_by!(
        l, pool_l, m, r, pass, proof, root, n_lock, n_dummy, terms_commit, borrower_note, fee_note, d, eph_x, eph_y,
        fee_ct, payoff_note, pad, eph_p, p_claim, keeper_ct, encs, now_s, memo, clock,
        |publics, _| {
            seen = publics;
            true
        },
    );
    seen
}
