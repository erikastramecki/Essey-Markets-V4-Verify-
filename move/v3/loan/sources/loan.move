/// One loan object for the whole life (E-4). This module holds the types, the state table and the
/// hooks the entry modules and B's liquidation call. No function here reads `ctx.sender()`.
module essey_v3::loan;

use essey_v3::collateral::{Self, Collateral};
use essey_v3_config::domains;
use essey_v3_config::keys::{Self, KeyRegistry};
use essey_v3_market::market::{Self, MarketAdminCap};
use sui::address;
use sui::bcs;
use sui::clock::Clock;
use sui::event;
use sui::hash::blake2b256;
use sui::poseidon::poseidon_bn254;
use sui::table::{Self, Table};

const VERSION: u16 = 2;

const DRAFT: u8 = 0;
const BIDDING: u8 = 1;
const ACTIVE: u8 = 2;
const REPAID: u8 = 3;
const LIQUIDATED: u8 = 4;
const DEFAULTED: u8 = 5;
const CLOSED: u8 = 6;
const CANCELLED: u8 = 7;
const REFI_BIDDING: u8 = 8;

const ROUND_OPEN: u8 = 0;
const ROUND_SETTLED: u8 = 1;
const ROUND_CANCELLED: u8 = 2;

/// PRV-27 (b): `deployments/essey-v3.testnet.json` `closeStepMs`. A close is on this grid and its window is one of
/// `WINDOW_STEPS` steps after the clock rounded up to the grid (`DECISION-C3-S3-GRID.md` option B).
const CLOSE_STEP_MS: u64 = 300_000;
const WINDOW_STEPS: vector<u64> = vector[1, 6, 24, 72];
const SETTLE_WINDOW_MS: u64 = 86_400_000;
/// A1 and reply A3 item 3: from the moment round 0 opened, on the on-chain clock.
const STUCK_ROUND_CANCEL_MS: u64 = 86_400_000;
const MAX_TERM_MS: u64 = 90 * 86_400_000;
const SEALED_REQ_MAX: u64 = 1024;
/// PRV-36 (c): nonce 24 ‖ XChaCha20-Poly1305 of 344 bytes ‖ tag 16 (`R1-LANE-P-INTERFACE.md`, MEMO_LEN).
const MEMO_LEN: u64 = 384;

const E_STATE: u64 = 42_001;
const E_WINDOW: u64 = 42_008;
const E_ROUND_OPEN: u64 = 42_012;
const E_NO_COLLATERAL: u64 = 42_016;
const E_VERSION: u64 = 42_020;
const E_ALREADY_MIGRATED: u64 = 42_042;
const E_ROUND_NOT_OPEN: u64 = 42_022;
const E_COMMIT_MISMATCH: u64 = 42_025;
const E_COLL_LOCKED: u64 = 42_031;
const E_KEEPER_BPS: u64 = 42_032;
/// 0012 A4: the hard ceiling on a stored keeper rate.
const MAX_KEEPER_BPS: u64 = 9_000;
const E_MEMO_LEN: u64 = 42_045;
const E_CLOSE_GRID: u64 = 42_046;

/// Pool room witness, key-registry witness and B's hook witness. Packed only here, and handed
/// out only through `witness`, which is `public(package)`.
public struct LoanW3 has drop {}

public struct Round has store {
    req_commit: u256,
    req_sealed: vector<u8>,
    req_memo: vector<u8>,
    opened_ms: u64,
    close_ms: u64,
    settle_by_ms: u64,
    status: u8,
    settle_memo: vector<u8>,
}

public struct Delivery has store, drop { ex: u256, ey: u256, ct1: u256, ct2: u256 }

public struct ShieldedLoan<phantom C, phantom L> has key {
    id: UID,
    version: u16,
    loan_key: u256,
    state: u8,
    market_id: ID,
    pool_l: ID,
    pool_c: ID,
    fee_commit: u256,
    cfg_version: u64,
    coll_fee_commit: u256,
    coll_cfg_version: u64,
    ltv_bps: u64,
    liq_bps: u64,
    bonus_bps: u64,
    keeper_liq_bps: u64,
    keeper_default_bps: u64,
    borrower_tag: u256,
    nonce: u64,
    round: u64,
    rounds: Table<u64, Round>,
    terms_commit: u256,
    collateral_commit: u256,
    delivery: Option<Delivery>,
    repay_eph: Option<vector<u256>>,
    payoff_eph: vector<vector<u256>>,
    coll: Collateral,
}

public struct LoanUpdated has copy, drop { id: ID }

/// DRAFT with round 0 OPEN, by value (E-18). The key is registered against this loan's own
/// `UID` here, so no `ShieldedLoan` exists with an unregistered `loan_key` (MED-1).
/// `fee_commit` and `cfg_version` are the loan pool's fee config at open, `coll_fee_commit` and
/// `coll_cfg_version` the collateral pool's; nothing writes them again (B7, 1408Z 2c).
/// The five rates are the market's `Params` at open (file U F7); only `lower_ltv_bps` writes one.
public(package) fun new<C, L>(
    reg: &mut KeyRegistry,
    loan_key: u256,
    market_id: ID,
    pool_l: ID,
    pool_c: ID,
    fee_commit: u256,
    cfg_version: u64,
    coll_fee_commit: u256,
    coll_cfg_version: u64,
    ltv_bps: u64,
    liq_bps: u64,
    bonus_bps: u64,
    keeper_liq_bps: u64,
    keeper_default_bps: u64,
    borrower_tag: u256,
    req_commit: u256,
    req_sealed: vector<u8>,
    req_memo: vector<u8>,
    opened_ms: u64,
    close_ms: u64,
    collateral_commit: u256,
    ctx: &mut TxContext,
): ShieldedLoan<C, L> {
    assert!(keeper_liq_bps <= MAX_KEEPER_BPS && keeper_default_bps <= MAX_KEEPER_BPS, E_KEEPER_BPS);
    let id = object::new(ctx);
    keys::register_loan(reg, loan_key, &id, LoanW3 {});
    let mut rounds = table::new(ctx);
    rounds.add(0, new_round(req_commit, req_sealed, req_memo, opened_ms, close_ms));
    ShieldedLoan {
        id,
        version: VERSION,
        loan_key,
        state: DRAFT,
        market_id,
        pool_l,
        pool_c,
        fee_commit,
        cfg_version,
        coll_fee_commit,
        coll_cfg_version,
        ltv_bps,
        liq_bps,
        bonus_bps,
        keeper_liq_bps,
        keeper_default_bps,
        borrower_tag,
        nonce: 0,
        round: 0,
        rounds,
        terms_commit: 0,
        collateral_commit,
        delivery: option::none(),
        repay_eph: option::none(),
        payoff_eph: vector[],
        coll: collateral::new(loan_key, pool_c),
    }
}

/// E-18: a request is never shared without its collateral.
public(package) fun share<C, L>(l: ShieldedLoan<C, L>) {
    assert!(l.coll.is_locked(), E_NO_COLLATERAL);
    transfer::share_object(l)
}

public(package) fun check_version<C, L>(l: &ShieldedLoan<C, L>) {
    assert!(l.version == VERSION, E_VERSION);
}

public(package) fun emit_updated<C, L>(l: &ShieldedLoan<C, L>) {
    event::emit(LoanUpdated { id: l.id.to_inner() });
}

public(package) fun witness(): LoanW3 { LoanW3 {} }

public(package) fun set_state<C, L>(l: &mut ShieldedLoan<C, L>, s: u8) {
    assert!(legal(l.state, s), E_STATE);
    // file U B1: no path reaches CLOSED while the collateral is locked.
    assert!(!(s == CLOSED && l.coll.is_locked()), E_COLL_LOCKED);
    // B.5: a bidding state is left only once its round is resolved.
    let bidding = l.state == BIDDING || l.state == REFI_BIDDING;
    assert!(!bidding || l.rounds[l.round].status != ROUND_OPEN, E_ROUND_OPEN);
    l.state = s;
}

/// `new_request` learns the tag only when it consumes the pass against the stored open action.
public(package) fun set_borrower_tag<C, L>(l: &mut ShieldedLoan<C, L>, tag: u256) {
    assert!(l.state == DRAFT, E_STATE);
    l.borrower_tag = tag;
}

/// DRAFT or BIDDING to CANCELLED with round 0 CANCELLED in the same call. `set_state` refuses every
/// other source state, which reverts the round write.
public(package) fun cancel_bidding<C, L>(l: &mut ShieldedLoan<C, L>) {
    resolve_round(l, ROUND_CANCELLED);
    set_state(l, CANCELLED);
}

/// Round 0, once it has been open `STUCK_ROUND_CANCEL_MS`; `set_state` refuses a refi round. The
/// caller authenticates the borrower (A1).
public(package) fun cancel_stuck_round<C, L>(l: &mut ShieldedLoan<C, L>, clock: &Clock) {
    assert!(clock.timestamp_ms() >= l.rounds[0].opened_ms + STUCK_ROUND_CANCEL_MS, E_WINDOW);
    cancel_bidding(l);
}

/// The only way to an unlocked `Collateral`: the note must be the one the request committed to.
public(package) fun lock_collateral<C, L>(
    l: &mut ShieldedLoan<C, L>,
    note_commit: u256,
    keeper_ct: vector<u8>,
) {
    assert!(note_commit == l.collateral_commit, E_COMMIT_MISMATCH);
    l.coll.lock(note_commit, keeper_ct);
}

/// The collateral reclaim's state step (A3 1b, 1f; reply 2 1c). Returns the lock the proof
/// must open. `unlock` is the once-only guard on the loan; the collateral nullifier also goes into the
/// pool's table (`reclaim_coll.move`). The loan stays CANCELLED.
public(package) fun reclaim_collateral<C, L>(l: &mut ShieldedLoan<C, L>): u256 {
    assert!(l.state == CANCELLED, E_STATE);
    l.coll.unlock()
}

public(package) fun coll_mut<C, L>(l: &mut ShieldedLoan<C, L>): &mut Collateral {
    assert!(l.coll.is_locked(), E_NO_COLLATERAL);
    &mut l.coll
}

public(package) fun coll<C, L>(l: &ShieldedLoan<C, L>): &Collateral { &l.coll }

/// Round 0 as stored: `bcs(req_commit) ‖ blake2b256(req_sealed) ‖ bcs(close_ms) ‖ market_id ‖
/// bcs(collateral_commit) ‖ req_memo`.
public(package) fun open_args<C, L>(l: &ShieldedLoan<C, L>): vector<u8> {
    let round = &l.rounds[0];
    let mut b = bcs::to_bytes(&round.req_commit);
    b.append(blake2b256(&round.req_sealed));
    b.append(bcs::to_bytes(&round.close_ms));
    b.append(l.market_id.to_bytes());
    b.append(bcs::to_bytes(&l.collateral_commit));
    b.append(round.req_memo);
    b
}

/// PRV-27 (b): `close_ms` is on the step grid, `WINDOW_STEPS` steps after `now` rounded up to it.
public(package) fun check_close(close_ms: u64, now: u64) {
    let start = now.div_ceil(CLOSE_STEP_MS) * CLOSE_STEP_MS;
    let windows = WINDOW_STEPS;
    let on_grid = close_ms % CLOSE_STEP_MS == 0 && close_ms > start;
    assert!(on_grid && windows.contains(&((close_ms - start) / CLOSE_STEP_MS)), E_CLOSE_GRID);
}

public(package) fun check_memo(memo: &vector<u8>) {
    assert!(memo.length() == MEMO_LEN, E_MEMO_LEN);
}

/// E-30. The open refi round becomes CANCELLED. The caller then sets the terminal state.
public(package) fun cancel_open_round<C, L>(l: &mut ShieldedLoan<C, L>) {
    assert!(l.state == REFI_BIDDING, E_STATE);
    assert!(l.rounds[l.round].status == ROUND_OPEN, E_ROUND_NOT_OPEN);
    resolve_round(l, ROUND_CANCELLED);
}

/// ACTIVE to REFI_BIDDING with round r+1 OPEN, its request memo stored as round 0's is; `set_state` refuses every
/// other source state.
public(package) fun open_refi_round<C, L>(
    l: &mut ShieldedLoan<C, L>,
    req_commit: u256,
    req_sealed: vector<u8>,
    req_memo: vector<u8>,
    opened_ms: u64,
    close_ms: u64,
) {
    set_state(l, REFI_BIDDING);
    l.round = l.round + 1;
    l.rounds.add(l.round, new_round(req_commit, req_sealed, req_memo, opened_ms, close_ms));
}

/// A §3 `req_sealed` Seal key id: `blake2b256(b"ess3/req" ‖ bcs(loan_key) ‖ b"req")` (A-SPEC "Seal plaintexts").
public(package) fun request_key_id(loan_key: u256): vector<u8> {
    let mut b = b"ess3/req";
    b.append(bcs::to_bytes(&loan_key));
    b.append(b"req");
    blake2b256(&b)
}

/// BIDDING or REFI_BIDDING to ACTIVE under `terms_commit` (A §7.3 settle, settle_refi): the round
/// SETTLED and the delivery `[Ex, Ey, ct1, ct2]` stored. Nothing names the lock the settle spent: its
/// nullifier lives only in the pool's table (PRV-28 condition 6).
public(package) fun activate<C, L>(
    l: &mut ShieldedLoan<C, L>,
    terms_commit: u256,
    d: vector<u256>,
    memo: vector<u8>,
) {
    let round = l.round;
    l.rounds[round].settle_memo = memo;
    resolve_round(l, ROUND_SETTLED);
    set_state(l, ACTIVE);
    l.terms_commit = terms_commit;
    l.delivery = option::some(Delivery { ex: d[0], ey: d[1], ct1: d[2], ct2: d[3] });
}

/// ACTIVE or REFI_BIDDING to REPAID, storing the lender's ECDH point `[eLx, eLy]` (A §6.6).
public(package) fun set_repaid<C, L>(l: &mut ShieldedLoan<C, L>, eph_l: vector<u256>) {
    set_state(l, REPAID);
    l.coll.clear_cover();
    l.repay_eph = option::some(eph_l);
}

public(package) fun next_action<C, L>(
    l: &mut ShieldedLoan<C, L>,
    kind: vector<u8>,
    args: vector<u8>,
): u256 {
    let h = action_hash(l.loan_key, l.nonce, kind, args);
    l.nonce = l.nonce + 1;
    h
}

/// E-38: `blake2b256("ess3/act/" ‖ kind ‖ "/" ‖ bcs(key) ‖ bcs(nonce) ‖ args) mod R`.
public(package) fun action_hash(loan_key: u256, nonce: u64, kind: vector<u8>, args: vector<u8>): u256 {
    let mut b = b"ess3/act/";
    b.append(kind);
    b.append(b"/");
    b.append(bcs::to_bytes(&loan_key));
    b.append(bcs::to_bytes(&nonce));
    b.append(args);
    address::from_bytes(blake2b256(&b)).to_u256() % domains::r()
}

public fun id_of_key(k: u256): ID { keys::id_of_key(k) }

public fun lock_field(loan_key: u256, round: u64): u256 {
    poseidon_bn254(&vector[domains::dom_round(), loan_key, round as u256])
}

public fun terms_commit<C, L>(l: &ShieldedLoan<C, L>): u256 { l.terms_commit }

public fun market_id<C, L>(l: &ShieldedLoan<C, L>): ID { l.market_id }

public fun loan_key<C, L>(l: &ShieldedLoan<C, L>): u256 { l.loan_key }

public fun state<C, L>(l: &ShieldedLoan<C, L>): u8 { l.state }

/// The current round: 0, or the refi round `open_refi` opened last.
public(package) fun round<C, L>(l: &ShieldedLoan<C, L>): u64 { l.round }

public fun req_commit<C, L>(l: &ShieldedLoan<C, L>): u256 { l.rounds[l.round].req_commit }

public(package) fun id<C, L>(l: &ShieldedLoan<C, L>): ID { l.id.to_inner() }

public(package) fun pool_l<C, L>(l: &ShieldedLoan<C, L>): ID { l.pool_l }

public(package) fun pool_c<C, L>(l: &ShieldedLoan<C, L>): ID { l.pool_c }

/// What settle, repay and every later fee-charging step of this loan fold, never the live config.
public(package) fun fee_commit<C, L>(l: &ShieldedLoan<C, L>): u256 { l.fee_commit }

public(package) fun cfg_version<C, L>(l: &ShieldedLoan<C, L>): u64 { l.cfg_version }

/// The collateral coin's side of the same snapshot: Health, liquidation and ReclaimColl fold these.
public(package) fun coll_fee_commit<C, L>(l: &ShieldedLoan<C, L>): u256 { l.coll_fee_commit }

public(package) fun coll_cfg_version<C, L>(l: &ShieldedLoan<C, L>): u64 { l.coll_cfg_version }

/// What Health folds, never the live market (F7): the rates at open, `ltv_bps` as a refi lowered it.
public(package) fun ltv_bps<C, L>(l: &ShieldedLoan<C, L>): u64 { l.ltv_bps }

public(package) fun liq_bps<C, L>(l: &ShieldedLoan<C, L>): u64 { l.liq_bps }

public(package) fun bonus_bps<C, L>(l: &ShieldedLoan<C, L>): u64 { l.bonus_bps }

/// The stored keeper rate of `mode`, by the mapping of `market::keeper_bps` (`market.move:203-207`).
public(package) fun keeper_bps<C, L>(l: &ShieldedLoan<C, L>, mode: u8): u64 {
    if (mode == market::mode_liquidate() || mode == market::mode_fault()) l.keeper_liq_bps
    else if (mode == market::mode_default()) l.keeper_default_bps
    else 0
}

public(package) fun borrower_tag<C, L>(l: &ShieldedLoan<C, L>): u256 { l.borrower_tag }

public(package) fun close_ms<C, L>(l: &ShieldedLoan<C, L>): u64 { l.rounds[l.round].close_ms }

public(package) fun settle_by_ms<C, L>(l: &ShieldedLoan<C, L>): u64 { l.rounds[l.round].settle_by_ms }

public(package) fun sealed_req_max(): u64 { SEALED_REQ_MAX }

public(package) fun state_draft(): u8 { DRAFT }
public(package) fun state_bidding(): u8 { BIDDING }
public(package) fun state_active(): u8 { ACTIVE }
public(package) fun state_repaid(): u8 { REPAID }
public(package) fun state_liquidated(): u8 { LIQUIDATED }
public(package) fun state_defaulted(): u8 { DEFAULTED }
public(package) fun state_closed(): u8 { CLOSED }
public(package) fun state_cancelled(): u8 { CANCELLED }
public(package) fun state_refi_bidding(): u8 { REFI_BIDDING }

fun new_round(
    req_commit: u256,
    req_sealed: vector<u8>,
    req_memo: vector<u8>,
    opened_ms: u64,
    close_ms: u64,
): Round {
    Round {
        req_commit,
        req_sealed,
        req_memo,
        opened_ms,
        close_ms,
        settle_by_ms: close_ms + SETTLE_WINDOW_MS,
        status: ROUND_OPEN,
        settle_memo: vector[],
    }
}

/// PRV-27 (c): a round that leaves OPEN keeps no times.
fun resolve_round<C, L>(l: &mut ShieldedLoan<C, L>, status: u8) {
    let r = &mut l.rounds[l.round];
    r.status = status;
    r.opened_ms = 0;
    r.close_ms = 0;
    r.settle_by_ms = 0;
}

fun legal(from: u8, to: u8): bool {
    if (from == DRAFT) return to == BIDDING || to == CANCELLED;
    if (from == BIDDING) return to == ACTIVE || to == CANCELLED;
    if (from == ACTIVE) return to == REFI_BIDDING || ends_active(to);
    if (from == REFI_BIDDING) return to == ACTIVE || ends_active(to);
    if (from == REPAID || from == CANCELLED) return to == CLOSED;
    false
}

fun ends_active(to: u8): bool { to == REPAID || to == LIQUIDATED || to == DEFAULTED }

/// Row 3zs (design decision 0280 Q48): moves a loan an earlier package version made onto this one, so that
/// version's `check_version` refuses it from here on. A loan already at `VERSION` aborts 42_042 (design decision 0281 Q56).
public fun migrate<C, L>(l: &mut ShieldedLoan<C, L>, _: &MarketAdminCap) {
    assert!(l.version < VERSION, E_ALREADY_MIGRATED);
    l.version = VERSION;
}

/// One `[ePx, ePy]` per settled refi round: the old lender's ECDH point for its payoff note (A §6.7).
public(package) fun push_payoff_eph<C, L>(l: &mut ShieldedLoan<C, L>, eph_p: vector<u256>) {
    l.payoff_eph.push_back(eph_p);
}

/// The bound a settled refi enforced: `ltv_bps` falls and never rises (design decision 0154 §0193 Q2).
public(package) fun lower_ltv_bps<C, L>(l: &mut ShieldedLoan<C, L>, ltv_bps: u64) {
    l.ltv_bps = l.ltv_bps.min(ltv_bps);
}

#[test_only]
public fun legal_for_testing(from: u8, to: u8): bool { legal(from, to) }

/// What `settle::settle` will leave once kind 13 exists: ACTIVE under `terms_commit`.
#[test_only]
public fun activate_for_testing<C, L>(l: &mut ShieldedLoan<C, L>, terms_commit: u256) {
    l.rounds[l.round].status = 1;
    set_state(l, ACTIVE);
    l.terms_commit = terms_commit;
}

#[test_only]
public fun req_sealed_for_testing<C, L>(l: &ShieldedLoan<C, L>, round: u64): vector<u8> {
    l.rounds[round].req_sealed
}

#[test_only]
public fun opened_ms_for_testing<C, L>(l: &ShieldedLoan<C, L>, round: u64): u64 { l.rounds[round].opened_ms }

#[test_only]
public fun payoff_eph_for_testing<C, L>(l: &ShieldedLoan<C, L>): vector<vector<u256>> { l.payoff_eph }

#[test_only]
public fun repay_eph_for_testing<C, L>(l: &ShieldedLoan<C, L>): Option<vector<u256>> { l.repay_eph }

#[test_only]
public fun round_status_for_testing<C, L>(l: &ShieldedLoan<C, L>, round: u64): u8 {
    l.rounds[round].status
}

#[test_only]
public fun settle_round_for_testing<C, L>(l: &mut ShieldedLoan<C, L>) {
    l.rounds[l.round].status = 1;
}

/// What settle will store once it exists: nothing on main writes `terms_commit` yet.
#[test_only]
public fun set_terms_commit_for_testing<C, L>(l: &mut ShieldedLoan<C, L>, c: u256) { l.terms_commit = c }

#[test_only]
public fun delivery_for_testing<C, L>(l: &ShieldedLoan<C, L>): vector<u256> {
    let d = l.delivery.borrow();
    vector[d.ex, d.ey, d.ct1, d.ct2]
}

#[test_only]
public fun set_version_for_testing<C, L>(l: &mut ShieldedLoan<C, L>, v: u16) { l.version = v }

#[test_only]
public fun version_for_testing<C, L>(l: &ShieldedLoan<C, L>): u16 { l.version }

#[test_only]
public fun share_for_testing<C, L>(l: ShieldedLoan<C, L>) { transfer::share_object(l) }

#[test_only]
public fun nonce_for_testing<C, L>(l: &ShieldedLoan<C, L>): u64 { l.nonce }

#[test_only]
public fun coll_for_testing<C, L>(l: &ShieldedLoan<C, L>): &Collateral { &l.coll }

#[test_only]
public fun limits_for_testing(): vector<u64> {
    vector[
        CLOSE_STEP_MS,
        MEMO_LEN,
        SETTLE_WINDOW_MS,
        STUCK_ROUND_CANCEL_MS,
        MAX_TERM_MS,
        SEALED_REQ_MAX,
    ]
}

#[test_only]
public fun set_ltv_bps_for_testing<C, L>(l: &mut ShieldedLoan<C, L>, ltv_bps: u64) { l.ltv_bps = ltv_bps }

#[test_only]
public fun abort_codes_for_testing(): vector<u64> {
    vector[
        E_STATE, E_WINDOW, E_ROUND_OPEN, E_NO_COLLATERAL, E_VERSION, E_ROUND_NOT_OPEN,
        E_COMMIT_MISMATCH, E_COLL_LOCKED, E_KEEPER_BPS, E_ALREADY_MIGRATED, E_MEMO_LEN, E_CLOSE_GRID,
    ]
}

/// `[opened_ms, close_ms, settle_by_ms]` of `round` as stored.
#[test_only]
public fun round_times_for_testing<C, L>(l: &ShieldedLoan<C, L>, round: u64): vector<u64> {
    let r = &l.rounds[round];
    vector[r.opened_ms, r.close_ms, r.settle_by_ms]
}

/// `[req_memo, settle_memo]` of `round`.
#[test_only]
public fun memos_for_testing<C, L>(l: &ShieldedLoan<C, L>, round: u64): vector<vector<u8>> {
    let r = &l.rounds[round];
    vector[r.req_memo, r.settle_memo]
}

/// The BCS of the loan object and of `round`: every byte either stores (PRV-28 condition 6 tests).
#[test_only]
public fun bytes_for_testing<C, L>(l: &ShieldedLoan<C, L>, round: u64): vector<u8> {
    let mut b = bcs::to_bytes(l);
    b.append(bcs::to_bytes(&l.rounds[round]));
    b
}

/// The close `check_close` accepts for `steps` in `WINDOW_STEPS`: `steps` grid steps after `now` rounded up.
#[test_only]
public fun close_after_for_testing(now: u64, steps: u64): u64 {
    now.div_ceil(CLOSE_STEP_MS) * CLOSE_STEP_MS + steps * CLOSE_STEP_MS
}

#[test_only]
public fun memo_for_testing(fill: u8): vector<u8> { vector::tabulate!(MEMO_LEN, |_| fill) }
