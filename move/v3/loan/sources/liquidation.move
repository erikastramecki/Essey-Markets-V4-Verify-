/// B §6.6, the entries that carry a Health proof: `lock_collateral`, the kind-16 collateral lock with its Health OPEN
/// proof (E-28, burst-night ruling 3), `release`, the Health RELEASE exit of a REPAID loan (0012 A7),
/// `heartbeat` (0061 §1), `topup` and its pass form `topup_by_borrower` (design decision 0205), the seizures
/// `liquidate`, `claim_default` and `fault_liquidate`. Each publishes exactly 2 nullifiers and inserts exactly 4
/// leaves through one `pool::room_apply`, in the order of `/root/scopes/V3-PRIVACY-CYCLE3/Z1-LEAF-MAP.md`. Only
/// `lock_collateral` reads `ctx.sender()`: it pays the relayer its proof binds (design decision 0094 §3). Every other
/// entry here carries no relayer and no relayer fee (sheet P C3).
module essey_v3::liquidation;

use essey_v3::coll_lock_vk;
use essey_v3::health::{Self, Rows};
use essey_v3::loan::{Self, ShieldedLoan};
use essey_v3::request;
use essey_v3::rows;
use essey_v3::settle;
use essey_v3_config::domains;
use essey_v3_market::market::{Self, Market};
use essey_v3_market::price::Reading;
use essey_v3_oracle_local::standin_oracle::StandinOracle;
use privacy_v3::membership::Membership;
use privacy_v3::pool::{Self, Pool};
use std::type_name;
use sui::address;
use sui::bcs;
use sui::clock::Clock;
use sui::hash::keccak256;

const MODE_OPEN: u8 = 1;
const MODE_HEARTBEAT: u8 = 2;
const MODE_TOPUP: u8 = 3;
const MODE_RELEASE: u8 = 6;
/// The `health_ext` mode byte of `topup_by_borrower`: TOPUP with the high bit set, a byte no Health mode
/// uses, so a pass-form proof does not verify through `topup`, nor the reverse (design decision 0235).
const HEXT_TOPUP_BY_BORROWER: u8 = 0x83;
/// B §6.4 HEARTBEAT floor and B §3 `H_MAX_MS`, `HB_STEP_BPS` (D-B2), one bucket (PRV-26 a).
const BPS: u128 = 10_000;
const HB_STEP_BPS: u128 = 500;
/// PRV-26 (b): the price is snapped down to one of these rungs per decade before the step, so loans
/// heartbeated at nearby prices show one floor (`/root/scopes/V3-PRIVACY-CYCLE3/SCOPE-R1-L2.md` D2).
const FLOOR_RUNGS: vector<u64> = vector[
    100, 106, 112, 118, 125, 132, 140, 150, 160, 170, 180, 190, 200, 212, 224, 236, 250, 265, 280, 300,
    315, 335, 355, 375, 400, 425, 450, 475, 500, 530, 560, 600, 630, 670, 710, 750, 800, 850, 900, 950,
];
const H_MAX_MS: u64 = 86_400_000;
/// PRV-27 (b): the SDK's steps (`packages/sdk-v3/src/v3/collateral/math.ts:55`, `time-grid.ts:3`).
const HB_EXPIRY_STEP_MS: u64 = 300_000;
const NOW_STEP_S: u64 = 15;
/// One heartbeat per loan per gap (design decision 0074 §3, 0083-1). Top-up and liquidation never read it.
const HB_MIN_GAP_MS: u64 = 3_000_000;
/// TEST-ONLY: the gap on a market bound to the stand-in oracle, so testnet heartbeat tests do not wait 50 minutes.
const STANDIN_HB_GAP_MS: u64 = 120_000;
/// A collateral lock or top-up inserts these pairs as new business (0097 answer 0122.3).
const NEW_BUSINESS_PAIRS: u64 = 2;

const E_NOT_BORROWER: u64 = 42_003;
const E_LIQ_STATE: u64 = 43_001;
const E_LIQ_POOL: u64 = 43_002;
const E_LIQ_MARKET: u64 = 43_003;
const E_BAD_EXPIRY: u64 = 43_005;
const E_PRICE_WINDOW: u64 = 43_006;
const E_LIQ_PROOF: u64 = 43_009;
const E_NOT_FAULTED: u64 = 43_011;
const E_LIQ_FIELD: u64 = 43_014;
const E_HB_TOO_SOON: u64 = 43_015;
const E_DEFAULT_NOW: u64 = 43_016;
const E_LIQ_NO_RELAYER: u64 = 43_017;
const E_LIQ_RELAYER_NOT_SENDER: u64 = 43_018;
const E_HB_SOONER: u64 = 43_019;

/// Locks `coll_note` for a DRAFT loan, in the transaction that opened it. Two proofs, both required: CollLock
/// spends two funded notes of `pool_c` into exactly `coll_note` plus `change`, `fee_note` and two pads, and Health
/// OPEN proves that note opens under this loan's key and covers the request at `p_claim`, a price at most 0.5%
/// under min(spot, EMA) of `r`. The pool takes `[change, fee_note, pad0, pad1]` under `[n0, n1]`; Health OPEN
/// inserts and publishes nothing (its dummies stay folded in `hD`). Both proofs fold the collateral fee commit the
/// loan stored at open (1408Z 2c). The relayer fee is paid as `reclaim::reclaim` pays it (design decision 0094
/// §3): `relayer` is in the lock's `extHash` and `relayer_fee` is its last `hCtx` term, which CollLock spends out
/// of the two notes (`coll_lock.circom:99`), and `pool::room_pay_relayer` pays the sender exactly the pool's
/// `relayer_fee`. A direct call passes @0x0 and 0.
public fun lock_collateral<C, L>(
    l: &mut ShieldedLoan<C, L>,
    pool_c: &mut Pool<C>,
    m: &Market<C, L>,
    r: &Reading,
    lock_proof: vector<u8>,
    root: u256,
    n0: u256,
    n1: u256,
    coll_note: u256,
    change: u256,
    fee_note: u256,
    pad0: u256,
    pad1: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    encs: vector<vector<u8>>,
    keeper_ct: vector<u8>,
    p_claim: u64,
    open_proof: vector<u8>,
    outs: vector<u256>,
    delivery: vector<u256>,
    relayer: address,
    relayer_fee: u64,
    ctx: &mut TxContext,
) {
    lock_collateral_by!(
        l, pool_c, m, r, lock_proof, root, n0, n1, coll_note, change, fee_note, pad0, pad1, eph_x, eph_y, fee_ct,
        encs, keeper_ct, p_claim, open_proof, outs, delivery, relayer, relayer_fee, ctx,
        |publics, proof| coll_lock_vk::verify(publics, proof),
        |rows, proof| health::verify(rows, proof),
    )
}

macro fun lock_collateral_by<$C, $L>(
    $l: &mut ShieldedLoan<$C, $L>,
    $pool_c: &mut Pool<$C>,
    $m: &Market<$C, $L>,
    $r: &Reading,
    $lock_proof: vector<u8>,
    $root: u256,
    $n0: u256,
    $n1: u256,
    $coll_note: u256,
    $change: u256,
    $fee_note: u256,
    $pad0: u256,
    $pad1: u256,
    $eph_x: u256,
    $eph_y: u256,
    $fee_ct: u256,
    $encs: vector<vector<u8>>,
    $keeper_ct: vector<u8>,
    $p_claim: u64,
    $open_proof: vector<u8>,
    $outs: vector<u256>,
    $delivery: vector<u256>,
    $relayer: address,
    $relayer_fee: u64,
    $ctx: &mut TxContext,
    $lock_ok: |vector<u8>, vector<u8>| -> bool,
    $health_ok: |&Rows, vector<u8>|,
) {
    let (l, pool_c, m, r, lock_proof, root, n0, n1) = ($l, $pool_c, $m, $r, $lock_proof, $root, $n0, $n1);
    let (coll_note, change, fee_note, pad0, pad1) = ($coll_note, $change, $fee_note, $pad0, $pad1);
    let (eph_x, eph_y, fee_ct, encs, keeper_ct, p_claim) = ($eph_x, $eph_y, $fee_ct, $encs, $keeper_ct, $p_claim);
    let (open_proof, outs, delivery, relayer, relayer_fee, ctx) = ($open_proof, $outs, $delivery, $relayer, $relayer_fee, $ctx);
    l.check_version();
    assert!(l.state() == loan::state_draft(), E_LIQ_STATE);
    assert!(object::id(pool_c) == l.pool_c(), E_LIQ_POOL);
    assert!(object::id(m) == l.market_id(), E_LIQ_MARKET);
    assert!(relayer != @0x0 || relayer_fee == 0, E_LIQ_NO_RELAYER);
    // `pool::room_pay_relayer` pays the sender. A fee may leave only to the relayer the proof binds.
    assert!(relayer_fee == 0 || relayer == ctx.sender(), E_LIQ_RELAYER_NOT_SENDER);
    m.assert_reading(r);
    assert!(market::open_price_ok(r, p_claim, p_claim), E_PRICE_WINDOW);
    let q = domains::r();
    assert!(eph_x < q && eph_y < q && fee_ct < q, E_LIQ_FIELD);
    let loan_key = l.loan_key();
    let fee_commit = l.coll_fee_commit();
    // The loan's object id comes from the digest of this transaction, which carries the proofs, so no
    // proof can name it. The key registry binds `loan_key` to this loan alone (`keys.move:111`).
    let key_id = loan::id_of_key(loan_key);
    let open_ext = open_ext(key_id, l.pool_c(), l.market_id(), &keeper_ct, &encs);
    let leaves = vector[change, fee_note, pad0, pad1];
    apply_new_business(pool_c, root, vector[n0, n1], leaves, encs);
    l.lock_collateral(coll_note, keeper_ct);
    let lock_ext = open_lock_ext(key_id, l.pool_c(), l.market_id(), relayer);
    let h_ctx = rows::fold_coll_lock_ctx(loan_key, fee_commit, eph_x, eph_y, fee_ct, lock_ext, relayer_fee);
    let h_out = rows::fold_coll_lock_out(change, fee_note, pad0, pad1);
    let publics = rows::public_inputs_bytes(vector[coll_note, h_out, h_ctx, root, n0, n1]);
    assert!($lock_ok(publics, lock_proof), E_LIQ_PROOF);
    let nonce = l.coll_mut().nonce();
    let open = health::rows(
        MODE_OPEN, loan_key, coll_note, l.req_commit(), 0, m, l, fee_commit, l.coll_cfg_version(),
        open_ext, 0, nonce, p_claim, p_claim, r.expo(), &outs, &delivery,
    );
    $health_ok(&open, open_proof);
    l.coll_mut().next_nonce();
    pool::room_pay_relayer(pool_c, loan::witness(), relayer_fee, ctx);
    l.emit_updated();
}

/// RELEASE (B §5.5, 0012 A7): the collateral of a REPAID loan goes back to the borrower. The Health RELEASE
/// proof opens `coll_note` against the stored terms and pays all of it to the borrower's key, with fee base 0
/// (E-21). The four outputs and the two dummy nullifiers go in through `exit_health`, and the loan closes. No price
/// is read: the price rows are 0.
public fun release<C, L>(
    l: &mut ShieldedLoan<C, L>,
    pool_c: &mut Pool<C>,
    m: &Market<C, L>,
    proof: vector<u8>,
    outs: vector<u256>,
    delivery: vector<u256>,
    encs: vector<vector<u8>>,
) {
    release_by!(l, pool_c, m, proof, outs, delivery, encs, |rows, proof| health::verify(rows, proof))
}

macro fun release_by<$C, $L>(
    $l: &mut ShieldedLoan<$C, $L>,
    $pool_c: &mut Pool<$C>,
    $m: &Market<$C, $L>,
    $proof: vector<u8>,
    $outs: vector<u256>,
    $delivery: vector<u256>,
    $encs: vector<vector<u8>>,
    $health_ok: |&Rows, vector<u8>|,
) {
    let (l, pool_c, m, proof, outs, delivery, encs) = ($l, $pool_c, $m, $proof, $outs, $delivery, $encs);
    l.check_version();
    assert!(l.state() == loan::state_repaid(), E_LIQ_STATE);
    assert!(object::id(pool_c) == l.pool_c(), E_LIQ_POOL);
    assert!(object::id(m) == l.market_id(), E_LIQ_MARKET);
    let ext = release_ext(l.id(), l.pool_c(), l.market_id(), &encs);
    let coll = l.coll_mut();
    let (coll_note, nonce) = (coll.coll_note(), coll.nonce());
    let rows = health::rows(
        MODE_RELEASE, l.loan_key(), coll_note, l.terms_commit(), 0, m, l, l.coll_fee_commit(),
        l.coll_cfg_version(), ext, 0, nonce, 0, 0, 0, &outs, &delivery,
    );
    $health_ok(&rows, proof);
    let coll = l.coll_mut();
    coll.next_nonce();
    coll.unlock();
    exit_health(pool_c, &outs, &delivery, encs);
    l.set_state(loan::state_closed());
    l.emit_updated();
}

/// HEARTBEAT (B §5.2, §6.6): an ACTIVE loan re-locks its collateral and proves it healthy at the floor `F` Move
/// derives from `r`, until `expiry_ms`, which sits on the cover step. The re-locked `out0`, the zero-value fee note
/// and the two pads go in under the two dummy nullifiers through `exit_health`. Anyone holding the opening may call
/// it, so the expiry is bounded both ways (design decision 0205): the cover lasts at least `HB_MIN_GAP_MS`, the gap
/// that blocks the next heartbeat, and it never ends sooner than the stored one. A stored expiry at or before the
/// clock is below `now_ms + HB_MIN_GAP_MS`, so the second check binds only while the stored expiry is still ahead.
public fun heartbeat<C, L>(
    l: &mut ShieldedLoan<C, L>,
    pool_c: &mut Pool<C>,
    m: &Market<C, L>,
    r: &Reading,
    clock: &Clock,
    expiry_ms: u64,
    proof: vector<u8>,
    outs: vector<u256>,
    delivery: vector<u256>,
    encs: vector<vector<u8>>,
) {
    heartbeat_by!(
        l, pool_c, m, r, clock, expiry_ms, proof, outs, delivery, encs, |rows, proof| health::verify(rows, proof),
    )
}

macro fun heartbeat_by<$C, $L>(
    $l: &mut ShieldedLoan<$C, $L>,
    $pool_c: &mut Pool<$C>,
    $m: &Market<$C, $L>,
    $r: &Reading,
    $clock: &Clock,
    $expiry_ms: u64,
    $proof: vector<u8>,
    $outs: vector<u256>,
    $delivery: vector<u256>,
    $encs: vector<vector<u8>>,
    $health_ok: |&Rows, vector<u8>|,
) {
    let (l, pool_c, m, r, clock, expiry_ms) = ($l, $pool_c, $m, $r, $clock, $expiry_ms);
    let (proof, outs, delivery, encs) = ($proof, $outs, $delivery, $encs);
    l.check_version();
    assert!(l.state() == loan::state_active(), E_LIQ_STATE);
    assert!(object::id(pool_c) == l.pool_c(), E_LIQ_POOL);
    assert!(object::id(m) == l.market_id(), E_LIQ_MARKET);
    m.assert_reading(r);
    let now_ms = clock.timestamp_ms();
    let gap = hb_gap_ms(m);
    assert!(expiry_ms >= now_ms + gap && expiry_ms <= now_ms + H_MAX_MS, E_BAD_EXPIRY);
    assert!(expiry_ms % HB_EXPIRY_STEP_MS == 0, E_BAD_EXPIRY);
    assert!(expiry_ms >= l.coll_mut().hb_expiry_ms(), E_HB_SOONER);
    assert!(now_ms >= l.coll_mut().hb_at_ms() + gap, E_HB_TOO_SOON);
    let floor = heartbeat_floor(r);
    let ext = heartbeat_ext(l.id(), l.pool_c(), l.market_id(), &encs);
    let coll = l.coll_mut();
    let (coll_note, nonce) = (coll.coll_note(), coll.nonce());
    let rows = health::rows(
        MODE_HEARTBEAT, l.loan_key(), coll_note, l.terms_commit(), 0, m, l, l.coll_fee_commit(),
        l.coll_cfg_version(), ext, expiry_ms / 1000, nonce, floor, floor, r.expo(), &outs, &delivery,
    );
    $health_ok(&rows, proof);
    exit_health(pool_c, &outs, &delivery, encs);
    let coll = l.coll_mut();
    coll.set_heartbeat(outs[0], floor, r, expiry_ms, now_ms);
    coll.next_nonce();
    l.emit_updated();
}

/// TOPUP (B §5.2, §6.6): an ACTIVE loan adds `add_note` to its lock. CollLock spends two funded notes of `pool_c`
/// into exactly `add_note` plus `change`, `fee_note` and two pads, under the TOPUP lock ext of this loan. Health
/// TOPUP opens the stored lock and `add_note` under the loan's key and re-locks both into `out0`. The pool takes
/// `[change, outs[0], pad0, pad1]` under CollLock's `[n0, n1]` as new business (0097 answer 0122.3):
/// CollLock's zero-value `fee_note` and Health's zero-value outputs are folded into their digests and not inserted,
/// and Health's dummies stay folded in `hD` (Z1-LEAF-MAP.md, topup row). No price is read: the price rows are 0.
/// `keeper_ct` replaces the keeper ciphertext at the next version. Topup binds no relayer and pays no relayer fee
/// (0097 answer 0122.4): the CollLock `hCtx` folds relayer fee 0, so a proof that spends a fee out of the two
/// notes fails `verify`. No pass is taken (B §6.6: authority is the proof), so the ciphertext is not the
/// borrower's: it faults nothing, and the retained borrower ciphertext stays (design decision 0205, 0207).
public fun topup<C, L>(
    l: &mut ShieldedLoan<C, L>,
    pool_c: &mut Pool<C>,
    m: &Market<C, L>,
    lock_proof: vector<u8>,
    root: u256,
    n0: u256,
    n1: u256,
    add_note: u256,
    change: u256,
    fee_note: u256,
    pad0: u256,
    pad1: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    keeper_ct: vector<u8>,
    proof: vector<u8>,
    outs: vector<u256>,
    delivery: vector<u256>,
    encs: vector<vector<u8>>,
) {
    l.check_version();
    top_up_by!(
        l, pool_c, m, lock_proof, root, n0, n1, add_note, change, fee_note, pad0, pad1, eph_x, eph_y, fee_ct,
        keeper_ct, proof, outs, delivery, encs, false,
        |publics, proof| coll_lock_vk::verify(publics, proof),
        |rows, proof| health::verify(rows, proof),
    )
}

/// `topup` by the borrower: `pass` is consumed against the loan's next action over `topup_args` and
/// its tag must be the borrower's (42_003), as `settle::settle` checks. Only then does the ciphertext
/// become the retained borrower one, the one a B §7.5 fault is judged on.
public fun topup_by_borrower<C, L>(
    l: &mut ShieldedLoan<C, L>,
    pool_c: &mut Pool<C>,
    m: &Market<C, L>,
    pass: Membership,
    lock_proof: vector<u8>,
    root: u256,
    n0: u256,
    n1: u256,
    add_note: u256,
    change: u256,
    fee_note: u256,
    pad0: u256,
    pad1: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    keeper_ct: vector<u8>,
    proof: vector<u8>,
    outs: vector<u256>,
    delivery: vector<u256>,
    encs: vector<vector<u8>>,
) {
    l.check_version();
    borrower_topup_pass(
        l, pass, &lock_proof, root, n0, n1, add_note, change, fee_note, pad0, pad1, eph_x, eph_y, fee_ct,
        &keeper_ct, &proof, &outs, &delivery, &encs,
    );
    top_up_by!(
        l, pool_c, m, lock_proof, root, n0, n1, add_note, change, fee_note, pad0, pad1, eph_x, eph_y, fee_ct,
        keeper_ct, proof, outs, delivery, encs, true,
        |publics, proof| coll_lock_vk::verify(publics, proof),
        |rows, proof| health::verify(rows, proof),
    )
}

fun borrower_topup_pass<C, L>(
    l: &mut ShieldedLoan<C, L>,
    pass: Membership,
    lock_proof: &vector<u8>,
    root: u256,
    n0: u256,
    n1: u256,
    add_note: u256,
    change: u256,
    fee_note: u256,
    pad0: u256,
    pad1: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    keeper_ct: &vector<u8>,
    proof: &vector<u8>,
    outs: &vector<u256>,
    delivery: &vector<u256>,
    encs: &vector<vector<u8>>,
) {
    let args = topup_args(
        l.id(), l.pool_c(), l.market_id(), lock_proof, root, n0, n1, add_note, change, fee_note, pad0, pad1,
        eph_x, eph_y, fee_ct, keeper_ct, proof, outs, delivery, encs,
    );
    let tag = request::borrower_pass(l, pass, b"topup", args);
    assert!(tag == l.borrower_tag(), E_NOT_BORROWER);
}

macro fun top_up_by<$C, $L>(
    $l: &mut ShieldedLoan<$C, $L>,
    $pool_c: &mut Pool<$C>,
    $m: &Market<$C, $L>,
    $lock_proof: vector<u8>,
    $root: u256,
    $n0: u256,
    $n1: u256,
    $add_note: u256,
    $change: u256,
    $fee_note: u256,
    $pad0: u256,
    $pad1: u256,
    $eph_x: u256,
    $eph_y: u256,
    $fee_ct: u256,
    $keeper_ct: vector<u8>,
    $proof: vector<u8>,
    $outs: vector<u256>,
    $delivery: vector<u256>,
    $encs: vector<vector<u8>>,
    $by_borrower: bool,
    $lock_ok: |vector<u8>, vector<u8>| -> bool,
    $health_ok: |&Rows, vector<u8>|,
) {
    let (l, pool_c, m, lock_proof, root, n0, n1, add_note) = ($l, $pool_c, $m, $lock_proof, $root, $n0, $n1, $add_note);
    let (change, fee_note, pad0, pad1, eph_x, eph_y, fee_ct) = ($change, $fee_note, $pad0, $pad1, $eph_x, $eph_y, $fee_ct);
    let (keeper_ct, proof, outs, delivery, encs, by_borrower) = ($keeper_ct, $proof, $outs, $delivery, $encs, $by_borrower);
    assert!(l.state() == loan::state_active(), E_LIQ_STATE);
    assert!(object::id(pool_c) == l.pool_c(), E_LIQ_POOL);
    assert!(object::id(m) == l.market_id(), E_LIQ_MARKET);
    let q = domains::r();
    assert!(eph_x < q && eph_y < q && fee_ct < q, E_LIQ_FIELD);
    assert!(outs.length() == 4, E_LIQ_FIELD);
    let loan_key = l.loan_key();
    let fee_commit = l.coll_fee_commit();
    let hext_mode = if (by_borrower) HEXT_TOPUP_BY_BORROWER else MODE_TOPUP;
    let ext = topup_hext(hext_mode, l.id(), l.pool_c(), l.market_id(), &keeper_ct, &encs);
    let leaves = vector[change, outs[0], pad0, pad1];
    apply_new_business(pool_c, root, vector[n0, n1], leaves, encs);
    let lock_ext = topup_lock_ext(l.id(), l.pool_c(), l.market_id());
    let h_ctx = rows::fold_coll_lock_ctx(loan_key, fee_commit, eph_x, eph_y, fee_ct, lock_ext, 0);
    let h_out = rows::fold_coll_lock_out(change, fee_note, pad0, pad1);
    let publics = rows::public_inputs_bytes(vector[add_note, h_out, h_ctx, root, n0, n1]);
    assert!($lock_ok(publics, lock_proof), E_LIQ_PROOF);
    let coll = l.coll_mut();
    let (coll_note, nonce) = (coll.coll_note(), coll.nonce());
    let rows = health::rows(
        MODE_TOPUP, loan_key, coll_note, l.terms_commit(), add_note, m, l, fee_commit,
        l.coll_cfg_version(), ext, 0, nonce, 0, 0, 0, &outs, &delivery,
    );
    $health_ok(&rows, proof);
    let coll = l.coll_mut();
    coll.set_coll_note(outs[0]);
    coll.next_nonce();
    coll.write_ct(keeper_ct, by_borrower);
    l.emit_updated();
}

/// LIQUIDATE (B §5.5): the Health proof shows the loan over the liquidation line at both `p_spot`
/// and `p_ema` (`health.circom:282-283`) and splits the lock into lender, borrower, keeper and fee
/// notes. Live during a refi round (1408Z 4b). The claims may sit at most 0.5% above the reading.
public fun liquidate<C, L>(
    l: &mut ShieldedLoan<C, L>,
    pool_c: &mut Pool<C>,
    m: &Market<C, L>,
    r: &Reading,
    p_spot: u64,
    p_ema: u64,
    proof: vector<u8>,
    outs: vector<u256>,
    delivery: vector<u256>,
    encs: vector<vector<u8>>,
) {
    let mode = market::mode_liquidate();
    seize_by!(l, pool_c, m, r, mode, 0, p_spot, p_ema, proof, outs, delivery, encs, |rows, proof| {
        health::verify(rows, proof)
    });
    l.set_state(loan::state_liquidated());
    l.emit_updated();
}

/// DEFAULT (B §5.5): as LIQUIDATE, but the proof shows `now_s` at least maturity plus grace
/// (`health.circom:293`) instead of the line, with the stored default keeper rate. `now_s` is the
/// second the proof was built for: not after the clock, and trailing it by at most
/// `settle::now_window_s()` (design decision 0065 §3), on the `NOW_STEP_S` grid (PRV-27 b). A backdated
/// `now_s` only makes the grace harder to pass.
public fun claim_default<C, L>(
    l: &mut ShieldedLoan<C, L>,
    pool_c: &mut Pool<C>,
    m: &Market<C, L>,
    r: &Reading,
    clock: &Clock,
    now_s: u64,
    p_spot: u64,
    p_ema: u64,
    proof: vector<u8>,
    outs: vector<u256>,
    delivery: vector<u256>,
    encs: vector<vector<u8>>,
) {
    check_default_now(clock, now_s);
    let mode = market::mode_default();
    seize_by!(l, pool_c, m, r, mode, now_s, p_spot, p_ema, proof, outs, delivery, encs, |rows, proof| {
        health::verify(rows, proof)
    });
    l.set_state(loan::state_defaulted());
    l.emit_updated();
}

fun check_default_now(clock: &Clock, now_s: u64) {
    let clock_s = clock.timestamp_ms() / 1000;
    assert!(now_s <= clock_s && clock_s - now_s <= settle::now_window_s(), E_DEFAULT_NOW);
    assert!(now_s % NOW_STEP_S == 0, E_DEFAULT_NOW);
}

/// FAULT (B §5.5, §7.5): only a loan `keeper::prove_ct_fault` marked. The Health proof gives the
/// lender the whole lock less the keeper fee (`seize = collAmt`), at the stored liquidation keeper rate and fee 0.
/// The claims sit in the LIQUIDATE price window (design decision 0200 batch 5 item 6). No clock is read and no grace
/// is checked. The loan ends DEFAULTED.
public fun fault_liquidate<C, L>(
    l: &mut ShieldedLoan<C, L>,
    pool_c: &mut Pool<C>,
    m: &Market<C, L>,
    r: &Reading,
    p_spot: u64,
    p_ema: u64,
    proof: vector<u8>,
    outs: vector<u256>,
    delivery: vector<u256>,
    encs: vector<vector<u8>>,
) {
    assert!(l.coll().faulted(), E_NOT_FAULTED);
    let mode = market::mode_fault();
    seize_by!(l, pool_c, m, r, mode, 0, p_spot, p_ema, proof, outs, delivery, encs, |rows, proof| {
        health::verify(rows, proof)
    });
    l.set_state(loan::state_defaulted());
    l.emit_updated();
}

/// B §6.6 for modes 4, 5, 7, with fee 0 (FLAT-FEE row: seizures pay no protocol fee; `health.circom` fee base
/// 0). From REFI_BIDDING the open round is cancelled first (E-30). The four notes go in as `[out0, out3, out1,
/// out2]` under the two dummy nullifiers (`exit_health`). The caller then sets the terminal state.
macro fun seize_by<$C, $L>(
    $l: &mut ShieldedLoan<$C, $L>,
    $pool_c: &mut Pool<$C>,
    $m: &Market<$C, $L>,
    $r: &Reading,
    $mode: u8,
    $time_s: u64,
    $p_spot: u64,
    $p_ema: u64,
    $proof: vector<u8>,
    $outs: vector<u256>,
    $delivery: vector<u256>,
    $encs: vector<vector<u8>>,
    $health_ok: |&Rows, vector<u8>|,
) {
    let (l, pool_c, m, r, mode, time_s, p_spot, p_ema) = ($l, $pool_c, $m, $r, $mode, $time_s, $p_spot, $p_ema);
    let (proof, outs, delivery, encs) = ($proof, $outs, $delivery, $encs);
    l.check_version();
    let refi = l.state() == loan::state_refi_bidding();
    assert!(l.state() == loan::state_active() || refi, E_LIQ_STATE);
    assert!(object::id(pool_c) == l.pool_c(), E_LIQ_POOL);
    assert!(object::id(m) == l.market_id(), E_LIQ_MARKET);
    m.assert_reading(r);
    assert!(market::liquidate_price_ok(r, p_spot, p_ema), E_PRICE_WINDOW);
    let ext = health_ext(mode, l.id(), l.pool_c(), l.market_id(), &encs);
    let coll = l.coll_mut();
    let (coll_note, nonce) = (coll.coll_note(), coll.nonce());
    let rows = health::rows(
        mode, l.loan_key(), coll_note, l.terms_commit(), 0, m, l, l.coll_fee_commit(),
        l.coll_cfg_version(), ext, time_s, nonce, p_spot, p_ema, r.expo(), &outs, &delivery,
    );
    $health_ok(&rows, proof);
    if (refi) l.cancel_open_round();
    let coll = l.coll_mut();
    coll.next_nonce();
    coll.unlock();
    exit_health(pool_c, &outs, &delivery, encs);
}

/// A Health-only entry's pool step: `[outs[0], outs[3], outs[1], outs[2]]` under the dummy nullifiers
/// `delivery[6..8]`, at the pool's current root (Health has no tree path). `health::rows` already checked both
/// lengths and every value against r.
fun exit_health<C>(pool_c: &mut Pool<C>, outs: &vector<u256>, delivery: &vector<u256>, encs: vector<vector<u8>>) {
    let root = pool::root(pool_c);
    let leaves = vector[outs[0], outs[3], outs[1], outs[2]];
    pool::room_apply(pool_c, loan::witness(), root, vector[delivery[6], delivery[7]], leaves, encs);
}

/// A collateral lock's or top-up's pool step, new business as `pool::assert_new_business_room` counts it.
fun apply_new_business<C>(
    pool_c: &mut Pool<C>,
    root: u256,
    nulls: vector<u256>,
    leaves: vector<u256>,
    encs: vector<vector<u8>>,
) {
    pool::assert_new_business_room(pool_c, NEW_BUSINESS_PAIRS);
    pool::room_apply(pool_c, loan::witness(), root, nulls, leaves, encs);
}


/// Health `ext_hash` of LIQUIDATE: the ciphertexts of the four inserted notes, in insert order.
public fun liquidate_ext(loan: ID, pool_c: ID, market: ID, encs: &vector<vector<u8>>): u256 {
    health_ext(market::mode_liquidate(), loan, pool_c, market, encs)
}

/// Health `ext_hash` of DEFAULT, the same rule under mode 5.
public fun default_ext(loan: ID, pool_c: ID, market: ID, encs: &vector<vector<u8>>): u256 {
    health_ext(market::mode_default(), loan, pool_c, market, encs)
}

/// `HB_MIN_GAP_MS`, or `STANDIN_HB_GAP_MS` on a market bound to the TEST-ONLY stand-in oracle. The
/// oracle is fixed when the market is made, so no caller can pick the shorter gap for a Pyth market.
public fun hb_gap_ms<C, L>(m: &Market<C, L>): u64 {
    let (oracle, _) = m.oracle_of();
    if (oracle == type_name::with_original_ids<StandinOracle>()) STANDIN_HB_GAP_MS else HB_MIN_GAP_MS
}

/// `F = floor(rung(min(spot, ema)) * (BPS - HB_STEP_BPS) / BPS)`. `rung` keeps the top three digits,
/// snaps them down to `FLOOR_RUNGS`, and restores the scale; a value under 100 is its own rung.
public fun heartbeat_floor(r: &Reading): u64 {
    let low = r.spot().min(r.ema());
    let mut scale = 1;
    while (low / scale >= 1000) scale = scale * 10;
    let (digits, rungs) = (low / scale, FLOOR_RUNGS);
    let mut i = rungs.length();
    while (i > 0 && rungs[i - 1] > digits) i = i - 1;
    let rung = if (i == 0) digits else rungs[i - 1];
    ((rung * scale) as u128 * (BPS - HB_STEP_BPS) / BPS) as u64
}

/// Health `ext_hash` of HEARTBEAT: the ciphertexts of the four inserted notes, in insert order.
public fun heartbeat_ext(loan: ID, pool_c: ID, market: ID, encs: &vector<vector<u8>>): u256 {
    health_ext(MODE_HEARTBEAT, loan, pool_c, market, encs)
}

/// Health `ext_hash` of OPEN (1408Z 2a): what the entry knows and the Health proof does not
/// bind. `keccak256("ess3/hext/" ‖ mode ‖ loan ‖ pool_c ‖ market ‖ bcs(keeper_ct) ‖ bcs(encs[0]) ‖ ... ‖
/// bcs(encs[3])) mod r`, the digest read big-endian as in `pool::ext_hash`, `encs` in insert order.
/// `loan` is `loan::id_of_key(loan_key)`: the loan's object id is not known when the proof is made.
public fun open_ext(loan: ID, pool_c: ID, market: ID, keeper_ct: &vector<u8>, encs: &vector<vector<u8>>): u256 {
    let mut cts = vector[*keeper_ct];
    cts.append(*encs);
    health_ext(MODE_OPEN, loan, pool_c, market, &cts)
}

/// Health `ext_hash` of RELEASE: the same rule over the ciphertexts of the four inserted notes, in the
/// order `room_apply` takes them.
public fun release_ext(loan: ID, pool_c: ID, market: ID, encs: &vector<vector<u8>>): u256 {
    health_ext(MODE_RELEASE, loan, pool_c, market, encs)
}

/// Health `ext_hash` of TOPUP (0012 A2): the new `keeper_ct`, then the four ciphertexts in insert order.
public fun topup_ext(loan: ID, pool_c: ID, market: ID, keeper_ct: &vector<u8>, encs: &vector<vector<u8>>): u256 {
    topup_hext(MODE_TOPUP, loan, pool_c, market, keeper_ct, encs)
}

/// Health `ext_hash` of `topup_by_borrower`: the `topup_ext` preimage under `HEXT_TOPUP_BY_BORROWER`.
public fun topup_by_borrower_ext(
    loan: ID,
    pool_c: ID,
    market: ID,
    keeper_ct: &vector<u8>,
    encs: &vector<vector<u8>>,
): u256 {
    topup_hext(HEXT_TOPUP_BY_BORROWER, loan, pool_c, market, keeper_ct, encs)
}

fun topup_hext(
    mode: u8,
    loan: ID,
    pool_c: ID,
    market: ID,
    keeper_ct: &vector<u8>,
    encs: &vector<vector<u8>>,
): u256 {
    let mut cts = vector[*keeper_ct];
    cts.append(*encs);
    health_ext(mode, loan, pool_c, market, &cts)
}

/// The pass action of `topup_by_borrower` by the rule of `settle::settle_args` (0033 Q2): every
/// argument in declaration order, shared objects by id, the pass left out, vectors and proofs as bcs.
public fun topup_args(
    loan: ID,
    pool_c: ID,
    market: ID,
    lock_proof: &vector<u8>,
    root: u256,
    n0: u256,
    n1: u256,
    add_note: u256,
    change: u256,
    fee_note: u256,
    pad0: u256,
    pad1: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    keeper_ct: &vector<u8>,
    proof: &vector<u8>,
    outs: &vector<u256>,
    delivery: &vector<u256>,
    encs: &vector<vector<u8>>,
): vector<u8> {
    let mut b = loan.to_bytes();
    b.append(pool_c.to_bytes());
    b.append(market.to_bytes());
    b.append(bcs::to_bytes(lock_proof));
    vector[root, n0, n1, add_note, change, fee_note, pad0, pad1, eph_x, eph_y, fee_ct].do!(|x| {
        b.append(bcs::to_bytes(&x))
    });
    b.append(bcs::to_bytes(keeper_ct));
    b.append(bcs::to_bytes(proof));
    b.append(bcs::to_bytes(outs));
    b.append(bcs::to_bytes(delivery));
    b.append(bcs::to_bytes(encs));
    b
}

/// CollLock `extHash` of OPEN (0012 A2, 0065 §4): the `health_ext` form over the one byte
/// string `relayer`, so a lock proof carries to no other mode, loan or relayer (design decision 0094
/// §3). The ciphertexts the spend inserts are bound by the entry's Health proof (`open_ext`).
/// `loan` is `loan::id_of_key(loan_key)`, as in `open_ext`.
public fun open_lock_ext(loan: ID, pool_c: ID, market: ID, relayer: address): u256 {
    health_ext(MODE_OPEN, loan, pool_c, market, &vector[relayer.to_bytes()])
}

/// CollLock `extHash` of TOPUP (0025 item 3, 0012 A6), the same form under mode 3.
public fun topup_lock_ext(loan: ID, pool_c: ID, market: ID): u256 {
    health_ext(MODE_TOPUP, loan, pool_c, market, &vector[])
}

/// The mode byte follows the tag and the loan id follows the mode, so no proof carries across
/// modes or loans (0012 A2).
fun health_ext(mode: u8, loan: ID, pool_c: ID, market: ID, cts: &vector<vector<u8>>): u256 {
    let mut b = b"ess3/hext/";
    b.push_back(mode);
    b.append(loan.to_bytes());
    b.append(pool_c.to_bytes());
    b.append(market.to_bytes());
    cts.do_ref!(|ct| b.append(bcs::to_bytes(ct)));
    address::from_bytes(keccak256(&b)).to_u256() % domains::r()
}

#[test_only]
public fun abort_codes_for_testing(): vector<u64> {
    vector[
        E_LIQ_STATE, E_LIQ_POOL, E_LIQ_MARKET, E_BAD_EXPIRY, E_PRICE_WINDOW, E_LIQ_PROOF,
        E_NOT_FAULTED, E_LIQ_FIELD, E_HB_TOO_SOON, E_DEFAULT_NOW, E_LIQ_NO_RELAYER,
        E_LIQ_RELAYER_NOT_SENDER, E_HB_SOONER,
    ]
}

/// The `[hS, hA, hD]` a Health check was asked about.
#[test_only]
fun digests_of(rows: &Rows): vector<u256> {
    let (s, a, d) = health::digests(rows);
    vector[s, a, d]
}

/// The entries below run every line of their published entry with the Groth16 checks replaced by "accept", and
/// return what the checks were asked about: the CollLock publics, then `[hS, hA, hD]`. No proof under the Z1
/// kind-16 and kind-20 keys exists before the ceremony.
#[test_only]
public fun lock_collateral_unverified_for_testing<C, L>(
    l: &mut ShieldedLoan<C, L>,
    pool_c: &mut Pool<C>,
    m: &Market<C, L>,
    r: &Reading,
    root: u256,
    n0: u256,
    n1: u256,
    coll_note: u256,
    change: u256,
    fee_note: u256,
    pad0: u256,
    pad1: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    encs: vector<vector<u8>>,
    keeper_ct: vector<u8>,
    p_claim: u64,
    outs: vector<u256>,
    delivery: vector<u256>,
    relayer: address,
    relayer_fee: u64,
    ctx: &mut TxContext,
): (vector<u8>, vector<u256>) {
    let (mut lock_seen, mut health_seen) = (vector[], vector[]);
    lock_collateral_by!(
        l, pool_c, m, r, vector[], root, n0, n1, coll_note, change, fee_note, pad0, pad1, eph_x, eph_y, fee_ct,
        encs, keeper_ct, p_claim, vector[], outs, delivery, relayer, relayer_fee, ctx,
        |publics, _| {
            lock_seen = publics;
            true
        },
        |rows, _| health_seen = digests_of(rows),
    );
    (lock_seen, health_seen)
}

#[test_only]
public fun release_unverified_for_testing<C, L>(
    l: &mut ShieldedLoan<C, L>,
    pool_c: &mut Pool<C>,
    m: &Market<C, L>,
    outs: vector<u256>,
    delivery: vector<u256>,
    encs: vector<vector<u8>>,
): vector<u256> {
    let mut seen = vector[];
    release_by!(l, pool_c, m, vector[], outs, delivery, encs, |rows, _| seen = digests_of(rows));
    seen
}

#[test_only]
public fun heartbeat_unverified_for_testing<C, L>(
    l: &mut ShieldedLoan<C, L>,
    pool_c: &mut Pool<C>,
    m: &Market<C, L>,
    r: &Reading,
    clock: &Clock,
    expiry_ms: u64,
    outs: vector<u256>,
    delivery: vector<u256>,
    encs: vector<vector<u8>>,
): vector<u256> {
    let mut seen = vector[];
    heartbeat_by!(l, pool_c, m, r, clock, expiry_ms, vector[], outs, delivery, encs, |rows, _| {
        seen = digests_of(rows)
    });
    seen
}

#[test_only]
public fun topup_unverified_for_testing<C, L>(
    l: &mut ShieldedLoan<C, L>,
    pool_c: &mut Pool<C>,
    m: &Market<C, L>,
    root: u256,
    n0: u256,
    n1: u256,
    add_note: u256,
    change: u256,
    fee_note: u256,
    pad0: u256,
    pad1: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    keeper_ct: vector<u8>,
    outs: vector<u256>,
    delivery: vector<u256>,
    encs: vector<vector<u8>>,
): (vector<u8>, vector<u256>) {
    l.check_version();
    let (mut lock_seen, mut health_seen) = (vector[], vector[]);
    top_up_by!(
        l, pool_c, m, vector[], root, n0, n1, add_note, change, fee_note, pad0, pad1, eph_x, eph_y, fee_ct,
        keeper_ct, vector[], outs, delivery, encs, false,
        |publics, _| {
            lock_seen = publics;
            true
        },
        |rows, _| health_seen = digests_of(rows),
    );
    (lock_seen, health_seen)
}

#[test_only]
public fun topup_by_borrower_unverified_for_testing<C, L>(
    l: &mut ShieldedLoan<C, L>,
    pool_c: &mut Pool<C>,
    m: &Market<C, L>,
    pass: Membership,
    root: u256,
    n0: u256,
    n1: u256,
    add_note: u256,
    change: u256,
    fee_note: u256,
    pad0: u256,
    pad1: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    keeper_ct: vector<u8>,
    outs: vector<u256>,
    delivery: vector<u256>,
    encs: vector<vector<u8>>,
): (vector<u8>, vector<u256>) {
    l.check_version();
    borrower_topup_pass(
        l, pass, &vector[], root, n0, n1, add_note, change, fee_note, pad0, pad1, eph_x, eph_y, fee_ct, &keeper_ct,
        &vector[], &outs, &delivery, &encs,
    );
    let (mut lock_seen, mut health_seen) = (vector[], vector[]);
    top_up_by!(
        l, pool_c, m, vector[], root, n0, n1, add_note, change, fee_note, pad0, pad1, eph_x, eph_y, fee_ct,
        keeper_ct, vector[], outs, delivery, encs, true,
        |publics, _| {
            lock_seen = publics;
            true
        },
        |rows, _| health_seen = digests_of(rows),
    );
    (lock_seen, health_seen)
}

#[test_only]
public fun liquidate_unverified_for_testing<C, L>(
    l: &mut ShieldedLoan<C, L>,
    pool_c: &mut Pool<C>,
    m: &Market<C, L>,
    r: &Reading,
    p_spot: u64,
    p_ema: u64,
    outs: vector<u256>,
    delivery: vector<u256>,
    encs: vector<vector<u8>>,
): vector<u256> {
    let mut seen = vector[];
    let mode = market::mode_liquidate();
    seize_by!(l, pool_c, m, r, mode, 0, p_spot, p_ema, vector[], outs, delivery, encs, |rows, _| {
        seen = digests_of(rows)
    });
    l.set_state(loan::state_liquidated());
    l.emit_updated();
    seen
}

#[test_only]
public fun claim_default_unverified_for_testing<C, L>(
    l: &mut ShieldedLoan<C, L>,
    pool_c: &mut Pool<C>,
    m: &Market<C, L>,
    r: &Reading,
    clock: &Clock,
    now_s: u64,
    p_spot: u64,
    p_ema: u64,
    outs: vector<u256>,
    delivery: vector<u256>,
    encs: vector<vector<u8>>,
): vector<u256> {
    check_default_now(clock, now_s);
    let mut seen = vector[];
    let mode = market::mode_default();
    seize_by!(l, pool_c, m, r, mode, now_s, p_spot, p_ema, vector[], outs, delivery, encs, |rows, _| {
        seen = digests_of(rows)
    });
    l.set_state(loan::state_defaulted());
    l.emit_updated();
    seen
}

#[test_only]
public fun fault_liquidate_unverified_for_testing<C, L>(
    l: &mut ShieldedLoan<C, L>,
    pool_c: &mut Pool<C>,
    m: &Market<C, L>,
    r: &Reading,
    p_spot: u64,
    p_ema: u64,
    outs: vector<u256>,
    delivery: vector<u256>,
    encs: vector<vector<u8>>,
): vector<u256> {
    assert!(l.coll().faulted(), E_NOT_FAULTED);
    let mut seen = vector[];
    let mode = market::mode_fault();
    seize_by!(l, pool_c, m, r, mode, 0, p_spot, p_ema, vector[], outs, delivery, encs, |rows, _| {
        seen = digests_of(rows)
    });
    l.set_state(loan::state_defaulted());
    l.emit_updated();
    seen
}
