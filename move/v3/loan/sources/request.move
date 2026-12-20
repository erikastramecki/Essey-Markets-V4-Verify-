/// `new_request` (by value, E-18), `share_request`, `share_cancelled` and the cancels (A §7.3). No proof with an hCtx is
/// verified here, no relayer is paid and no function reads `ctx.sender()`.
module essey_v3::request;

use essey_v3::loan::{Self, ShieldedLoan};
use essey_v3_config::domains;
use essey_v3_config::fee_config::FeeConfig;
use essey_v3_config::keys::KeyRegistry;
use essey_v3_market::market::Market;
use privacy_v3::membership::{Self, Membership};
use privacy_v3::pool::{Self, Pool};
use sui::clock::Clock;

const E_STATE: u64 = 42_001;
const E_PASS_ROOM: u64 = 42_002;
const E_NOT_BORROWER: u64 = 42_003;
const E_WINDOW: u64 = 42_008;
const E_BAD_SEALED: u64 = 42_014;
const E_FIELD: u64 = 42_018;
const E_PAUSED: u64 = 42_021;
const E_LOAN_FEE_CFG: u64 = 42_027;
const E_MARKET_POOL: u64 = 42_030;

public fun new_request<C, L>(
    reg: &mut KeyRegistry,
    mkt: &Market<C, L>,
    pool_l: &Pool<L>,
    pool_c: &Pool<C>,
    cfg: &FeeConfig<L>,
    cfg_c: &FeeConfig<C>,
    pass: Membership,
    loan_key: u256,
    req_commit: u256,
    req_sealed: vector<u8>,
    memo: vector<u8>,
    close_ms: u64,
    collateral_commit: u256,
    clock: &Clock,
    ctx: &mut TxContext,
): ShieldedLoan<C, L> {
    assert!(!pool_l.paused() && !pool_c.paused(), E_PAUSED);
    let now = clock.timestamp_ms();
    loan::check_close(close_ms, now);
    assert!(req_sealed.length() <= loan::sealed_req_max(), E_BAD_SEALED);
    loan::check_memo(&memo);
    assert!(req_commit < domains::r() && collateral_commit < domains::r(), E_FIELD);
    assert!(object::id(pool_c) == mkt.pool_c(), E_MARKET_POOL);
    assert!(object::id(pool_l) == mkt.pool_l(), E_MARKET_POOL);
    assert!(object::id(cfg) == pool::fee_cfg_id(pool_l), E_LOAN_FEE_CFG);
    assert!(object::id(cfg_c) == pool::fee_cfg_id(pool_c), E_LOAN_FEE_CFG);
    let (ltv_bps, liq_bps, bonus_bps, keeper_liq_bps, keeper_default_bps) = mkt.params();
    let mut l = loan::new<C, L>(
        reg, loan_key, object::id(mkt), object::id(pool_l), object::id(pool_c), cfg.commit(),
        cfg.version(), cfg_c.commit(), cfg_c.version(), ltv_bps, liq_bps, bonus_bps, keeper_liq_bps,
        keeper_default_bps, 0, req_commit, req_sealed, memo, now, close_ms, collateral_commit, ctx,
    );
    let args = l.open_args();
    let tag = borrower_pass(&mut l, pass, b"open", args);
    l.set_borrower_tag(tag);
    l
}

/// No pool room is registered: every Z1 insert is `pool::room_apply`, which takes no reservation.
public fun share_request<C, L>(mut l: ShieldedLoan<C, L>) {
    l.check_version();
    l.set_state(loan::state_bidding());
    l.emit_updated();
    l.share();
}

/// reply A3 1f: a DRAFT cancelled in the transaction that opened it is shared CANCELLED,
/// so the collateral reclaim can reach it.
public fun share_cancelled<C, L>(l: ShieldedLoan<C, L>) {
    l.check_version();
    assert!(l.state() == loan::state_cancelled(), E_STATE);
    l.emit_updated();
    l.share();
}

/// The borrower's pass at any time, DRAFT included, or anyone with no pass once the settle window
/// has passed. A DRAFT lives only in the transaction that opened it, where the window is ahead.
public fun cancel<C, L>(l: &mut ShieldedLoan<C, L>, pass: Option<Membership>, clock: &Clock) {
    l.check_version();
    if (pass.is_some()) {
        let tag = borrower_pass(l, pass.destroy_some(), b"cancel", vector[]);
        assert!(tag == l.borrower_tag(), E_NOT_BORROWER);
    } else {
        pass.destroy_none();
        assert!(clock.timestamp_ms() > l.settle_by_ms(), E_WINDOW);
        assert!(l.state() == loan::state_bidding(), E_STATE);
    };
    l.cancel_bidding();
}

/// A1: the borrower's half of the stuck-round cancel. The 24 h gate is in the hook.
public fun cancel_stuck<C, L>(l: &mut ShieldedLoan<C, L>, pass: Membership, clock: &Clock) {
    l.check_version();
    let tag = borrower_pass(l, pass, b"cancel", vector[]);
    assert!(tag == l.borrower_tag(), E_NOT_BORROWER);
    l.cancel_stuck_round(clock);
}

/// Consumes `pass` against the loan's next action hash. The pass room is `id_of_key(loan_key)`.
public(package) fun borrower_pass<C, L>(
    l: &mut ShieldedLoan<C, L>,
    pass: Membership,
    kind: vector<u8>,
    args: vector<u8>,
): u256 {
    let action = l.next_action(kind, args);
    let (tag, room) = membership::consume_for_spend(pass, action);
    assert!(room == loan::id_of_key(l.loan_key()), E_PASS_ROOM);
    tag
}
