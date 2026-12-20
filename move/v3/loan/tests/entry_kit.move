/// Shared setup for the entry tests: Market<TCOLL, TLOAN>, one pool and fee config per coin, the
/// key registry, and a loan taken through the real entries up to BIDDING. The collateral is locked
/// through the `loan::lock_collateral` hook: the kind-16 entry needs real proofs.
#[test_only]
module essey_v3::entry_kit;

use essey_v3::collateral_tests::good_ct;
use essey_v3::loan::{Self, LoanW3, ShieldedLoan};
use essey_v3::refi;
use essey_v3::request;
use essey_v3::tcoll::TCOLL;
use essey_v3::tloan::TLOAN;
use essey_v3_config::fee_config::{Self, FeeAdminCap, FeeConfig};
use essey_v3_config::keys::{Self, KeyAdminCap, KeyRegistry};
use essey_v3_market::market::{Self, Market, MarketAdminCap, Registry};
use essey_v3_market::price::{Self, Reading};
use privacy_v3::membership::{Self, Membership};
use privacy_v3::pool::{Self, Pool, PoolAdminCap};
use std::unit_test::destroy;
use sui::bcs;
use sui::clock::{Self, Clock};
use sui::coin;
use sui::coin_registry;
use sui::hash::blake2b256;
use sui::test_scenario::{Self as ts, Scenario};
use sui::test_utils::create_one_time_witness;

public struct TestOracle has drop {}

const ADMIN: address = @0xA11CE;
const RELAYER: address = @0xE1A7;
const NOW: u64 = 1_794_000_000_000;
const KEY: u256 = 0x1234;
const TAG: u256 = 42;
const REQ: u256 = 555;
const COLL_COMMIT: u256 = 9;
/// One `loan::CLOSE_STEP_MS` after `NOW`, which is on the grid: the shortest window `loan::check_close` accepts.
const CLOSE_MS: u64 = 1_794_000_300_000;
const FUNDED: u64 = 1_000_000;
/// The loan coin's fee commit at open: the value R1's reclaim fixtures carried, kept so stored commits stay stable.
const FEE_COMMIT: u256 = 8053239955770672240667085973568598270694646809408386743777424529511476338958;

public fun fee_commit(): u256 { FEE_COMMIT }

public fun admin(): address { ADMIN }

public fun relayer(): address { RELAYER }

public fun now(): u64 { NOW }

public fun key(): u256 { KEY }

public fun tag(): u256 { TAG }

public fun req(): u256 { REQ }

public fun coll_commit(): u256 { COLL_COMMIT }

public fun close_ms(): u64 { CLOSE_MS }

public fun funded(): u64 { FUNDED }

public fun sealed(): vector<u8> { b"sealed" }

public fun memo(): vector<u8> { loan::memo_for_testing(0x4d) }

public fun enc(): vector<u8> { vector::tabulate!(128, |_| 0x11) }

public fun fee_enc(): vector<u8> { vector::tabulate!(128, |_| 0x33) }

public fun begin(): (Scenario, Clock) {
    let mut sc = ts::begin(ADMIN);
    let mut clock = clock::create_for_testing(sc.ctx());
    clock.set_for_testing(NOW);
    setup<TestOracle>(&mut sc, object::id_from_address(@0xFEED));
    (sc, clock)
}

/// The kit's world inside `sc`, with the market made for oracle witness `W` and price object `feed`.
/// The current transaction's sender must be `ADMIN`: the caps go to it.
public fun setup<W>(sc: &mut Scenario, feed: ID) {
    keys::init_for_testing(sc.ctx());
    fee_config::init_for_testing(sc.ctx());
    pool::init_for_testing(sc.ctx());
    market::init_for_testing(sc.ctx());
    sc.next_tx(ADMIN);
    let fee_cap = sc.take_from_sender<FeeAdminCap>();
    let pool_cap = sc.take_from_sender<PoolAdminCap>();
    let key_cap = sc.take_from_sender<KeyAdminCap>();
    let market_cap = sc.take_from_sender<MarketAdminCap>();
    fee_config::create<TLOAN>(&fee_cap, FEE_COMMIT, sc.ctx());
    fee_config::create<TCOLL>(&fee_cap, 1, sc.ctx());
    let mut reg = sc.take_shared<KeyRegistry>();
    keys::allow<LoanW3>(&key_cap, &mut reg);
    ts::return_shared(reg);
    sc.next_tx(ADMIN);
    let cfg_l = sc.take_shared<FeeConfig<TLOAN>>();
    let cfg_c = sc.take_shared<FeeConfig<TCOLL>>();
    pool::new_for_testing<TLOAN>(&pool_cap, &cfg_l, 0, 9, sc.ctx());
    pool::new_for_testing<TCOLL>(&pool_cap, &cfg_c, 0, 9, sc.ctx());
    ts::return_shared(cfg_l);
    ts::return_shared(cfg_c);
    sc.next_tx(ADMIN);
    let mut pool_l = sc.take_shared<Pool<TLOAN>>();
    let mut pool_c = sc.take_shared<Pool<TCOLL>>();
    let mut registry = sc.take_shared<Registry>();
    new_market_for<W>(sc, &market_cap, &mut registry, feed, object::id(&pool_c), object::id(&pool_l));
    ts::return_shared(registry);
    pool::allow_room<TLOAN, LoanW3>(&pool_cap, &mut pool_l);
    pool::allow_room<TCOLL, LoanW3>(&pool_cap, &mut pool_c);
    ts::return_shared(pool_l);
    ts::return_shared(pool_c);
    sc.return_to_sender(fee_cap);
    sc.return_to_sender(pool_cap);
    sc.return_to_sender(key_cap);
    sc.return_to_sender(market_cap);
    sc.next_tx(ADMIN);
}

public fun new_market(sc: &mut Scenario, cap: &MarketAdminCap, pool_c: ID, pool_l: ID) {
    let mut registry = sc.take_shared<Registry>();
    new_market_for<TestOracle>(sc, cap, &mut registry, object::id_from_address(@0xFEED), pool_c, pool_l);
    ts::return_shared(registry);
}

public fun new_market_for<W>(
    sc: &mut Scenario,
    cap: &MarketAdminCap,
    registry: &mut Registry,
    feed: ID,
    pool_c: ID,
    pool_l: ID,
) {
    let (i1, c1) = coin_registry::new_currency_with_otw(
        create_one_time_witness<TCOLL>(), 8, b"TCOLL".to_string(), b"c".to_string(), b"".to_string(),
        b"".to_string(), sc.ctx(),
    );
    let (tcoll, m1) = coin_registry::finalize_unwrap_for_testing(i1, sc.ctx());
    let (i2, c2) = coin_registry::new_currency_with_otw(
        create_one_time_witness<TLOAN>(), 6, b"TLOAN".to_string(), b"l".to_string(), b"".to_string(),
        b"".to_string(), sc.ctx(),
    );
    let (tloan, m2) = coin_registry::finalize_unwrap_for_testing(i2, sc.ctx());
    market::create<TCOLL, TLOAN, W>(
        cap, registry, &tcoll, &tloan, feed, pool_c, pool_l, 7_000,
        9_000, 500, 100, 50, sc.ctx(),
    );
    destroy(tcoll);
    destroy(tloan);
    destroy(c1);
    destroy(m1);
    destroy(c2);
    destroy(m2);
}

/// A §7.3: `bcs(req_commit) ‖ blake2b256(req_sealed) ‖ bcs(close_ms) ‖ market_id ‖
/// bcs(collateral_commit) ‖ memo()`, built here from the call arguments, not from `loan::open_args`.
public fun open_action(
    loan_key: u256,
    req_commit: u256,
    req_sealed: vector<u8>,
    close_ms: u64,
    market: ID,
    collateral_commit: u256,
): u256 {
    open_action_with_memo(loan_key, req_commit, req_sealed, close_ms, market, collateral_commit, memo())
}

public fun open_action_with_memo(
    loan_key: u256,
    req_commit: u256,
    req_sealed: vector<u8>,
    close_ms: u64,
    market: ID,
    collateral_commit: u256,
    memo: vector<u8>,
): u256 {
    let mut args = bcs::to_bytes(&req_commit);
    args.append(blake2b256(&req_sealed));
    args.append(bcs::to_bytes(&close_ms));
    args.append(market.to_bytes());
    args.append(bcs::to_bytes(&collateral_commit));
    args.append(memo);
    loan::action_hash(loan_key, 0, b"open", args)
}

public fun pass(tag: u256, room_key: u256, action: u256): Membership {
    membership::mint_for_testing(
        tag, loan::id_of_key(room_key), membership::domain_spend(), membership::role_member(),
        option::some(action), 0,
    )
}

/// The shared objects `new_request` and `share_request` take. A request is shared in the
/// transaction that creates it, and a shared object is taken once per transaction.
public struct Shared {
    reg: KeyRegistry,
    mkt: Market<TCOLL, TLOAN>,
    pool_l: Pool<TLOAN>,
    pool_c: Pool<TCOLL>,
    cfg_l: FeeConfig<TLOAN>,
    cfg_c: FeeConfig<TCOLL>,
}

public fun take(sc: &Scenario): Shared {
    let mkt = sc.take_shared<Market<TCOLL, TLOAN>>();
    let pool_l = sc.take_shared_by_id(mkt.pool_l());
    let pool_c = sc.take_shared_by_id(mkt.pool_c());
    let cfg_l = sc.take_shared_by_id(pool::fee_cfg_id(&pool_l));
    let cfg_c = sc.take_shared_by_id(pool::fee_cfg_id(&pool_c));
    Shared { reg: sc.take_shared(), mkt, pool_l, pool_c, cfg_l, cfg_c }
}

public fun give(s: Shared) {
    let Shared { reg, mkt, pool_l, pool_c, cfg_l, cfg_c } = s;
    ts::return_shared(cfg_l);
    ts::return_shared(cfg_c);
    ts::return_shared(reg);
    ts::return_shared(mkt);
    ts::return_shared(pool_l);
    ts::return_shared(pool_c);
}

public fun pool_l(s: &mut Shared): &mut Pool<TLOAN> { &mut s.pool_l }

public fun pool_c(s: &mut Shared): &mut Pool<TCOLL> { &mut s.pool_c }

/// The collateral pool and the market together: one call borrows both.
public fun coll_side(s: &mut Shared): (&mut Pool<TCOLL>, &Market<TCOLL, TLOAN>) { (&mut s.pool_c, &s.mkt) }

/// The collateral pool and its fee config together, for a deposit into it.
public fun coll_pool_and_cfg(s: &mut Shared): (&mut Pool<TCOLL>, &FeeConfig<TCOLL>) {
    (&mut s.pool_c, &s.cfg_c)
}

/// Both pools and the market together, for an entry that also takes the loan pool.
public fun both_sides(s: &mut Shared): (&mut Pool<TCOLL>, &mut Pool<TLOAN>, &Market<TCOLL, TLOAN>) {
    (&mut s.pool_c, &mut s.pool_l, &s.mkt)
}

public fun cfg_l(s: &mut Shared): &mut FeeConfig<TLOAN> { &mut s.cfg_l }

public fun cfg_c(s: &mut Shared): &mut FeeConfig<TCOLL> { &mut s.cfg_c }

public fun market(s: &Shared): &Market<TCOLL, TLOAN> { &s.mkt }

public fun market_mut(s: &mut Shared): &mut Market<TCOLL, TLOAN> { &mut s.mkt }

public fun reg(s: &Shared): &KeyRegistry { &s.reg }

public fun market_id(s: &Shared): ID { object::id(&s.mkt) }

/// `new_request` with every argument free, and the pass handed in.
public fun open_with(
    s: &mut Shared,
    clock: &Clock,
    pass: Membership,
    loan_key: u256,
    req_commit: u256,
    req_sealed: vector<u8>,
    close_ms: u64,
    collateral_commit: u256,
    ctx: &mut TxContext,
): ShieldedLoan<TCOLL, TLOAN> {
    open_with_memo(s, clock, pass, loan_key, req_commit, req_sealed, memo(), close_ms, collateral_commit, ctx)
}

public fun open_with_memo(
    s: &mut Shared,
    clock: &Clock,
    pass: Membership,
    loan_key: u256,
    req_commit: u256,
    req_sealed: vector<u8>,
    memo: vector<u8>,
    close_ms: u64,
    collateral_commit: u256,
    ctx: &mut TxContext,
): ShieldedLoan<TCOLL, TLOAN> {
    request::new_request(
        &mut s.reg, &s.mkt, &s.pool_l, &s.pool_c, &s.cfg_l, &s.cfg_c, pass, loan_key, req_commit,
        req_sealed, memo, close_ms, collateral_commit, clock, ctx,
    )
}

/// `open` for `KEY` with the caller's loan pool in place of the kit's.
public fun open_with_loan_pool(
    s: &mut Shared,
    pool_l: &Pool<TLOAN>,
    clock: &Clock,
    ctx: &mut TxContext,
): ShieldedLoan<TCOLL, TLOAN> {
    let pass = pass(TAG, KEY, open_action(KEY, REQ, sealed(), CLOSE_MS, market_id(s), COLL_COMMIT));
    request::new_request(
        &mut s.reg, &s.mkt, pool_l, &s.pool_c, &s.cfg_l, &s.cfg_c, pass, KEY, REQ, sealed(), memo(), CLOSE_MS,
        COLL_COMMIT, clock, ctx,
    )
}

public fun open_with_coll_pool(
    s: &mut Shared,
    pool_c: &Pool<TCOLL>,
    clock: &Clock,
    ctx: &mut TxContext,
): ShieldedLoan<TCOLL, TLOAN> {
    let pass = pass(TAG, KEY, open_action(KEY, REQ, sealed(), CLOSE_MS, market_id(s), COLL_COMMIT));
    request::new_request(
        &mut s.reg, &s.mkt, &s.pool_l, pool_c, &s.cfg_l, &s.cfg_c, pass, KEY, REQ, sealed(), memo(), CLOSE_MS,
        COLL_COMMIT, clock, ctx,
    )
}

public fun open_with_fee_config(
    s: &mut Shared,
    cfg: &FeeConfig<TLOAN>,
    clock: &Clock,
    ctx: &mut TxContext,
): ShieldedLoan<TCOLL, TLOAN> {
    let pass = pass(TAG, KEY, open_action(KEY, REQ, sealed(), CLOSE_MS, market_id(s), COLL_COMMIT));
    request::new_request(
        &mut s.reg, &s.mkt, &s.pool_l, &s.pool_c, cfg, &s.cfg_c, pass, KEY, REQ, sealed(), memo(), CLOSE_MS,
        COLL_COMMIT, clock, ctx,
    )
}

public fun open_with_coll_fee_config(
    s: &mut Shared,
    cfg_c: &FeeConfig<TCOLL>,
    clock: &Clock,
    ctx: &mut TxContext,
): ShieldedLoan<TCOLL, TLOAN> {
    let pass = pass(TAG, KEY, open_action(KEY, REQ, sealed(), CLOSE_MS, market_id(s), COLL_COMMIT));
    request::new_request(
        &mut s.reg, &s.mkt, &s.pool_l, &s.pool_c, &s.cfg_l, cfg_c, pass, KEY, REQ, sealed(), memo(), CLOSE_MS,
        COLL_COMMIT, clock, ctx,
    )
}

public fun open(s: &mut Shared, clock: &Clock, loan_key: u256, ctx: &mut TxContext): ShieldedLoan<TCOLL, TLOAN> {
    let action = open_action(loan_key, REQ, sealed(), CLOSE_MS, market_id(s), COLL_COMMIT);
    let pass = pass(TAG, loan_key, action);
    open_with(s, clock, pass, loan_key, REQ, sealed(), CLOSE_MS, COLL_COMMIT, ctx)
}

public fun open_locked(
    s: &mut Shared,
    clock: &Clock,
    loan_key: u256,
    ctx: &mut TxContext,
): ShieldedLoan<TCOLL, TLOAN> {
    let mut l = open(s, clock, loan_key, ctx);
    l.lock_collateral(COLL_COMMIT, good_ct(loan_key, 0));
    l
}

/// DRAFT, collateral locked through the hook, then `share_request`. Returns the shared loan.
public fun bidding(sc: &mut Scenario, clock: &Clock, loan_key: u256): ShieldedLoan<TCOLL, TLOAN> {
    let mut s = take(sc);
    let l = open_locked(&mut s, clock, loan_key, sc.ctx());
    request::share_request(l);
    give(s);
    sc.next_tx(ADMIN);
    sc.take_shared<ShieldedLoan<TCOLL, TLOAN>>()
}

public fun cancel_pass(tag: u256, loan_key: u256): Option<Membership> {
    option::some(pass(tag, loan_key, loan::action_hash(loan_key, 1, b"cancel", vector[])))
}

/// `refi::open_refi` with the borrower's pass at the loan's next nonce: REFI_BIDDING, round r+1 OPEN.
public fun open_refi(l: &mut ShieldedLoan<TCOLL, TLOAN>, req_commit: u256, close_ms: u64, clock: &Clock) {
    let args = refi::open_refi_args(l.id(), l.pool_l(), req_commit, &vector[], &memo(), close_ms);
    let action = loan::action_hash(l.loan_key(), l.nonce_for_testing(), b"refi", args);
    let pass = pass(TAG, l.loan_key(), action);
    refi::open_refi(l, pass, req_commit, vector[], memo(), close_ms, clock);
}

/// `open_refi` at the shortest close from the clock.
public fun refi(sc: &mut Scenario, clock: &Clock, l: &mut ShieldedLoan<TCOLL, TLOAN>, req_commit: u256) {
    sc.next_tx(ADMIN);
    let close_ms = loan::close_after_for_testing(clock.timestamp_ms(), 1);
    open_refi(l, req_commit, close_ms, clock);
    sc.next_tx(ADMIN);
}

/// `refi::cancel_refi` with the borrower's pass at the loan's next nonce: ACTIVE, the round CANCELLED.
public fun cancel_refi(sc: &mut Scenario, clock: &Clock, l: &mut ShieldedLoan<TCOLL, TLOAN>) {
    sc.next_tx(ADMIN);
    let args = refi::cancel_refi_args(l.id(), l.pool_l());
    let action = loan::action_hash(l.loan_key(), l.nonce_for_testing(), b"cancel_refi", args);
    let pass = option::some(pass(TAG, l.loan_key(), action));
    refi::cancel_refi(l, pass, clock);
    sc.next_tx(ADMIN);
}

/// Funds the pool of `T` through one stubbed deposit, so it can pay a relayer fee.
public fun fund<T>(sc: &mut Scenario, clock: &Clock) {
    let mut pool = sc.take_shared<Pool<T>>();
    let cfg = sc.take_shared_by_id<FeeConfig<T>>(pool::fee_cfg_id(&pool));
    pool::enable_stub_for_testing(&mut pool);
    pool::allow_amount_for_testing(&mut pool, FUNDED);
    pool::deposit<T>(
        &mut pool, &cfg, coin::mint_for_testing<T>(FUNDED, sc.ctx()), vector[1], 5, 6, 1, 2, 3,
        cfg.commit(), enc(), enc(), clock, sc.ctx(),
    );
    pool::disable_stub_for_testing(&mut pool);
    ts::return_shared(pool);
    ts::return_shared(cfg);
    sc.next_tx(ADMIN);
}

/// Four distinct 128-byte ciphertexts, in leaf order.
public fun encs4(): vector<vector<u8>> { vector::tabulate!(4, |i| vector::tabulate!(128, |_| (0x40 + i) as u8)) }

/// A reading from the oracle witness and feed the kit's market was created with, published now.
public fun reading(spot: u64, ema: u64, expo: u64, clock: &Clock): Reading {
    reading_published(spot, ema, expo, clock.timestamp_ms() / 1000, clock)
}

/// `reading` with spot and EMA published at `publish_s`.
public fun reading_published(spot: u64, ema: u64, expo: u64, publish_s: u64, clock: &Clock): Reading {
    reading_of(object::id_from_address(@0xFEED), spot, ema, expo, publish_s, clock)
}

/// `reading_published` from feed `feed` of the kit's oracle.
public fun reading_of(feed: ID, spot: u64, ema: u64, expo: u64, publish_s: u64, clock: &Clock): Reading {
    price::new(TestOracle {}, feed, false, spot, 0, publish_s, false, ema, 0, publish_s, true, expo, clock)
}

public fun finish(sc: Scenario, clock: Clock) {
    clock.destroy_for_testing();
    sc.end();
}
