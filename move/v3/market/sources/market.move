/// Risk terms for collateral C against loan coin L, one market per pair in each Registry.
///   value = amount * price * 10^dec(L) / (10^dec(C) * 10^expo), rounded down.
/// The quotient is u256. It is not saturated to u64 before a comparison (B §5.4).
/// Decimals and the price exponent cap at 18 (D-B6). Keeper bps sit next to bonus_bps (E-23).
/// No events: the V3 census is §2.10 (E-37). Parameter changes still wait out the two-day timelock.
module essey_v3_market::market;

use essey_v3_market::price::Reading;
use std::type_name::{Self, TypeName};
use sui::clock::Clock;
use sui::coin_registry::Currency;
use sui::dynamic_field as df;

const E_MARKET_EXISTS: u64 = 45_005;
const E_BAD_PARAMS: u64 = 45_006;
const E_NO_PENDING: u64 = 45_007;
const E_TIMELOCK: u64 = 45_008;
const E_WRONG_FEED: u64 = 45_009;
const E_DEPRECATION_ORDER: u64 = 45_010;
const E_SAME_COIN: u64 = 45_011;

const BPS: u64 = 10_000;
const MIN_RISK_GAP_BPS: u64 = 2_000;
const MAX_LIQ_BPS: u64 = 9_000;
const MAX_BONUS_BPS: u64 = 1_500;
const PARAM_TIMELOCK_MS: u64 = 2 * 86_400_000;
const LTV_CAP: u64 = BPS * BPS;
const MAX_DECIMALS: u8 = 18;

/// B §6.4. Liquidation owns the 43_xxx aborts; these predicates only answer the math.
const PRICE_SLACK_BPS: u64 = 50;

const MODE_LIQUIDATE: u8 = 4;
const MODE_DEFAULT: u8 = 5;
const MODE_FAULT: u8 = 7;

public struct Registry has key { id: UID }

public struct MarketAdminCap has key, store { id: UID }

public struct PairKey<phantom C, phantom L> has copy, drop, store {}

public struct Params has copy, drop, store {
    ltv_bps: u64,
    liq_bps: u64,
    bonus_bps: u64,
    keeper_liq_bps: u64,
    keeper_default_bps: u64,
}

public struct Market<phantom C, phantom L> has key {
    id: UID,
    params: Params,
    pending: Option<Params>,
    effective_at_ms: u64,
    c_decimals: u8,
    l_decimals: u8,
    oracle: TypeName,
    feed_id: ID,
    pool_c: ID,
    pool_l: ID,
}

fun init(ctx: &mut TxContext) {
    transfer::share_object(Registry { id: object::new(ctx) });
    transfer::public_transfer(MarketAdminCap { id: object::new(ctx) }, ctx.sender());
}

/// Decision E2: V4 keeps its markets on its own pools, so it needs a Registry where its pairs are still free.
public fun new_registry(_admin: &MarketAdminCap, ctx: &mut TxContext) {
    transfer::share_object(Registry { id: object::new(ctx) });
}

/// W is the oracle package's witness type. `feed_id` is the price object that oracle reads.
/// `pool::new` can run twice for one coin, so the pair's pools are pinned by id. Nothing here can
/// check that `pool_c` and `pool_l` name a `Pool<C>` and a `Pool<L>`: the admin is trusted for it.
public fun create<C, L, W>(
    _admin: &MarketAdminCap,
    registry: &mut Registry,
    c_currency: &Currency<C>,
    l_currency: &Currency<L>,
    feed_id: ID,
    pool_c: ID,
    pool_l: ID,
    ltv_bps: u64,
    liq_bps: u64,
    bonus_bps: u64,
    keeper_liq_bps: u64,
    keeper_default_bps: u64,
    ctx: &mut TxContext,
) {
    assert!(type_name::with_original_ids<C>() != type_name::with_original_ids<L>(), E_SAME_COIN);
    assert!(pool_c != pool_l, E_SAME_COIN);
    assert!(!df::exists(&registry.id, PairKey<C, L> {}), E_MARKET_EXISTS);
    assert!(ltv_bps > 0, E_BAD_PARAMS);
    assert!(c_currency.decimals() <= MAX_DECIMALS && l_currency.decimals() <= MAX_DECIMALS, E_BAD_PARAMS);
    let params = Params { ltv_bps, liq_bps, bonus_bps, keeper_liq_bps, keeper_default_bps };
    validate(&params);
    let oracle = type_name::with_original_ids<W>();
    let market = Market<C, L> {
        id: object::new(ctx),
        params,
        pending: option::none(),
        effective_at_ms: 0,
        c_decimals: c_currency.decimals(),
        l_decimals: l_currency.decimals(),
        oracle,
        feed_id,
        pool_c,
        pool_l,
    };
    df::add(&mut registry.id, PairKey<C, L> {}, object::id(&market));
    transfer::share_object(market);
}

public fun propose<C, L>(
    _admin: &MarketAdminCap,
    m: &mut Market<C, L>,
    ltv_bps: u64,
    liq_bps: u64,
    bonus_bps: u64,
    keeper_liq_bps: u64,
    keeper_default_bps: u64,
    clock: &Clock,
) {
    let params = Params { ltv_bps, liq_bps, bonus_bps, keeper_liq_bps, keeper_default_bps };
    validate(&params);
    m.pending = option::some(params);
    m.effective_at_ms = clock.timestamp_ms() + PARAM_TIMELOCK_MS;
}

public fun commit<C, L>(_admin: &MarketAdminCap, m: &mut Market<C, L>, clock: &Clock) {
    assert!(m.pending.is_some(), E_NO_PENDING);
    assert!(clock.timestamp_ms() >= m.effective_at_ms, E_TIMELOCK);
    let p = m.pending.extract();
    assert!(p.liq_bps >= MIN_RISK_GAP_BPS || m.params.ltv_bps == 0, E_DEPRECATION_ORDER);
    m.params = p;
}

public fun cancel<C, L>(_admin: &MarketAdminCap, m: &mut Market<C, L>) {
    assert!(m.pending.is_some(), E_NO_PENDING);
    m.pending = option::none();
}

public fun assert_reading<C, L>(m: &Market<C, L>, r: &Reading) {
    assert!(r.oracle() == m.oracle && r.feed_id() == m.feed_id, E_WRONG_FEED);
}

/// Collateral value at `price`, in L's base units. Exact u256 quotient, no u64 cap.
public fun value_at<C, L>(m: &Market<C, L>, amount: u64, price: u64, expo: u8): u256 {
    let num = (amount as u256) * (price as u256) * pow10(m.l_decimals);
    num / (pow10(m.c_decimals) * pow10(expo))
}

/// The lower of spot and EMA: a borrow never counts a spike the average has not seen.
public fun borrow_value<C, L>(m: &Market<C, L>, r: &Reading, amount: u64): u256 {
    m.assert_reading(r);
    value_at(m, amount, r.spot().min(r.ema()), r.expo())
}

/// Debt as a share of collateral at borrow_value, rounded up. The ratio caps at LTV_CAP.
/// The value in the division is the exact u256, including when that value exceeds u64.
public fun ltv_bps<C, L>(m: &Market<C, L>, r: &Reading, amount: u64, debt: u64): u64 {
    let value = borrow_value(m, r, amount);
    if (value == 0) return LTV_CAP;
    let ltv = ((debt as u256) * (BPS as u256) + value - 1) / value;
    if (ltv > (LTV_CAP as u256)) LTV_CAP else (ltv as u64)
}

/// Liquidatable only when the debt is over the line at spot and at EMA.
public fun is_underwater<C, L>(m: &Market<C, L>, r: &Reading, amount: u64, debt: u64): bool {
    m.assert_reading(r);
    over_line(m, value_at(m, amount, r.spot(), r.expo()), debt)
        && over_line(m, value_at(m, amount, r.ema(), r.expo()), debt)
}

/// Worth less than the debt at both prices. The floor is the higher exact value.
public fun insolvency_floor<C, L>(m: &Market<C, L>, r: &Reading, amount: u64, debt: u64): (bool, u256) {
    m.assert_reading(r);
    let at_spot = value_at(m, amount, r.spot(), r.expo());
    let at_ema = value_at(m, amount, r.ema(), r.expo());
    (at_spot < (debt as u256) && at_ema < (debt as u256), at_spot.max(at_ema))
}

/// Units of C worth `value` of L at spot, rounded down. Exact u256, no u64 cap.
public fun collateral_for<C, L>(m: &Market<C, L>, r: &Reading, value: u256): u256 {
    m.assert_reading(r);
    let num = value * pow10(m.c_decimals) * pow10(r.expo());
    num / ((r.spot() as u256) * pow10(m.l_decimals))
}

public fun params<C, L>(m: &Market<C, L>): (u64, u64, u64, u64, u64) {
    (m.params.ltv_bps, m.params.liq_bps, m.params.bonus_bps, m.params.keeper_liq_bps, m.params.keeper_default_bps)
}

public fun ltv_limit<C, L>(m: &Market<C, L>): u64 { m.params.ltv_bps }

public fun bonus_bps<C, L>(m: &Market<C, L>): u64 { m.params.bonus_bps }

public fun keeper_liq_bps<C, L>(m: &Market<C, L>): u64 { m.params.keeper_liq_bps }

public fun keeper_default_bps<C, L>(m: &Market<C, L>): u64 { m.params.keeper_default_bps }

/// LIQUIDATE (4) and FAULT (7) use the liquidation keeper rate. DEFAULT (5) uses the other. Every other mode is 0.
public fun keeper_bps<C, L>(m: &Market<C, L>, mode: u8): u64 {
    if (mode == MODE_LIQUIDATE || mode == MODE_FAULT) m.params.keeper_liq_bps
    else if (mode == MODE_DEFAULT) m.params.keeper_default_bps
    else 0
}

/// (has_pending, ltv, liq, bonus, keeper_liq, keeper_default, effective_at_ms)
public fun pending<C, L>(m: &Market<C, L>): (bool, u64, u64, u64, u64, u64, u64) {
    if (m.pending.is_none()) return (false, 0, 0, 0, 0, 0, 0);
    let p = m.pending.borrow();
    (true, p.ltv_bps, p.liq_bps, p.bonus_bps, p.keeper_liq_bps, p.keeper_default_bps, m.effective_at_ms)
}

public fun oracle_of<C, L>(m: &Market<C, L>): (TypeName, ID) { (m.oracle, m.feed_id) }

public fun decimals<C, L>(m: &Market<C, L>): (u8, u8) { (m.c_decimals, m.l_decimals) }

public fun pool_c<C, L>(m: &Market<C, L>): ID { m.pool_c }

public fun pool_l<C, L>(m: &Market<C, L>): ID { m.pool_l }

public fun timelock_ms(): u64 { PARAM_TIMELOCK_MS }

public fun max_decimals(): u8 { MAX_DECIMALS }

public fun price_slack_bps(): u64 { PRICE_SLACK_BPS }

public fun mode_liquidate(): u8 { MODE_LIQUIDATE }

public fun mode_default(): u8 { MODE_DEFAULT }

public fun mode_fault(): u8 { MODE_FAULT }

public fun expo_matches(r: &Reading, expo: u8): bool { r.expo() == expo }

/// LIQUIDATE, DEFAULT, and FAULT. The claim may sit at most 0.5% above the live price, and not below it.
public fun liquidate_price_ok(r: &Reading, p_spot: u64, p_ema: u64): bool {
    in_up_window(r.spot(), p_spot) && in_up_window(r.ema(), p_ema)
}

/// OPEN. One price, at most 0.5% under min(spot, ema), and not above it.
public fun open_price_ok(r: &Reading, p_spot: u64, p_ema: u64): bool {
    if (p_spot != p_ema) return false;
    let live = r.spot().min(r.ema());
    let lo = ((live as u128) * ((BPS - PRICE_SLACK_BPS) as u128) / (BPS as u128)) as u64;
    p_spot >= lo && p_spot <= live
}

/// TOPUP and RELEASE name no reading. The claim is a zero price at exponent 0.
public fun flat_price_ok(p_spot: u64, p_ema: u64, expo: u8): bool {
    p_spot == 0 && p_ema == 0 && expo == 0
}

#[test_only]
public fun init_for_testing(ctx: &mut TxContext) { init(ctx) }

#[test_only]
public fun codes_for_testing(): (u64, u64, u64, u64, u64, u64, u64) {
    (E_MARKET_EXISTS, E_BAD_PARAMS, E_NO_PENDING, E_TIMELOCK, E_WRONG_FEED, E_DEPRECATION_ORDER, E_SAME_COIN)
}

fun validate(p: &Params) {
    assert!(p.liq_bps <= MAX_LIQ_BPS && p.bonus_bps <= MAX_BONUS_BPS, E_BAD_PARAMS);
    assert!(p.keeper_liq_bps <= p.bonus_bps && p.keeper_default_bps <= p.bonus_bps, E_BAD_PARAMS);
    if (p.ltv_bps != 0) {
        assert!((p.ltv_bps as u128) + (MIN_RISK_GAP_BPS as u128) <= (p.liq_bps as u128), E_BAD_PARAMS);
    };
}

fun over_line<C, L>(m: &Market<C, L>, value: u256, debt: u64): bool {
    (debt as u256) * (BPS as u256) > value * (m.params.liq_bps as u256)
}

fun in_up_window(live: u64, claimed: u64): bool {
    if (claimed < live) return false;
    let hi = (live as u128) * ((BPS + PRICE_SLACK_BPS) as u128) / (BPS as u128);
    (claimed as u128) <= hi
}

fun pow10(e: u8): u256 { std::u256::pow(10, e) }
