/// V2 market parameters. `valid` is `market::validate` as a predicate: `liq <= 9000`, `bonus <= 1500`, both keeper
/// rates at most `bonus`, and `ltv + 2000 <= liq` unless `ltv` is 0. `create` and `propose` return only for valid
/// parameters. `propose` and `cancel` keep a market whose live and pending parameters are valid in that state.
/// `commit` returns only for a pending proposal whose time has come. That `commit` installs that proposal and keeps
/// the market valid is proved in `lean/Proofs/ParamsFacts.lean` over every element the pending `Option` holds: the
/// Lean model of `Option` is a vector, and nothing in it says the vector has at most one element.
module essey_v4_price_specs::params;

use essey_v3_market::market::{Self, Market, MarketAdminCap, Registry};
use sui::clock::Clock;
use sui::coin_registry::Currency;

#[mode(spec), ext(spec_only)]
use prover::prover::{ensures, requires};

#[ext(pure)]
public fun valid(ltv_bps: u64, liq_bps: u64, bonus_bps: u64, keeper_liq_bps: u64, keeper_default_bps: u64): bool {
    liq_bps <= 9000 && bonus_bps <= 1500 && keeper_liq_bps <= bonus_bps && keeper_default_bps <= bonus_bps
        && (ltv_bps == 0 || (ltv_bps as u128) + 2000 <= (liq_bps as u128))
}

#[ext(pure)]
public fun market_valid<C, L>(m: &Market<C, L>): bool {
    let (ltv, liq, bonus, keeper_liq, keeper_default) = m.params();
    let (has, p_ltv, p_liq, p_bonus, p_keeper_liq, p_keeper_default, _) = m.pending();
    valid(ltv, liq, bonus, keeper_liq, keeper_default)
        && (!has || valid(p_ltv, p_liq, p_bonus, p_keeper_liq, p_keeper_default))
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v3_market::market::create))]
fun create_spec<C, L, W>(
    admin: &MarketAdminCap,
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
    market::create<C, L, W>(
        admin, registry, c_currency, l_currency, feed_id, pool_c, pool_l, ltv_bps, liq_bps, bonus_bps, keeper_liq_bps,
        keeper_default_bps, ctx,
    );
    ensures(ltv_bps > 0 && valid(ltv_bps, liq_bps, bonus_bps, keeper_liq_bps, keeper_default_bps));
    ensures(pool_c != pool_l);
    ensures(c_currency.decimals() <= 18 && l_currency.decimals() <= 18);
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v3_market::market::propose))]
fun propose_spec<C, L>(
    admin: &MarketAdminCap,
    m: &mut Market<C, L>,
    ltv_bps: u64,
    liq_bps: u64,
    bonus_bps: u64,
    keeper_liq_bps: u64,
    keeper_default_bps: u64,
    clock: &Clock,
) {
    requires(market_valid(m));
    let (ltv0, liq0, bonus0, keeper_liq0, keeper_default0) = m.params();
    market::propose(admin, m, ltv_bps, liq_bps, bonus_bps, keeper_liq_bps, keeper_default_bps, clock);
    let (ltv1, liq1, bonus1, keeper_liq1, keeper_default1) = m.params();
    let (has, p_ltv, p_liq, p_bonus, p_keeper_liq, p_keeper_default, at_ms) = m.pending();
    ensures(valid(ltv_bps, liq_bps, bonus_bps, keeper_liq_bps, keeper_default_bps));
    ensures(
        ltv1 == ltv0 && liq1 == liq0 && bonus1 == bonus0 && keeper_liq1 == keeper_liq0
            && keeper_default1 == keeper_default0,
    );
    ensures(
        has && p_ltv == ltv_bps && p_liq == liq_bps && p_bonus == bonus_bps && p_keeper_liq == keeper_liq_bps
            && p_keeper_default == keeper_default_bps,
    );
    ensures((at_ms as u128) == (clock.timestamp_ms() as u128) + 172_800_000);
    ensures(market_valid(m));
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v3_market::market::commit))]
fun commit_spec<C, L>(admin: &MarketAdminCap, m: &mut Market<C, L>, clock: &Clock) {
    let (had, _, _, _, _, _, at_ms) = m.pending();
    market::commit(admin, m, clock);
    ensures(had && clock.timestamp_ms() >= at_ms);
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v3_market::market::cancel))]
fun cancel_spec<C, L>(admin: &MarketAdminCap, m: &mut Market<C, L>) {
    requires(market_valid(m));
    let (ltv0, liq0, bonus0, keeper_liq0, keeper_default0) = m.params();
    market::cancel(admin, m);
    let (ltv1, liq1, bonus1, keeper_liq1, keeper_default1) = m.params();
    let (has, _, _, _, _, _, _) = m.pending();
    ensures(
        ltv1 == ltv0 && liq1 == liq0 && bonus1 == bonus0 && keeper_liq1 == keeper_liq0
            && keeper_default1 == keeper_default0,
    );
    ensures(!has);
    ensures(market_valid(m));
}

#[mode(spec), ext(spec(prove, target = essey_v3_market::market::keeper_bps))]
fun keeper_bps_spec<C, L>(m: &Market<C, L>, mode: u8): u64 {
    let bps = market::keeper_bps(m, mode);
    ensures(
        bps == if (mode == 4 || mode == 7) m.keeper_liq_bps() else if (mode == 5) m.keeper_default_bps() else 0,
    );
    bps
}
