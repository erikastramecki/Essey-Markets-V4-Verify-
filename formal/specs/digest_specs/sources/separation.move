/// D2 for all 15 tagged hash inputs at once: any two of them differ in length or in their first element, for
/// every choice of arguments. Five are outside the loan package: the four pool inputs and the membership context.
/// `dep`, `out`, `js`, `js2` and `mctx` hold the arguments of those five, in order. `pool_rows` is taken under each
/// of the two tags the loan package passes it (action.move:631, :632). The second and third inputs of
/// `inner_digest` and the two node hashes start with no tag and are left out (`inner`, `pairs`).
module essey_v4_digest_specs::separation;

use essey_v4::domains;
use essey_v4_digest_specs::{builders, inner, membership_ctx, pool_builders};

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

#[ext(pure)]
fun apart(a: &vector<u256>, b: &vector<u256>): bool { a.length() != b.length() || a[0] != b[0] }

#[mode(spec), ext(spec(prove))]
fun separation_spec(
    dep: &vector<u256>,
    out: &vector<u256>,
    js: &vector<u256>,
    js2: &vector<u256>,
    mctx: &vector<u256>,
    market: ID,
    pool_l: ID,
    pool_c: ID,
    fee_commit_l: u256,
    cfg_ver_l: u64,
    fee_commit_c: u256,
    cfg_ver_c: u64,
    liq_bps: u64,
    bonus_bps: u64,
    keeper_liq_bps: u64,
    keeper_default_bps: u64,
    c_dec: u8,
    l_dec: u8,
    hb_gap_s: u64,
    p_down: u64,
    p_up_spot: u64,
    p_up_ema: u64,
    floors: &vector<u64>,
    expo: u8,
    venue1: u256,
    now_s1: u64,
    grid_start_s1: u64,
    h_px1: u256,
    h_market1: u256,
    ltv_now1: u64,
    ext1: u256,
    slot1: u256,
    keeper_x1: u256,
    keeper_y1: u256,
    h11: u256,
    venue2: u256,
    h_px2: u256,
    h_market2: u256,
    ltv_now2: u64,
    h_dir_ab: u256,
    h_dir_ba: u256,
    now_s3: u64,
    grid_start_s3: u64,
    ext3: u256,
    slot3: u256,
    keeper_x3: u256,
    keeper_y3: u256,
    h13: u256,
    fault_root: u256,
    root_l: u256,
    nulls_l: &vector<u256>,
    leaves_l: &vector<u256>,
    root_c: u256,
    nulls_c: &vector<u256>,
    leaves_c: &vector<u256>,
    d: &vector<u256>,
    c1: &vector<u256>,
) {
    let in_dep = pool_builders::h_ctx_dep_input(dep[0], dep[1], dep[2], dep[3], dep[4], dep[5], dep[6]);
    let in_out = pool_builders::h_out_js_input(out[0], out[1], out[2], out[3]);
    let in_js = pool_builders::h_ctx_js_input(js[0], js[1], js[2], js[3], js[4], js[5], js[6], js[7]);
    let in_js2 = pool_builders::h_ctx_js2_input(
        js2[0], js2[1], js2[2], js2[3], js2[4], js2[5], js2[6], js2[7], js2[8], js2[9], js2[10],
    );
    let in_mctx = membership_ctx::context_input(mctx[0], mctx[1], mctx[2], mctx[3], mctx[4]);
    let in_venue = builders::venue_input(market, pool_l, pool_c);
    let in_cfg = builders::market_cfg_input(
        fee_commit_l, cfg_ver_l, fee_commit_c, cfg_ver_c, liq_bps, bonus_bps, keeper_liq_bps, keeper_default_bps,
        c_dec, l_dec, hb_gap_s,
    );
    let in_prices = builders::prices_input(p_down, p_up_spot, p_up_ema, floors, expo);
    let in_ctx = builders::ctx_input(
        venue1, now_s1, grid_start_s1, h_px1, h_market1, ltv_now1, ext1, slot1, keeper_x1, keeper_y1, h11,
    );
    let in_dir = builders::dir_input(venue2, h_px2, h_market2, ltv_now2);
    let in_ctx2 = builders::ctx2_input(
        h_dir_ab, h_dir_ba, now_s3, grid_start_s3, ext3, slot3, keeper_x3, keeper_y3, h13, fault_root,
    );
    let in_rows_l = builders::pool_rows_input(domains::dom_v4l(), root_l, nulls_l, leaves_l);
    let in_rows_c = builders::pool_rows_input(domains::dom_v4c(), root_c, nulls_c, leaves_c);
    let in_delivery = builders::delivery_input(d);
    let in_inner_a = inner::inner_a_input(c1);
    ensures(apart(&in_dep, &in_out));
    ensures(apart(&in_dep, &in_js));
    ensures(apart(&in_dep, &in_js2));
    ensures(apart(&in_dep, &in_mctx));
    ensures(apart(&in_dep, &in_venue));
    ensures(apart(&in_dep, &in_cfg));
    ensures(apart(&in_dep, &in_prices));
    ensures(apart(&in_dep, &in_ctx));
    ensures(apart(&in_dep, &in_dir));
    ensures(apart(&in_dep, &in_ctx2));
    ensures(apart(&in_dep, &in_rows_l));
    ensures(apart(&in_dep, &in_rows_c));
    ensures(apart(&in_dep, &in_delivery));
    ensures(apart(&in_dep, &in_inner_a));
    ensures(apart(&in_out, &in_js));
    ensures(apart(&in_out, &in_js2));
    ensures(apart(&in_out, &in_mctx));
    ensures(apart(&in_out, &in_venue));
    ensures(apart(&in_out, &in_cfg));
    ensures(apart(&in_out, &in_prices));
    ensures(apart(&in_out, &in_ctx));
    ensures(apart(&in_out, &in_dir));
    ensures(apart(&in_out, &in_ctx2));
    ensures(apart(&in_out, &in_rows_l));
    ensures(apart(&in_out, &in_rows_c));
    ensures(apart(&in_out, &in_delivery));
    ensures(apart(&in_out, &in_inner_a));
    ensures(apart(&in_js, &in_js2));
    ensures(apart(&in_js, &in_mctx));
    ensures(apart(&in_js, &in_venue));
    ensures(apart(&in_js, &in_cfg));
    ensures(apart(&in_js, &in_prices));
    ensures(apart(&in_js, &in_ctx));
    ensures(apart(&in_js, &in_dir));
    ensures(apart(&in_js, &in_ctx2));
    ensures(apart(&in_js, &in_rows_l));
    ensures(apart(&in_js, &in_rows_c));
    ensures(apart(&in_js, &in_delivery));
    ensures(apart(&in_js, &in_inner_a));
    ensures(apart(&in_js2, &in_mctx));
    ensures(apart(&in_js2, &in_venue));
    ensures(apart(&in_js2, &in_cfg));
    ensures(apart(&in_js2, &in_prices));
    ensures(apart(&in_js2, &in_ctx));
    ensures(apart(&in_js2, &in_dir));
    ensures(apart(&in_js2, &in_ctx2));
    ensures(apart(&in_js2, &in_rows_l));
    ensures(apart(&in_js2, &in_rows_c));
    ensures(apart(&in_js2, &in_delivery));
    ensures(apart(&in_js2, &in_inner_a));
    ensures(apart(&in_mctx, &in_venue));
    ensures(apart(&in_mctx, &in_cfg));
    ensures(apart(&in_mctx, &in_prices));
    ensures(apart(&in_mctx, &in_ctx));
    ensures(apart(&in_mctx, &in_dir));
    ensures(apart(&in_mctx, &in_ctx2));
    ensures(apart(&in_mctx, &in_rows_l));
    ensures(apart(&in_mctx, &in_rows_c));
    ensures(apart(&in_mctx, &in_delivery));
    ensures(apart(&in_mctx, &in_inner_a));
    ensures(apart(&in_venue, &in_cfg));
    ensures(apart(&in_venue, &in_prices));
    ensures(apart(&in_venue, &in_ctx));
    ensures(apart(&in_venue, &in_dir));
    ensures(apart(&in_venue, &in_ctx2));
    ensures(apart(&in_venue, &in_rows_l));
    ensures(apart(&in_venue, &in_rows_c));
    ensures(apart(&in_venue, &in_delivery));
    ensures(apart(&in_venue, &in_inner_a));
    ensures(apart(&in_cfg, &in_prices));
    ensures(apart(&in_cfg, &in_ctx));
    ensures(apart(&in_cfg, &in_dir));
    ensures(apart(&in_cfg, &in_ctx2));
    ensures(apart(&in_cfg, &in_rows_l));
    ensures(apart(&in_cfg, &in_rows_c));
    ensures(apart(&in_cfg, &in_delivery));
    ensures(apart(&in_cfg, &in_inner_a));
    ensures(apart(&in_prices, &in_ctx));
    ensures(apart(&in_prices, &in_dir));
    ensures(apart(&in_prices, &in_ctx2));
    ensures(apart(&in_prices, &in_rows_l));
    ensures(apart(&in_prices, &in_rows_c));
    ensures(apart(&in_prices, &in_delivery));
    ensures(apart(&in_prices, &in_inner_a));
    ensures(apart(&in_ctx, &in_dir));
    ensures(apart(&in_ctx, &in_ctx2));
    ensures(apart(&in_ctx, &in_rows_l));
    ensures(apart(&in_ctx, &in_rows_c));
    ensures(apart(&in_ctx, &in_delivery));
    ensures(apart(&in_ctx, &in_inner_a));
    ensures(apart(&in_dir, &in_ctx2));
    ensures(apart(&in_dir, &in_rows_l));
    ensures(apart(&in_dir, &in_rows_c));
    ensures(apart(&in_dir, &in_delivery));
    ensures(apart(&in_dir, &in_inner_a));
    ensures(apart(&in_ctx2, &in_rows_l));
    ensures(apart(&in_ctx2, &in_rows_c));
    ensures(apart(&in_ctx2, &in_delivery));
    ensures(apart(&in_ctx2, &in_inner_a));
    ensures(apart(&in_rows_l, &in_rows_c));
    ensures(apart(&in_rows_l, &in_delivery));
    ensures(apart(&in_rows_l, &in_inner_a));
    ensures(apart(&in_rows_c, &in_delivery));
    ensures(apart(&in_rows_c, &in_inner_a));
    ensures(apart(&in_delivery, &in_inner_a));
}
