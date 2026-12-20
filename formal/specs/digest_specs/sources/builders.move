/// D2 and D3 (hash inputs). Each loan digest is Poseidon over one vector; `<name>_input` writes that vector out
/// with its tag as a literal. `<name>_spec` says the digest hashes exactly that vector, how long it is and which
/// tag comes first. `<name>_bound_spec` says equal vectors have equal arguments, so a change to any bound field
/// changes a hash input. Nothing here assumes anything about Poseidon.
module essey_v4_digest_specs::builders;

use essey_v3_config::domains::field_of;
use essey_v4::{digests, domains};
use sui::poseidon::poseidon_bn254;

#[mode(spec), ext(spec_only)]
use prover::prover::{ensures, requires};

#[ext(pure)]
public(package) fun venue_input(market: ID, pool_l: ID, pool_c: ID): vector<u256> {
    vector[479088691650509470070117, field_of(market), field_of(pool_l), field_of(pool_c)]
}

#[ext(pure)]
public(package) fun market_cfg_input(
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
): vector<u256> {
    vector[
        479088691650496836101735, fee_commit_l, cfg_ver_l as u256, fee_commit_c, cfg_ver_c as u256, liq_bps as u256,
        bonus_bps as u256, keeper_liq_bps as u256, keeper_default_bps as u256, c_dec as u256, l_dec as u256,
        hb_gap_s as u256,
    ]
}

#[ext(pure)]
public(package) fun prices_input(
    p_down: u64,
    p_up_spot: u64,
    p_up_ema: u64,
    floors: &vector<u64>,
    expo: u8,
): vector<u256> {
    vector[
        1871440201759799406712, p_down as u256, p_up_spot as u256, p_up_ema as u256, floors[0] as u256,
        floors[1] as u256, floors[2] as u256, expo as u256,
    ]
}

#[ext(pure)]
public(package) fun ctx_input(
    venue: u256,
    now_s: u64,
    grid_start_s: u64,
    h_px: u256,
    h_market: u256,
    ltv_now: u64,
    ext: u256,
    slot: u256,
    keeper_x: u256,
    keeper_y: u256,
    h1: u256,
): vector<u256> {
    vector[
        479088691650508647265400, venue, now_s as u256, grid_start_s as u256, h_px, h_market, ltv_now as u256, ext,
        slot, keeper_x, keeper_y, h1, 0,
    ]
}

#[ext(pure)]
public(package) fun dir_input(venue: u256, h_px: u256, h_market: u256, ltv_now: u64): vector<u256> {
    vector[479088691650508647328114, venue, h_px, h_market, ltv_now as u256]
}

#[ext(pure)]
public(package) fun ctx2_input(
    h_dir_ab: u256,
    h_dir_ba: u256,
    now_s: u64,
    grid_start_s: u64,
    ext: u256,
    slot: u256,
    keeper_x: u256,
    keeper_y: u256,
    h1: u256,
    fault_root: u256,
): vector<u256> {
    vector[
        122646705062530213699942450, h_dir_ab, h_dir_ba, now_s as u256, grid_start_s as u256, ext, slot, keeper_x,
        keeper_y, h1, fault_root, 0,
    ]
}

#[ext(pure)]
public(package) fun pool_rows_input(
    tag: u256,
    root: u256,
    nulls: &vector<u256>,
    leaves: &vector<u256>,
): vector<u256> {
    vector[tag, root, nulls[0], nulls[1], leaves[0], leaves[1], leaves[2], leaves[3]]
}

#[ext(pure)]
public(package) fun delivery_input(d: &vector<u256>): vector<u256> {
    let mut xs = vector[7310313288124216420];
    xs.append(*d);
    xs
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::digests::venue))]
fun venue_spec(market: ID, pool_l: ID, pool_c: ID): u256 {
    let h = digests::venue(market, pool_l, pool_c);
    let input = venue_input(market, pool_l, pool_c);
    ensures(h == poseidon_bn254(&input));
    ensures(input.length() == 4);
    ensures(input[0] == domains::dom_venue());
    h
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::digests::market_cfg))]
fun market_cfg_spec(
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
): u256 {
    let h = digests::market_cfg(
        fee_commit_l, cfg_ver_l, fee_commit_c, cfg_ver_c, liq_bps, bonus_bps, keeper_liq_bps, keeper_default_bps,
        c_dec, l_dec, hb_gap_s,
    );
    let input = market_cfg_input(
        fee_commit_l, cfg_ver_l, fee_commit_c, cfg_ver_c, liq_bps, bonus_bps, keeper_liq_bps, keeper_default_bps,
        c_dec, l_dec, hb_gap_s,
    );
    ensures(h == poseidon_bn254(&input));
    ensures(input.length() == 12);
    ensures(input[0] == domains::dom_stcfg());
    h
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::digests::prices))]
fun prices_spec(p_down: u64, p_up_spot: u64, p_up_ema: u64, floors: &vector<u64>, expo: u8): u256 {
    let h = digests::prices(p_down, p_up_spot, p_up_ema, floors, expo);
    let input = prices_input(p_down, p_up_spot, p_up_ema, floors, expo);
    ensures(floors.length() == 3);
    ensures(h == poseidon_bn254(&input));
    ensures(input.length() == 8);
    ensures(input[0] == domains::dom_v4px());
    h
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::digests::ctx))]
fun ctx_spec(
    venue: u256,
    now_s: u64,
    grid_start_s: u64,
    h_px: u256,
    h_market: u256,
    ltv_now: u64,
    ext: u256,
    slot: u256,
    keeper_x: u256,
    keeper_y: u256,
    h1: u256,
): u256 {
    let h = digests::ctx(venue, now_s, grid_start_s, h_px, h_market, ltv_now, ext, slot, keeper_x, keeper_y, h1);
    let input = ctx_input(venue, now_s, grid_start_s, h_px, h_market, ltv_now, ext, slot, keeper_x, keeper_y, h1);
    ensures(h == poseidon_bn254(&input));
    ensures(input.length() == 13);
    ensures(input[0] == domains::dom_v4ctx());
    h
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::digests::dir))]
fun dir_spec(venue: u256, h_px: u256, h_market: u256, ltv_now: u64): u256 {
    let h = digests::dir(venue, h_px, h_market, ltv_now);
    let input = dir_input(venue, h_px, h_market, ltv_now);
    ensures(h == poseidon_bn254(&input));
    ensures(input.length() == 5);
    ensures(input[0] == domains::dom_v4dir());
    h
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::digests::ctx2))]
fun ctx2_spec(
    h_dir_ab: u256,
    h_dir_ba: u256,
    now_s: u64,
    grid_start_s: u64,
    ext: u256,
    slot: u256,
    keeper_x: u256,
    keeper_y: u256,
    h1: u256,
    fault_root: u256,
): u256 {
    let h = digests::ctx2(h_dir_ab, h_dir_ba, now_s, grid_start_s, ext, slot, keeper_x, keeper_y, h1, fault_root);
    let input = ctx2_input(h_dir_ab, h_dir_ba, now_s, grid_start_s, ext, slot, keeper_x, keeper_y, h1, fault_root);
    ensures(h == poseidon_bn254(&input));
    ensures(input.length() == 12);
    ensures(input[0] == domains::dom_v4ctx2());
    h
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::digests::pool_rows))]
fun pool_rows_spec(tag: u256, root: u256, nulls: &vector<u256>, leaves: &vector<u256>): u256 {
    let h = digests::pool_rows(tag, root, nulls, leaves);
    let input = pool_rows_input(tag, root, nulls, leaves);
    ensures(nulls.length() == 2 && leaves.length() == 4);
    ensures(h == poseidon_bn254(&input));
    ensures(input.length() == 8);
    ensures(input[0] == tag);
    h
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::digests::delivery))]
fun delivery_spec(d: &vector<u256>): u256 {
    let h = digests::delivery(d);
    let input = delivery_input(d);
    ensures(d.length() == 15);
    ensures(h == poseidon_bn254(&input));
    ensures(input.length() == 16);
    ensures(input[0] == domains::dom_v4d());
    h
}

/// D2 for the loan builders that share a length: 8 (`prices`, and `pool_rows` under either pool tag) and 12
/// (`market_cfg`, `ctx2`). Every argument of every input is its own. `separation` covers every pair.
#[mode(spec), ext(spec(prove))]
fun same_length_spec(
    p_down: u64,
    p_up_spot: u64,
    p_up_ema: u64,
    floors: &vector<u64>,
    expo: u8,
    root_l: u256,
    nulls_l: &vector<u256>,
    leaves_l: &vector<u256>,
    root_c: u256,
    nulls_c: &vector<u256>,
    leaves_c: &vector<u256>,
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
    h_dir_ab: u256,
    h_dir_ba: u256,
    now_s: u64,
    grid_start_s: u64,
    ext: u256,
    slot: u256,
    keeper_x: u256,
    keeper_y: u256,
    h1: u256,
    fault_root: u256,
) {
    let prices = prices_input(p_down, p_up_spot, p_up_ema, floors, expo);
    let rows_l = pool_rows_input(domains::dom_v4l(), root_l, nulls_l, leaves_l);
    let rows_c = pool_rows_input(domains::dom_v4c(), root_c, nulls_c, leaves_c);
    let cfg = market_cfg_input(
        fee_commit_l, cfg_ver_l, fee_commit_c, cfg_ver_c, liq_bps, bonus_bps, keeper_liq_bps, keeper_default_bps,
        c_dec, l_dec, hb_gap_s,
    );
    let ctx2 = ctx2_input(h_dir_ab, h_dir_ba, now_s, grid_start_s, ext, slot, keeper_x, keeper_y, h1, fault_root);
    ensures(prices != rows_l);
    ensures(prices != rows_c);
    ensures(rows_l != rows_c);
    ensures(cfg != ctx2);
}

/// D3 for `venue`. An id enters as `field_of(id) = id mod r`, so the input binds each id up to that remainder.
#[mode(spec), ext(spec(prove))]
fun venue_bound_spec(market: ID, pool_l: ID, pool_c: ID, market2: ID, pool_l2: ID, pool_c2: ID) {
    requires(venue_input(market, pool_l, pool_c) == venue_input(market2, pool_l2, pool_c2));
    ensures(field_of(market) == field_of(market2));
    ensures(field_of(pool_l) == field_of(pool_l2) && field_of(pool_c) == field_of(pool_c2));
}

#[mode(spec), ext(spec(prove))]
fun dir_bound_spec(
    venue: u256,
    h_px: u256,
    h_market: u256,
    ltv_now: u64,
    venue2: u256,
    h_px2: u256,
    h_market2: u256,
    ltv_now2: u64,
) {
    requires(dir_input(venue, h_px, h_market, ltv_now) == dir_input(venue2, h_px2, h_market2, ltv_now2));
    ensures(venue == venue2 && h_px == h_px2 && h_market == h_market2 && ltv_now == ltv_now2);
}

#[mode(spec), ext(spec(prove))]
fun prices_bound_spec(
    p_down: u64,
    p_up_spot: u64,
    p_up_ema: u64,
    floors: &vector<u64>,
    expo: u8,
    p_down2: u64,
    p_up_spot2: u64,
    p_up_ema2: u64,
    floors2: &vector<u64>,
    expo2: u8,
) {
    requires(
        prices_input(p_down, p_up_spot, p_up_ema, floors, expo)
            == prices_input(p_down2, p_up_spot2, p_up_ema2, floors2, expo2),
    );
    ensures(p_down == p_down2 && p_up_spot == p_up_spot2 && p_up_ema == p_up_ema2 && expo == expo2);
    ensures(floors[0] == floors2[0] && floors[1] == floors2[1] && floors[2] == floors2[2]);
}

#[mode(spec), ext(spec(prove))]
fun pool_rows_bound_spec(
    tag: u256,
    root: u256,
    nulls: &vector<u256>,
    leaves: &vector<u256>,
    tag2: u256,
    root2: u256,
    nulls2: &vector<u256>,
    leaves2: &vector<u256>,
) {
    requires(pool_rows_input(tag, root, nulls, leaves) == pool_rows_input(tag2, root2, nulls2, leaves2));
    ensures(tag == tag2 && root == root2);
    ensures(nulls[0] == nulls2[0] && nulls[1] == nulls2[1]);
    ensures(leaves[0] == leaves2[0] && leaves[1] == leaves2[1]);
    ensures(leaves[2] == leaves2[2] && leaves[3] == leaves2[3]);
}

#[mode(spec), ext(spec(prove))]
fun delivery_bound_spec(d: &vector<u256>, d2: &vector<u256>) {
    requires(delivery_input(d) == delivery_input(d2));
    ensures(d == d2);
}

#[mode(spec), ext(spec(prove))]
fun market_cfg_bound_spec(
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
    fee_commit_l2: u256,
    cfg_ver_l2: u64,
    fee_commit_c2: u256,
    cfg_ver_c2: u64,
    liq_bps2: u64,
    bonus_bps2: u64,
    keeper_liq_bps2: u64,
    keeper_default_bps2: u64,
    c_dec2: u8,
    l_dec2: u8,
    hb_gap_s2: u64,
) {
    requires(
        market_cfg_input(
            fee_commit_l, cfg_ver_l, fee_commit_c, cfg_ver_c, liq_bps, bonus_bps, keeper_liq_bps,
            keeper_default_bps, c_dec, l_dec, hb_gap_s,
        ) == market_cfg_input(
            fee_commit_l2, cfg_ver_l2, fee_commit_c2, cfg_ver_c2, liq_bps2, bonus_bps2, keeper_liq_bps2,
            keeper_default_bps2, c_dec2, l_dec2, hb_gap_s2,
        ),
    );
    ensures(fee_commit_l == fee_commit_l2 && cfg_ver_l == cfg_ver_l2);
    ensures(fee_commit_c == fee_commit_c2 && cfg_ver_c == cfg_ver_c2);
    ensures(liq_bps == liq_bps2 && bonus_bps == bonus_bps2);
    ensures(keeper_liq_bps == keeper_liq_bps2 && keeper_default_bps == keeper_default_bps2);
    ensures(c_dec == c_dec2 && l_dec == l_dec2 && hb_gap_s == hb_gap_s2);
}

#[mode(spec), ext(spec(prove))]
fun ctx2_bound_spec(
    h_dir_ab: u256,
    h_dir_ba: u256,
    now_s: u64,
    grid_start_s: u64,
    ext: u256,
    slot: u256,
    keeper_x: u256,
    keeper_y: u256,
    h1: u256,
    fault_root: u256,
    h_dir_ab2: u256,
    h_dir_ba2: u256,
    now_s2: u64,
    grid_start_s2: u64,
    ext2: u256,
    slot2: u256,
    keeper_x2: u256,
    keeper_y2: u256,
    h12: u256,
    fault_root2: u256,
) {
    requires(
        ctx2_input(h_dir_ab, h_dir_ba, now_s, grid_start_s, ext, slot, keeper_x, keeper_y, h1, fault_root)
            == ctx2_input(
                h_dir_ab2, h_dir_ba2, now_s2, grid_start_s2, ext2, slot2, keeper_x2, keeper_y2, h12, fault_root2,
            ),
    );
    ensures(h_dir_ab == h_dir_ab2 && h_dir_ba == h_dir_ba2);
    ensures(now_s == now_s2 && grid_start_s == grid_start_s2);
    ensures(ext == ext2 && slot == slot2);
    ensures(keeper_x == keeper_x2 && keeper_y == keeper_y2);
    ensures(h1 == h12 && fault_root == fault_root2);
}

#[mode(spec), ext(spec(prove))]
fun ctx_bound_spec(
    venue: u256,
    now_s: u64,
    grid_start_s: u64,
    h_px: u256,
    h_market: u256,
    ltv_now: u64,
    ext: u256,
    slot: u256,
    keeper_x: u256,
    keeper_y: u256,
    h1: u256,
    venue2: u256,
    now_s2: u64,
    grid_start_s2: u64,
    h_px2: u256,
    h_market2: u256,
    ltv_now2: u64,
    ext2: u256,
    slot2: u256,
    keeper_x2: u256,
    keeper_y2: u256,
    h12: u256,
) {
    requires(
        ctx_input(venue, now_s, grid_start_s, h_px, h_market, ltv_now, ext, slot, keeper_x, keeper_y, h1)
            == ctx_input(
                venue2, now_s2, grid_start_s2, h_px2, h_market2, ltv_now2, ext2, slot2, keeper_x2, keeper_y2, h12,
            ),
    );
    ensures(venue == venue2 && now_s == now_s2 && grid_start_s == grid_start_s2);
    ensures(h_px == h_px2 && h_market == h_market2 && ltv_now == ltv_now2);
    ensures(ext == ext2 && slot == slot2);
    ensures(keeper_x == keeper_x2 && keeper_y == keeper_y2 && h1 == h12);
}
