/// The four digests the universal circuit outputs and Move rebuilds (`circuits/v4/loan_action/loan_action.circom`,
/// header). None folds the action: Move is never told it.
module essey_v4::digests;

use essey_v3_config::domains::r;
use essey_v4::domains;
use sui::bcs;
use sui::hash::keccak256;
use sui::poseidon::poseidon_bn254;

const PUBLICS: u64 = 8;
const DELIVERY_ROWS: u64 = 15;

const E_ROWS: u64 = 47_030;

/// One field for the market and its two pools. A leaf carries it, so collateral locked in one market's pool is
/// never released from another's.
public fun venue(market: ID, pool_l: ID, pool_c: ID): u256 {
    poseidon_bn254(&vector[
        domains::dom_venue(),
        essey_v3_config::domains::field_of(market),
        essey_v3_config::domains::field_of(pool_l),
        essey_v3_config::domains::field_of(pool_c),
    ])
}

/// `StateCfg` of `circuits/v4/lib/state_v4.circom` over the live market: what OPEN snapshots into its leaf.
public fun market_cfg(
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
    poseidon_bn254(&vector[
        domains::dom_stcfg(), fee_commit_l, cfg_ver_l as u256, fee_commit_c, cfg_ver_c as u256, liq_bps as u256,
        bonus_bps as u256, keeper_liq_bps as u256, keeper_default_bps as u256, c_dec as u256, l_dec as u256,
        hb_gap_s as u256,
    ])
}

/// `hPx = Poseidon8(DOM_V4PX, pDown, pUpSpot, pUpEma, floor k=1, floor k=4, floor k=8, expo)`.
public fun prices(p_down: u64, p_up_spot: u64, p_up_ema: u64, floors: &vector<u64>, expo: u8): u256 {
    assert!(floors.length() == 3, E_ROWS);
    poseidon_bn254(&vector[
        domains::dom_v4px(), p_down as u256, p_up_spot as u256, p_up_ema as u256, floors[0] as u256,
        floors[1] as u256, floors[2] as u256, expo as u256,
    ])
}

/// The pre-P2 `hCtx`, kept because an upgrade may not drop a public function; nothing in this package builds it.
public fun ctx(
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
    poseidon_bn254(&vector[
        domains::dom_v4ctx(), venue, now_s as u256, grid_start_s as u256, h_px, h_market, ltv_now as u256, ext, slot,
        keeper_x, keeper_y, h1, domains::agent_limits_digest(),
    ])
}

/// One market direction: `hDir = Poseidon5(DOM_V4DIR, venue, hPx, hMarket, ltvNow)`.
public fun dir(venue: u256, h_px: u256, h_market: u256, ltv_now: u64): u256 {
    poseidon_bn254(&vector[domains::dom_v4dir(), venue, h_px, h_market, ltv_now as u256])
}

/// `hCtx = Poseidon12(DOM_V4CTX2, hDirAB, hDirBA, now_s, gridStart_s, extHash, slot, kX, kY, h1, faultRoot,
/// AGENT_LIMITS_DIGEST)`. The proof opens one of the two direction digests under a private bit. `slot` is 0 at every
/// entry point and `DOM_V4KREAD` in the keeper-read policy, so a read never verifies as an action.
public fun ctx2(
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
    poseidon_bn254(&vector[
        domains::dom_v4ctx2(), h_dir_ab, h_dir_ba, now_s as u256, grid_start_s as u256, ext, slot, keeper_x, keeper_y,
        h1, fault_root, domains::agent_limits_digest(),
    ])
}

/// `hL` under `DOM_V4L`, `hC` under `DOM_V4C`: `Poseidon8(tag, root, n0, n1, leaf0..leaf3)`.
public fun pool_rows(tag: u256, root: u256, nulls: &vector<u256>, leaves: &vector<u256>): u256 {
    assert!(nulls.length() == 2 && leaves.length() == 4, E_ROWS);
    poseidon_bn254(&vector[tag, root, nulls[0], nulls[1], leaves[0], leaves[1], leaves[2], leaves[3]])
}

/// `hDel = Poseidon16(DOM_V4D, ephX, ephY, fee_ct, e1x, e1y, e2x, e2y, ct1, …, ct8)`.
public fun delivery(d: &vector<u256>): u256 {
    assert!(d.length() == DELIVERY_ROWS, E_ROWS);
    let mut xs = vector[domains::dom_v4d()];
    xs.append(*d);
    poseidon_bn254(&xs)
}

/// `keccak256("ess4/ext/" ‖ bcs(encs_l) ‖ bcs(encs_c) ‖ bcs(blobs)) mod r`, the digest read big-endian.
public fun ext(encs_l: &vector<vector<u8>>, encs_c: &vector<vector<u8>>, blobs: &vector<vector<u8>>): u256 {
    let mut b = b"ess4/ext/";
    b.append(bcs::to_bytes(encs_l));
    b.append(bcs::to_bytes(encs_c));
    b.append(bcs::to_bytes(blobs));
    sui::address::from_bytes(keccak256(&b)).to_u256() % r()
}

/// 32 bytes little-endian each, in the circuit's public order: stNull, stLeaf, hL, hC, hDel, hCtx, stRoot, imtRoot.
public fun public_inputs_bytes(xs: vector<u256>): vector<u8> {
    assert!(xs.length() == PUBLICS, E_ROWS);
    let mut out = vector[];
    xs.do!(|x| out.append(bcs::to_bytes(&x)));
    out
}

#[test_only]
public fun code_rows(): u64 { E_ROWS }
