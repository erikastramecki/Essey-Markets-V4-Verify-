/// Health, kind 20 (B §6.3, E-24): the rows Move builds, one fold per public digest of
/// `circuits/v3/health/health.circom`, and the Groth16 check against the constant key.
/// Gate 1: the verifying key is this module constant. A caller cannot pass one.
/// The two key constants are written by `circuits/v3/health/gen-move-proofs.mjs`.
/// Health r1cs sha256 64b042a065423da6bb162438d25ce72d5f12fb96a4890634d42d6ed5493bdeb4.
module essey_v3::health;

use essey_v3::loan::ShieldedLoan;
use essey_v3::rows::public_inputs_bytes;
use essey_v3_config::domains;
use essey_v3_market::market::Market;
use sui::groth16;
use sui::poseidon::poseidon_bn254;

const KIND: u8 = 20;
const HEALTH_VERSION: u256 = 2;
const OUTS: u64 = 4;
const DELIVERY: u64 = 8;
const MODE_TOPUP: u8 = 3;
const MODE_MAX: u8 = 7;

const E_HEALTH_PROOF: u64 = 43_101;
const E_HEALTH_LEN: u64 = 43_102;
const E_HEALTH_FIELD: u64 = 43_103;
const E_HEALTH_MODE: u64 = 43_104;
const E_HEALTH_ADD_COMMIT: u64 = 43_105;

// TESTNET-DEV single-party. NOT A CEREMONY. NOT FOR VALUE.
const VK: vector<u8> = x"c7e253d6dbb0b365b15775ae9f8aa0ffcc1c8cde0bd7a4e8c0b376b0d92952a444d2615ebda233e141f4ca0a1270e1269680b20507d55f6872540af6c1bc2424dba1298a9727ff392b6f7f48b3e88e20cf925b7024be9992d3bbfae8820a0907edf692d95cbdde46ddda5ef7d422436779445c5e66006a42761e1f12efde0018c212f3aeb785e49712e7a9353349aaf1255dfb31b7bf60723a480d9293938e19916260523228e570c8a1964a2fc9400d79d3401a99d75ccd844d64ded8229215aae9ac242657d13eefa1ffea1c4ea5afdb74e816f7fee6a8971fbbe98bc48b120400000000000000caa1ef2bfc78a837290cf491f76970fe930c083489a9bee35c37334087477f9aebd6c93f253f2acdc0ed384086e71011fe39bb8c7eacbc2a5b207137f70daf136c1ee6d16d362f81133ce08d1deeb02705b19dfd3bd76073251f13b50406a19a212ea156d90436a86966fb28b6b311bf4dad6d1662484119173b3effe30bc7a2";
/// blake2b256 of `VK`.
const VK_HASH: vector<u8> = x"0707373a75043e72a51a7a435f03caf907238da8fb9eaa181fa4340f8fd95c15";

/// Only `rows` packs this in published bytecode, so `verify` never sees a caller's digest.
public struct Rows has drop { s: vector<u256>, a: vector<u256>, d: vector<u256> }

/// `outs` is out0, out1, out2, fee_note. `delivery` is ephX, ephY, fee_ct, lEx, lEy, lCt, nDummy0, nDummy1.
/// Decimals are read from the market. The three risk rates and the keeper rate of `mode` are the
/// ones `l` stores, never the live market (file U F7); a refi may have lowered `ltv_bps`.
/// `health.circom:352` binds `add_commit` in TOPUP only, so every other mode takes 0 (2b).
public(package) fun rows<C, L>(
    mode: u8,
    loan_key: u256,
    coll_in: u256,
    commit_in: u256,
    add_commit: u256,
    m: &Market<C, L>,
    l: &ShieldedLoan<C, L>,
    fee_commit: u256,
    cfg_version: u64,
    ext_hash: u256,
    time_s: u64,
    nonce: u64,
    p_spot: u64,
    p_ema: u64,
    expo: u8,
    outs: &vector<u256>,
    delivery: &vector<u256>,
): Rows {
    let (c_dec, l_dec) = m.decimals();
    build(
        mode, loan_key, coll_in, commit_in, add_commit, c_dec, l_dec, l.ltv_bps(), l.liq_bps(),
        l.bonus_bps(), fee_commit, l.keeper_bps(mode), cfg_version, ext_hash, time_s, nonce, p_spot,
        p_ema, expo, outs, delivery,
    )
}

/// `hS = Poseidon9(mode, loan_key, collIn, commitIn, addCommit, fee_commit, cfg_version, extHash, hP)` with
/// `hP = Poseidon8(c_dec, l_dec, ltv_bps, liq_bps, bonus_bps, keeper_bps, time_s, nonce)` (Z1 freeze §3.4).
public fun fold_s(r: &Rows): u256 { poseidon_bn254(&r.s) }

/// `hA = Poseidon8(p_spot, p_ema, expo, out0, out1, out2, fee_note, HEALTH_VERSION)`.
public fun fold_a(r: &Rows): u256 { poseidon_bn254(&r.a) }

/// `hD = Poseidon8(ephX, ephY, fee_ct, lEx, lEy, lCt, nDummy0, nDummy1)`.
public fun fold_d(r: &Rows): u256 { poseidon_bn254(&r.d) }

public fun digests(r: &Rows): (u256, u256, u256) { (fold_s(r), fold_a(r), fold_d(r)) }

public(package) fun verify(r: &Rows, proof: vector<u8>) {
    let (h_s, h_a, h_d) = digests(r);
    let vk = VK;
    let pvk = groth16::prepare_verifying_key(&groth16::bn254(), &vk);
    let ok = groth16::verify_groth16_proof(
        &groth16::bn254(),
        &pvk,
        &groth16::public_proof_inputs_from_bytes(public_inputs_bytes(vector[h_s, h_a, h_d])),
        &groth16::proof_points_from_bytes(proof),
    );
    assert!(ok, E_HEALTH_PROOF);
}

public fun kind(): u8 { KIND }

public fun vk_hash(): vector<u8> { VK_HASH }

fun build(
    mode: u8,
    loan_key: u256,
    coll_in: u256,
    commit_in: u256,
    add_commit: u256,
    c_dec: u8,
    l_dec: u8,
    ltv_bps: u64,
    liq_bps: u64,
    bonus_bps: u64,
    fee_commit: u256,
    keeper_bps: u64,
    cfg_version: u64,
    ext_hash: u256,
    time_s: u64,
    nonce: u64,
    p_spot: u64,
    p_ema: u64,
    expo: u8,
    outs: &vector<u256>,
    delivery: &vector<u256>,
): Rows {
    assert!(mode >= 1 && mode <= MODE_MAX, E_HEALTH_MODE);
    assert!(mode == MODE_TOPUP || add_commit == 0, E_HEALTH_ADD_COMMIT);
    assert!(outs.length() == OUTS && delivery.length() == DELIVERY, E_HEALTH_LEN);
    let p = vector[
        c_dec as u256, l_dec as u256, ltv_bps as u256, liq_bps as u256, bonus_bps as u256, keeper_bps as u256,
        time_s as u256, nonce as u256,
    ];
    let s = vector[
        mode as u256, loan_key, coll_in, commit_in, add_commit, fee_commit, cfg_version as u256, ext_hash,
        poseidon_bn254(&p),
    ];
    let a = vector[
        p_spot as u256, p_ema as u256, expo as u256, outs[0], outs[1], outs[2], outs[3],
        HEALTH_VERSION,
    ];
    let d = *delivery;
    assert!(canonical(&s) && canonical(&a) && canonical(&d), E_HEALTH_FIELD);
    Rows { s, a, d }
}

fun canonical(row: &vector<u256>): bool {
    let r = domains::r();
    row.all!(|x| *x < r)
}

#[test_only]
public fun vk(): vector<u8> { VK }

#[test_only]
public fun rows_for_testing(
    mode: u8,
    loan_key: u256,
    coll_in: u256,
    commit_in: u256,
    add_commit: u256,
    c_dec: u8,
    l_dec: u8,
    ltv_bps: u64,
    liq_bps: u64,
    bonus_bps: u64,
    fee_commit: u256,
    keeper_bps: u64,
    cfg_version: u64,
    ext_hash: u256,
    time_s: u64,
    nonce: u64,
    p_spot: u64,
    p_ema: u64,
    expo: u8,
    outs: &vector<u256>,
    delivery: &vector<u256>,
): Rows {
    build(
        mode, loan_key, coll_in, commit_in, add_commit, c_dec, l_dec, ltv_bps, liq_bps, bonus_bps,
        fee_commit, keeper_bps, cfg_version, ext_hash, time_s, nonce, p_spot, p_ema, expo, outs,
        delivery,
    )
}
