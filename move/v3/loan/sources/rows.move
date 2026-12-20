/// Poseidon folds, one function per digest (A §7.5; Z1 freeze §3). Each mirrors the circuit that outputs the
/// digest: Reclaim (`circuits/v3/reclaim/reclaim.circom`), ReclaimColl
/// (`circuits/v3/reclaim_coll/reclaim_coll.circom`) and CollLock (`circuits/v3/coll_lock/coll_lock.circom`).
module essey_v3::rows;

use essey_v3_config::domains;
use sui::bcs;
use sui::hash::keccak256;
use sui::poseidon::poseidon_bn254;

const RECLAIM_VERSION: u256 = 4;
const RECLAIM_COLL_KIND: u256 = 17;
const MAX_PUBLICS: u64 = 8;

const E_ROWS: u64 = 42_026;

/// `keccak256(bcs(encs)) mod r`, the digest read big-endian: the rule of `pool::ext_hash` and
/// `domains::addr_field`, over the ciphertexts in the order `room_insert` takes them.
public fun enc_hash(encs: &vector<vector<u8>>): u256 {
    sui::address::from_bytes(keccak256(&bcs::to_bytes(encs))).to_u256() % domains::r()
}

/// `hCtx = Poseidon6(VERSION, fee_commit, relayerField, relayer_fee, now_s, encHash)`. `relayer_fee` is the amount
/// the entry pays out, `now_s` the second the bond switch was proved at, and `enc_hash` covers the ciphertexts it
/// inserts, so a proof made with another fee, time or ciphertexts fails `verify`.
public fun fold_reclaim_ctx(
    fee_commit: u256,
    relayer_field: u256,
    relayer_fee: u64,
    now_s: u64,
    enc_hash: u256,
): u256 {
    poseidon_bn254(&vector[
        RECLAIM_VERSION, fee_commit, relayer_field, relayer_fee as u256, now_s as u256, enc_hash,
    ])
}

/// `hOut = Poseidon7(outNote, fee_note, pad0, pad1, ephX, ephY, fee_ct)`.
public fun fold_reclaim_out(
    out_note: u256,
    fee_note: u256,
    pad0: u256,
    pad1: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
): u256 {
    poseidon_bn254(&vector[out_note, fee_note, pad0, pad1, eph_x, eph_y, fee_ct])
}

/// ReclaimColl `hOut = Poseidon5(17, outNote, fee_note, pad0, pad1)`.
public fun fold_reclaim_coll_out(out_note: u256, fee_note: u256, pad0: u256, pad1: u256): u256 {
    poseidon_bn254(&vector[RECLAIM_COLL_KIND, out_note, fee_note, pad0, pad1])
}

/// `hCtx = Poseidon9(17, loan_key, fee_commit, ephX, ephY, fee_ct, relayerField, relayer_fee, encHash)`. The
/// relayer and its fee are constants here, @0x0 and 0 (A3 1e): a proof that binds any relayer or fee, or was
/// made for other ciphertexts, fails `verify`.
public fun fold_reclaim_coll_ctx(
    loan_key: u256,
    fee_commit: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    enc_hash: u256,
): u256 {
    poseidon_bn254(&vector[
        RECLAIM_COLL_KIND, loan_key, fee_commit, eph_x, eph_y, fee_ct, domains::addr_field(@0x0), 0, enc_hash,
    ])
}

/// CollLock `hOut = Poseidon5(DOM_CL, change, fee_note, pad0, pad1)` (Z1 ruling Q1).
public fun fold_coll_lock_out(change: u256, fee_note: u256, pad0: u256, pad1: u256): u256 {
    poseidon_bn254(&vector[domains::dom_cl(), change, fee_note, pad0, pad1])
}

/// CollLock, kind 16: `hCtx = Poseidon8(DOM_CL, loanKey, fee_commit, ephX, ephY, fee_ct, extHash,
/// relayer_fee)` (`circuits/v3/coll_lock/coll_lock.circom:101-110`). `relayer_fee` is the amount the
/// entry pays out (design decision 0094 §3), so a proof made with another fee fails `verify`.
public fun fold_coll_lock_ctx(
    loan_key: u256,
    fee_commit: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    ext_hash: u256,
    relayer_fee: u64,
): u256 {
    poseidon_bn254(&vector[
        domains::dom_cl(), loan_key, fee_commit, eph_x, eph_y, fee_ct, ext_hash, relayer_fee as u256,
    ])
}

/// LoanRepay, kind 14: `hCtx = Poseidon10(DOM_A3, termsCommit, fee_commit, eLx, eLy, ephX, ephY,
/// fee_ct, extHash, relayer_fee)` (`circuits/v3/loan_repay/loan_repay.circom:140-150`).
public fun fold_a3_ctx(
    terms_commit: u256,
    fee_commit: u256,
    e_lx: u256,
    e_ly: u256,
    eph_x: u256,
    eph_y: u256,
    fee_ct: u256,
    ext_hash: u256,
    relayer_fee: u64,
): u256 {
    poseidon_bn254(&vector[
        domains::dom_a3(), terms_commit, fee_commit, e_lx, e_ly, eph_x, eph_y, fee_ct, ext_hash,
        relayer_fee as u256,
    ])
}

/// LoanSettle, kind 13 (Z1 freeze §3.1): `hCtx = Poseidon9(DOM_A2, reqCommit, lockField, now_s, fee_commit,
/// cfg_version, extHash, relayer_fee, priceDigest)`. Settle pays no relayer (sheet P C3, 0033 Q3), so the fee
/// is the constant 0.
public fun fold_a2_ctx(
    req_commit: u256,
    lock_field: u256,
    now_s: u64,
    fee_commit: u256,
    cfg_version: u64,
    ext_hash: u256,
    price_digest: u256,
): u256 {
    poseidon_bn254(&vector[
        domains::dom_a2(), req_commit, lock_field, now_s as u256, fee_commit, cfg_version as u256, ext_hash, 0,
        price_digest,
    ])
}

/// `hOut = Poseidon6(DOM_A2O, termsCommit, principalNote, feeNote, pad0, pad1)`.
public fun fold_a2_out(terms_commit: u256, principal_note: u256, fee_note: u256, pad0: u256, pad1: u256): u256 {
    poseidon_bn254(&vector[domains::dom_a2o(), terms_commit, principal_note, fee_note, pad0, pad1])
}

/// `hDel = Poseidon8(DOM_A2D, Ex, Ey, ct1, ct2, ephX, ephY, fee_ct)`, `d = [Ex, Ey, ct1, ct2]`.
public fun fold_a2_del(d: &vector<u256>, eph_x: u256, eph_y: u256, fee_ct: u256): u256 {
    poseidon_bn254(&vector[domains::dom_a2d(), d[0], d[1], d[2], d[3], eph_x, eph_y, fee_ct])
}

/// LoanRefiSettle, kind 15 (Z1 freeze §3.2): `hCtx = Poseidon8(DOM_A6, reqCommit_r, lockField_r, now_s,
/// fee_commit, cfg_version, extHash, relayer_fee)`, the fee the constant 0 (1408Z 4a).
public fun fold_a6_ctx(
    req_commit: u256,
    lock_field: u256,
    now_s: u64,
    fee_commit: u256,
    cfg_version: u64,
    ext_hash: u256,
): u256 {
    poseidon_bn254(&vector[
        domains::dom_a6(), req_commit, lock_field, now_s as u256, fee_commit, cfg_version as u256, ext_hash, 0,
    ])
}

/// `hOut = Poseidon6(DOM_A6O, termsCommit, borrowerNote, feeNote, payoffNote, pad)`.
public fun fold_a6_out(terms_commit: u256, borrower_note: u256, fee_note: u256, payoff_note: u256, pad: u256): u256 {
    poseidon_bn254(&vector[domains::dom_a6o(), terms_commit, borrower_note, fee_note, payoff_note, pad])
}

/// `hDel = Poseidon10(DOM_A6D, Ex, Ey, ct1, ct2, ephX, ephY, fee_ct, ePx, ePy)`.
public fun fold_a6_del(d: &vector<u256>, eph_x: u256, eph_y: u256, fee_ct: u256, eph_p: &vector<u256>): u256 {
    poseidon_bn254(&vector[
        domains::dom_a6d(), d[0], d[1], d[2], d[3], eph_x, eph_y, fee_ct, eph_p[0], eph_p[1],
    ])
}

/// `hOld = Poseidon4(DOM_A6P, termsOld, collNote, priceDigest)`.
public fun fold_a6_old(terms_old: u256, coll_note: u256, p_digest: u256): u256 {
    poseidon_bn254(&vector[domains::dom_a6p(), terms_old, coll_note, p_digest])
}

/// E-31: `priceDigest = Poseidon6(DOM_PRICE, pClaim, expo, c_dec, l_dec, ltv_bps)`.
public fun price_digest(p_claim: u64, expo: u8, c_dec: u8, l_dec: u8, ltv_bps: u64): u256 {
    poseidon_bn254(&vector[
        domains::dom_price(), p_claim as u256, expo as u256, c_dec as u256, l_dec as u256,
        ltv_bps as u256,
    ])
}

/// The ext of loan kinds 13-15 (0033 Q1): `keccak256("ess3/lext/" ‖ u8 kind ‖ loan id ‖
/// pool_l id ‖ bcs(u64 round) ‖ relayer ‖ bcs(encs) ‖ extra) mod r`, the digest read big-endian.
/// Every field before `bcs(encs)` has a fixed width, and `extra` is last.
public fun loan_ext(
    kind: u8,
    loan: ID,
    pool_l: ID,
    round: u64,
    relayer: address,
    encs: &vector<vector<u8>>,
    extra: vector<u8>,
): u256 {
    let mut b = b"ess3/lext/";
    b.push_back(kind);
    b.append(loan.to_bytes());
    b.append(pool_l.to_bytes());
    b.append(bcs::to_bytes(&round));
    b.append(relayer.to_bytes());
    b.append(bcs::to_bytes(encs));
    b.append(extra);
    sui::address::from_bytes(keccak256(&b)).to_u256() % domains::r()
}

/// 32 bytes little-endian each, in the circuit's public order.
public fun public_inputs_bytes(xs: vector<u256>): vector<u8> {
    assert!(xs.length() <= MAX_PUBLICS, E_ROWS);
    let mut out = vector[];
    xs.do!(|x| out.append(bcs::to_bytes(&x)));
    out
}
