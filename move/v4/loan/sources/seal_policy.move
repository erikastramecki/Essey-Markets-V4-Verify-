/// The V4 Seal policies: V3's `seal_policy::seal_approve_request` and `keeper::seal_approve_keeper_proof` for a book
/// with no loan objects. Each id is derived from a state leaf, and a pass's room is the id it reads, so one pass
/// opens one id for one viewer. Seal dry-runs `seal_approve*` calls of this package only
/// (`move/v3/loan/sources/keeper.move:5-6`), so the keeper read takes the price object, not a `Reading`.
module essey_v4::seal_policy;

use essey_v3_config::fee_config::FeeConfig;
use essey_v3_market::market::Market;
use essey_v3_market::price::Reading;
use essey_v3_oracle_local::standin::PriceInfoObject as StandinPrice;
use essey_v3_oracle_local::standin_oracle;
use essey_v3_oracle_pyth::pyth_oracle::{Self, PythOracleInverse};
use essey_v4::action;
use essey_v4::domains;
use essey_v4::keeper_key;
use essey_v4::loan_action_vk;
use essey_v4::outer;
use essey_v4::state_book::StateBook;
use essey_v4_membership::membership::{Self, Membership, PassKey, SealContext};
use essey_v4_pool::funds_read_vk;
use essey_v4_pool::pool::{Self, Pool};
use pyth::price_info::PriceInfoObject;
use std::type_name;
use sui::bcs;
use sui::clock::Clock;
use sui::hash::blake2b256;

const E_KEY_ID: u64 = 47_070;
const E_NONCE: u64 = 47_071;
const E_UNKNOWN_LEAF: u64 = 47_072;
const E_WRONG_POOL: u64 = 47_073;
const E_UNKNOWN_ROOT: u64 = 47_074;
const E_FUNDS: u64 = 47_075;
const E_BAD_PROOF: u64 = 47_076;
const E_UNKNOWN_IMT_ROOT: u64 = 47_077;

/// `blake2b256("ess4/req" ‖ bcs(market) ‖ bcs(leaf))`, `leaf` the one the OPEN or REFI_OPEN that sealed the request
/// wrote in `market`. The market is no new trace: every action names its pools (`action::Acted`).
public fun request_key_id(leaf: u256, market: ID): vector<u8> {
    let mut b = b"ess4/req";
    b.append(bcs::to_bytes(&market));
    b.append(bcs::to_bytes(&leaf));
    blake2b256(&b)
}

/// Any member, with V3's proof of funds: a note of `m`'s loan pool at `root` worth at least `10 * F` of that pool's
/// live fee config, bound to this read's Seal bind and nonce. The key id names `m`, so the funds are in the loan's own
/// market, as in V3. The state of the loan is hidden, so unlike V3 the read does not end when bidding does.
entry fun seal_approve_request<C, L>(
    id: vector<u8>,
    book: &StateBook,
    leaf: u256,
    m: &Market<C, L>,
    pool_l: &Pool<L>,
    cfg_l: &FeeConfig<L>,
    key: &PassKey,
    tag: u256,
    nonce: u256,
    pass_proof: vector<u8>,
    root: u256,
    funds_proof: vector<u8>,
    clock: &Clock,
    ctx: &TxContext,
) {
    let seal = request_seal(id, book, leaf, object::id(m), nonce, ctx);
    let pass = membership::from_proof_seal(key, tag, pass_proof, seal, nonce, clock);
    approve_request!(m, pool_l, cfg_l, pass, seal, nonce, root, |publics| funds_read_vk::verify(publics, funds_proof));
}

fun request_seal(id: vector<u8>, book: &StateBook, leaf: u256, market: ID, nonce: u256, ctx: &TxContext): SealContext {
    book.check_version();
    assert!(id == request_key_id(leaf, market), E_KEY_ID);
    assert!(book.has_leaf(leaf), E_UNKNOWN_LEAF);
    viewer_seal(id, nonce, ctx)
}

/// `nonce` is the caller's, fresh and never 0, so the key servers see no stable tag for a member's reads.
fun viewer_seal(id: vector<u8>, nonce: u256, ctx: &TxContext): SealContext {
    assert!(nonce != 0, E_NONCE);
    membership::seal_listing(object::id_from_bytes(id), ctx.sender())
}

macro fun approve_request<$C, $L>(
    $m: &Market<$C, $L>,
    $pool_l: &Pool<$L>,
    $cfg_l: &FeeConfig<$L>,
    $pass: Membership,
    $seal: SealContext,
    $nonce: u256,
    $root: u256,
    $funds: |vector<u8>| -> bool,
) {
    let (m, pool_l, cfg_l, seal, nonce, root) = ($m, $pool_l, $cfg_l, $seal, $nonce, $root);
    let (_, _) = membership::consume_for_seal($pass, seal);
    assert!(object::id(pool_l) == m.pool_l() && object::id(cfg_l) == pool_l.fee_cfg_id(), E_WRONG_POOL);
    assert!(pool::is_known_root(pool_l, root), E_UNKNOWN_ROOT);
    let (lo, hi) = membership::funds_bind(&seal, nonce);
    assert!($funds(words(vector[root, cfg_l.commit(), lo, hi])), E_FUNDS);
}

/// KEEPER_READ (act 15, D-M7): keys for `outer::keeper_key_id(st_leaf)` go to a member who proves that leaf, under a
/// root of the book, uncovered at the live price, and current: its spend nullifier in a gap of the spent IMT under
/// `imt_root`, a root of the book's ring. `hCtx` carries `DOM_V4KREAD`, which `action::act` never puts there.
/// `st_null` is the read's own nullifier, never looked up. The lender reads here before `outer::prove_fault`.
entry fun seal_approve_keeper_read<C, L>(
    id: vector<u8>,
    book: &StateBook,
    pool_l: &Pool<L>,
    pool_c: &Pool<C>,
    m: &Market<C, L>,
    price: &PriceInfoObject,
    cfg_l: &FeeConfig<L>,
    cfg_c: &FeeConfig<C>,
    key: &PassKey,
    tag: u256,
    nonce: u256,
    pass_proof: vector<u8>,
    proof: vector<u8>,
    st_root: u256,
    st_null: u256,
    st_leaf: u256,
    root_l: u256,
    nulls_l: vector<u256>,
    leaves_l: vector<u256>,
    encs_l: vector<vector<u8>>,
    root_c: u256,
    nulls_c: vector<u256>,
    leaves_c: vector<u256>,
    encs_c: vector<vector<u8>>,
    delivery: vector<u256>,
    h1: u256,
    p_down: u64,
    p_up_spot: u64,
    p_up_ema: u64,
    now_s: u64,
    blobs: vector<vector<u8>>,
    imt_root: u256,
    clock: &Clock,
    ctx: &TxContext,
) {
    let seal = keeper_seal(id, st_leaf, nonce, ctx);
    let pass = membership::from_proof_seal(key, tag, pass_proof, seal, nonce, clock);
    let (kx, ky) = keeper_key::point();
    approve_keeper_read!(
        book, pool_l, pool_c, m, &read_pyth(m, price, clock), cfg_l, cfg_c, pass, seal, proof, st_root, imt_root,
        st_null, st_leaf, root_l, nulls_l, leaves_l, encs_l, root_c, nulls_c, leaves_c, encs_c, delivery, h1, p_down,
        p_up_spot, p_up_ema, now_s, blobs, clock, kx, ky, |publics, proof| loan_action_vk::verify(publics, proof),
    );
}

/// TEST-ONLY market: `seal_approve_keeper_read` on a market bound to the stand-in oracle.
entry fun seal_approve_keeper_read_standin<C, L>(
    id: vector<u8>,
    book: &StateBook,
    pool_l: &Pool<L>,
    pool_c: &Pool<C>,
    m: &Market<C, L>,
    price: &StandinPrice,
    cfg_l: &FeeConfig<L>,
    cfg_c: &FeeConfig<C>,
    key: &PassKey,
    tag: u256,
    nonce: u256,
    pass_proof: vector<u8>,
    proof: vector<u8>,
    st_root: u256,
    st_null: u256,
    st_leaf: u256,
    root_l: u256,
    nulls_l: vector<u256>,
    leaves_l: vector<u256>,
    encs_l: vector<vector<u8>>,
    root_c: u256,
    nulls_c: vector<u256>,
    leaves_c: vector<u256>,
    encs_c: vector<vector<u8>>,
    delivery: vector<u256>,
    h1: u256,
    p_down: u64,
    p_up_spot: u64,
    p_up_ema: u64,
    now_s: u64,
    blobs: vector<vector<u8>>,
    imt_root: u256,
    clock: &Clock,
    ctx: &TxContext,
) {
    let seal = keeper_seal(id, st_leaf, nonce, ctx);
    let pass = membership::from_proof_seal(key, tag, pass_proof, seal, nonce, clock);
    let (kx, ky) = keeper_key::point();
    approve_keeper_read!(
        book, pool_l, pool_c, m, &standin_oracle::read(price, clock), cfg_l, cfg_c, pass, seal, proof, st_root,
        imt_root, st_null, st_leaf, root_l, nulls_l, leaves_l, encs_l, root_c, nulls_c, leaves_c, encs_c, delivery, h1,
        p_down, p_up_spot, p_up_ema, now_s, blobs, clock, kx, ky,
        |publics, proof| loan_action_vk::verify(publics, proof),
    );
}

fun keeper_seal(id: vector<u8>, st_leaf: u256, nonce: u256, ctx: &TxContext): SealContext {
    assert!(id == outer::keeper_key_id(st_leaf), E_KEY_ID);
    viewer_seal(id, nonce, ctx)
}

/// The reading the market accepts, as V3's keeper policy reads it (`move/v3/loan/sources/keeper.move` `read`).
/// `action::checked_publics` refuses a reading of any other oracle or feed.
fun read_pyth<C, L>(m: &Market<C, L>, price: &PriceInfoObject, clock: &Clock): Reading {
    let (oracle, _) = m.oracle_of();
    if (oracle == type_name::with_original_ids<PythOracleInverse>()) pyth_oracle::read_inverse(price, clock)
    else pyth_oracle::read(price, clock)
}

macro fun approve_keeper_read<$C, $L>(
    $book: &StateBook,
    $pool_l: &Pool<$L>,
    $pool_c: &Pool<$C>,
    $m: &Market<$C, $L>,
    $r: &Reading,
    $cfg_l: &FeeConfig<$L>,
    $cfg_c: &FeeConfig<$C>,
    $pass: Membership,
    $seal: SealContext,
    $proof: vector<u8>,
    $st_root: u256,
    $imt_root: u256,
    $st_null: u256,
    $st_leaf: u256,
    $root_l: u256,
    $nulls_l: vector<u256>,
    $leaves_l: vector<u256>,
    $encs_l: vector<vector<u8>>,
    $root_c: u256,
    $nulls_c: vector<u256>,
    $leaves_c: vector<u256>,
    $encs_c: vector<vector<u8>>,
    $delivery: vector<u256>,
    $h1: u256,
    $p_down: u64,
    $p_up_spot: u64,
    $p_up_ema: u64,
    $now_s: u64,
    $blobs: vector<vector<u8>>,
    $clock: &Clock,
    $kx: u256,
    $ky: u256,
    $verify: |vector<u8>, vector<u8>| -> bool,
) {
    let (book, st_root, imt_root) = ($book, $st_root, $imt_root);
    let (nulls_l, leaves_l, encs_l, nulls_c, leaves_c, encs_c) =
        ($nulls_l, $leaves_l, $encs_l, $nulls_c, $leaves_c, $encs_c);
    let (delivery, blobs) = ($delivery, $blobs);
    let (_, _) = membership::consume_for_seal($pass, $seal);
    book.check_version();
    assert!(book.is_known_root(st_root), E_UNKNOWN_ROOT);
    assert!(book.is_known_imt_root(imt_root), E_UNKNOWN_IMT_ROOT);
    let (publics, _) = action::checked_publics(
        $pool_l, $pool_c, $m, $r, $cfg_l, $cfg_c, st_root, $st_null, $st_leaf, $root_l, &nulls_l, &leaves_l, &encs_l,
        $root_c, &nulls_c, &leaves_c, &encs_c, &delivery, $h1, $p_down, $p_up_spot, $p_up_ema, $now_s, &blobs, $clock,
        domains::dom_v4kread(), $kx, $ky, imt_root,
    );
    assert!($verify(publics, $proof), E_BAD_PROOF);
}

fun words(xs: vector<u256>): vector<u8> {
    let mut out = vector[];
    xs.do!(|x| out.append(bcs::to_bytes(&x)));
    out
}

/// `seal_approve_request` after the proof steps: `pass` stands in for `from_proof_seal`, and the funds check
/// answers `funds_ok` and returns the publics it was asked about.
#[test_only]
public fun seal_approve_request_with_pass_for_testing<C, L>(
    id: vector<u8>,
    book: &StateBook,
    leaf: u256,
    m: &Market<C, L>,
    pool_l: &Pool<L>,
    cfg_l: &FeeConfig<L>,
    nonce: u256,
    pass: Membership,
    root: u256,
    funds_ok: bool,
    ctx: &TxContext,
): vector<u8> {
    let seal = request_seal(id, book, leaf, object::id(m), nonce, ctx);
    let mut seen = vector[];
    approve_request!(m, pool_l, cfg_l, pass, seal, nonce, root, |publics| {
        seen = publics;
        funds_ok
    });
    seen
}

/// `seal_approve_keeper_read` after the pass proof, on `r` and the test keeper point, with the Groth16 check
/// answering `proof_ok`. Returns the publics it was asked about.
#[test_only]
public fun seal_approve_keeper_read_with_pass_for_testing<C, L>(
    id: vector<u8>,
    book: &StateBook,
    pool_l: &Pool<L>,
    pool_c: &Pool<C>,
    m: &Market<C, L>,
    r: &Reading,
    cfg_l: &FeeConfig<L>,
    cfg_c: &FeeConfig<C>,
    nonce: u256,
    pass: Membership,
    proof_ok: bool,
    st_root: u256,
    st_null: u256,
    st_leaf: u256,
    root_l: u256,
    nulls_l: vector<u256>,
    leaves_l: vector<u256>,
    encs_l: vector<vector<u8>>,
    root_c: u256,
    nulls_c: vector<u256>,
    leaves_c: vector<u256>,
    encs_c: vector<vector<u8>>,
    delivery: vector<u256>,
    h1: u256,
    p_down: u64,
    p_up_spot: u64,
    p_up_ema: u64,
    now_s: u64,
    blobs: vector<vector<u8>>,
    imt_root: u256,
    clock: &Clock,
    ctx: &TxContext,
): vector<u8> {
    let seal = keeper_seal(id, st_leaf, nonce, ctx);
    let (kx, ky) = keeper_key::test_point();
    let mut seen = vector[];
    approve_keeper_read!(
        book, pool_l, pool_c, m, r, cfg_l, cfg_c, pass, seal, b"proof", st_root, imt_root, st_null, st_leaf, root_l,
        nulls_l, leaves_l, encs_l, root_c, nulls_c, leaves_c, encs_c, delivery, h1, p_down, p_up_spot, p_up_ema, now_s,
        blobs, clock, kx, ky, |publics, _| {
            seen = publics;
            proof_ok
        },
    );
    seen
}

#[test_only]
public fun codes_for_testing(): vector<u64> {
    vector[E_KEY_ID, E_NONCE, E_UNKNOWN_LEAF, E_WRONG_POOL, E_UNKNOWN_ROOT, E_FUNDS, E_BAD_PROOF, E_UNKNOWN_IMT_ROOT]
}
