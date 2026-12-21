/// V4-2: the entry points of every loan action, and V4-4's reclaim among them. Move is never told the action: it
/// checks every price and time rule that any action could need, rebuilds the four digests, and applies the same
/// writes on every call: one state nullifier and leaf, two nullifiers and four leaves in each pool, one event.
/// No function here reads `ctx.sender()`. FAULT (act 16) is an ordinary `act_pair` action since P2.1: the proof shows
/// its old leaf in the book's fault tree under a root the call names and the tree's ring holds, so `fault_liquidate`
/// only aborts.
///
/// `act_pair` (P2.2) takes both markets of a coin pair in canonical type order, so its public arguments are the same
/// for either direction; the proof picks the direction under a private bit. `act` and the unpriced lane keep the
/// one-market shape, which names the direction, for the cutover, and fold the empty fault root: no FAULT lands there.
///
/// Every entry takes one V4-3 pass per call (D-M10), bound to the call's `st_null`. SEAM, not built: V4-6 agent
/// limits (`domains::agent_limits_digest`).
///
/// `act_unpriced` (and `_standin`) is `act` with no `Reading`: a zero price in `hCtx`, which the circuit refuses for
/// every action that reads a price (`loan_action.circom` `needsPrice`), open only while `unpriced::assert_open` holds.
module essey_v4::action;

use essey_v3_config::domains::r;
use essey_v3_config::fee_config::FeeConfig;
use essey_v3_market::market::{Self, Market};
use essey_v3_market::price::Reading;
use essey_v3_oracle_local::standin::PriceInfoObject as StandinPrice;
use essey_v4::digests;
use essey_v4::domains;
use essey_v4::floor;
use essey_v4::keeper_key;
use essey_v4::loan_action_vk;
use essey_v4::outer;
use essey_v4::state_book::{Self, StateBook};
use essey_v4::unpriced;
use essey_v4_membership::membership::{Self, Membership};
use essey_v4_pool::pool::{Self, Pool};
use pyth::price_info::PriceInfoObject;
use std::type_name;
use sui::address;
use sui::clock::Clock;
use sui::event;

const NOW_WINDOW_S: u64 = 120;
const NOW_STEP_S: u64 = 15;
const CLOSE_STEP_S: u64 = 300;
/// Sealed request and memo, the V3 lengths (`loan.move:41,43`), filled with random bytes when unused; then the
/// keeper's Seal outer layer, written by every action (`outer::parse_for` fixes its shape and so its length): 1550
/// bytes under Seal set v1, `OUTER_V2_LEN` under `seal_set_v2`, whose two more servers add 65 bytes each.
const BLOB_LENS: vector<u64> = vector[1024, 384, 1550];
const OUTER_V2_LEN: u64 = 1680;
const OUTER_SLOT: u64 = 2;
/// Every action inserts four collateral-pool leaves and Move cannot tell an OPEN or TOPUP from an exit, so every priced
/// call is held to V3's new-business room (`pool.move` `assert_new_business_room`; 2026-12-06 B4). The unpriced
/// lane is not: outside the reserve that check passes, and inside it the lane inserts as an exit (2026-12-06 §2).
/// `act_pair` cannot say which pool is the collateral's without naming the direction, so it holds both.
const NEW_BUSINESS_PAIRS: u64 = 2;
/// The `hDirAB` slot of a one-market call: zero has no known Poseidon preimage, so its proof can only take the
/// market's own direction, with pool L in public slot 2.
const NO_DIR: u256 = 0;

const E_WRONG_POOL: u64 = 47_050;
const E_FEE_CFG: u64 = 47_051;
const E_FIELD: u64 = 47_052;
const E_NOW_STEP: u64 = 47_053;
const E_NOW: u64 = 47_054;
const E_PRICE_WINDOW: u64 = 47_055;
const E_BLOB_LEN: u64 = 47_056;
const E_PASS_ROOM: u64 = 47_057;
const E_BAD_PROOF: u64 = 47_058;
const E_FAULT_MOVED: u64 = 47_059;
const E_PAIR_ORDER: u64 = 47_090;
const E_FAULT_ROOT: u64 = 47_091;

/// Witness the pool admin allows in both pools of a market (`pool::allow_room`).
public struct LoanW4 has drop {}

/// One shape for every one-market action. `index` is `state_book::apply`'s `tree << 32 | position`, the position
/// rising by one per call of any kind. `delivery` is the fifteen lender and fee values; the keeper's part is `h1` and
/// the Seal outer layer in `blobs`.
public struct Acted has copy, drop {
    st_null: u256,
    st_leaf: u256,
    index: u64,
    pool_l: ID,
    pool_c: ID,
    delivery: vector<u256>,
    h1: u256,
    blobs: vector<vector<u8>>,
}

/// Emitted by nothing since P2.1; kept because an upgrade may not drop a struct.
#[allow(unused_field)]
public struct FaultLiquidated has copy, drop {
    st_null: u256,
    leaf: u256,
    pool_l: ID,
    pool_c: ID,
}

/// `act_pair`'s event: `Acted` with the pools in canonical type order, so it names no direction. `index` shares
/// `Acted`'s order.
public struct Acted2 has copy, drop {
    st_null: u256,
    st_leaf: u256,
    index: u64,
    pool_a: ID,
    pool_b: ID,
    delivery: vector<u256>,
    h1: u256,
    blobs: vector<vector<u8>>,
}

public fun act<C, L>(
    book: &mut StateBook,
    pool_l: &mut Pool<L>,
    pool_c: &mut Pool<C>,
    m: &Market<C, L>,
    r: &Reading,
    cfg_l: &FeeConfig<L>,
    cfg_c: &FeeConfig<C>,
    pass: Membership,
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
    clock: &Clock,
) {
    consume_pass(pass, st_null);
    let (kx, ky) = keeper_key::point();
    act_by!(
        book, pool_l, pool_c, m, r, cfg_l, cfg_c, proof, st_root, st_null, st_leaf, root_l, nulls_l, leaves_l, encs_l,
        root_c, nulls_c, leaves_c, encs_c, delivery, h1, p_down, p_up_spot, p_up_ema, now_s, blobs, clock, kx, ky,
        |publics, proof| loan_action_vk::verify(publics, proof),
    )
}

/// Both directions of the coin pair `A < B` (`type_name::with_original_ids` strings): `m_ab` lends B against A,
/// `m_ba` lends A against B, and both readings are checked on every call. `prices_*` is `[p_down, p_up_spot,
/// p_up_ema]` of that market. `fault_root` is any root of the fault ring, as `st_root` is of the book's.
public fun act_pair<A, B>(
    book: &mut StateBook,
    pool_a: &mut Pool<A>,
    pool_b: &mut Pool<B>,
    m_ab: &Market<A, B>,
    m_ba: &Market<B, A>,
    r_ab: &Reading,
    r_ba: &Reading,
    cfg_a: &FeeConfig<A>,
    cfg_b: &FeeConfig<B>,
    pass: Membership,
    proof: vector<u8>,
    st_root: u256,
    fault_root: u256,
    st_null: u256,
    st_leaf: u256,
    root_a: u256,
    nulls_a: vector<u256>,
    leaves_a: vector<u256>,
    encs_a: vector<vector<u8>>,
    root_b: u256,
    nulls_b: vector<u256>,
    leaves_b: vector<u256>,
    encs_b: vector<vector<u8>>,
    delivery: vector<u256>,
    h1: u256,
    prices_ab: vector<u64>,
    prices_ba: vector<u64>,
    now_s: u64,
    blobs: vector<vector<u8>>,
    clock: &Clock,
) {
    consume_pass(pass, st_null);
    let (kx, ky) = keeper_key::point();
    act_pair_by!(
        book, pool_a, pool_b, m_ab, m_ba, r_ab, r_ba, cfg_a, cfg_b, proof, st_root, fault_root, st_null, st_leaf,
        root_a, nulls_a, leaves_a, encs_a, root_b, nulls_b, leaves_b, encs_b, delivery, h1, prices_ab, prices_ba, now_s,
        blobs, clock, kx, ky, |publics, proof| loan_action_vk::verify(publics, proof),
    )
}

/// The unpriced lane on a Pyth market (`unpriced::pyth_down`).
public fun act_unpriced<C, L>(
    book: &mut StateBook,
    pool_l: &mut Pool<L>,
    pool_c: &mut Pool<C>,
    m: &Market<C, L>,
    price: &PriceInfoObject,
    cfg_l: &FeeConfig<L>,
    cfg_c: &FeeConfig<C>,
    pass: Membership,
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
    now_s: u64,
    blobs: vector<vector<u8>>,
    clock: &Clock,
) {
    unpriced::assert_open(unpriced::pyth_down(m, price, clock), pool_c, NEW_BUSINESS_PAIRS);
    consume_pass(pass, st_null);
    let (kx, ky) = keeper_key::point();
    act_unpriced_by!(
        book, pool_l, pool_c, m, cfg_l, cfg_c, proof, st_root, st_null, st_leaf, root_l, nulls_l, leaves_l, encs_l,
        root_c, nulls_c, leaves_c, encs_c, delivery, h1, now_s, blobs, clock, kx, ky,
        |publics, proof| loan_action_vk::verify(publics, proof),
    )
}

/// TEST-ONLY market: `act_unpriced` on a market bound to the stand-in oracle (`unpriced::standin_down`).
public fun act_unpriced_standin<C, L>(
    book: &mut StateBook,
    pool_l: &mut Pool<L>,
    pool_c: &mut Pool<C>,
    m: &Market<C, L>,
    price: &StandinPrice,
    cfg_l: &FeeConfig<L>,
    cfg_c: &FeeConfig<C>,
    pass: Membership,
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
    now_s: u64,
    blobs: vector<vector<u8>>,
    clock: &Clock,
) {
    unpriced::assert_open(unpriced::standin_down(m, price, clock), pool_c, NEW_BUSINESS_PAIRS);
    consume_pass(pass, st_null);
    let (kx, ky) = keeper_key::point();
    act_unpriced_by!(
        book, pool_l, pool_c, m, cfg_l, cfg_c, proof, st_root, st_null, st_leaf, root_l, nulls_l, leaves_l, encs_l,
        root_c, nulls_c, leaves_c, encs_c, delivery, h1, now_s, blobs, clock, kx, ky,
        |publics, proof| loan_action_vk::verify(publics, proof),
    )
}

/// A SPEND pass over `st_null` in the room `pass_room(st_null)`: the tag is fresh on every call, so no two actions of
/// one member share one, and a proof made for one call is refused on any other.
fun consume_pass(pass: Membership, st_null: u256) {
    let (_, room) = membership::consume_for_spend(pass, st_null);
    assert!(room == pass_room(st_null), E_PASS_ROOM);
}

public fun pass_room(st_null: u256): ID { object::id_from_address(address::from_u256(st_null)) }

/// Moved into `act` and `act_pair` by P2.1; the signature stays because an upgrade may not change it.
public fun fault_liquidate<C, L>(
    _book: &mut StateBook,
    _pool_l: &mut Pool<L>,
    _pool_c: &mut Pool<C>,
    _m: &Market<C, L>,
    _r: &Reading,
    _cfg_l: &FeeConfig<L>,
    _cfg_c: &FeeConfig<C>,
    _proof: vector<u8>,
    _st_root: u256,
    _st_null: u256,
    _st_leaf: u256,
    _root_l: u256,
    _nulls_l: vector<u256>,
    _leaves_l: vector<u256>,
    _encs_l: vector<vector<u8>>,
    _root_c: u256,
    _nulls_c: vector<u256>,
    _leaves_c: vector<u256>,
    _encs_c: vector<vector<u8>>,
    _delivery: vector<u256>,
    _h1: u256,
    _p_down: u64,
    _p_up_spot: u64,
    _p_up_ema: u64,
    _now_s: u64,
    _blobs: vector<vector<u8>>,
    _clock: &Clock,
) {
    abort E_FAULT_MOVED
}

/// The priced one-market lane: the publics over `r` and the prices, then the writes, held to the collateral pool's
/// new-business room.
macro fun act_by<$C, $L>(
    $book: &mut StateBook,
    $pool_l: &mut Pool<$L>,
    $pool_c: &mut Pool<$C>,
    $m: &Market<$C, $L>,
    $r: &Reading,
    $cfg_l: &FeeConfig<$L>,
    $cfg_c: &FeeConfig<$C>,
    $proof: vector<u8>,
    $st_root: u256,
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
    let (book, pool_l, pool_c, m, r, cfg_l, cfg_c, proof) = ($book, $pool_l, $pool_c, $m, $r, $cfg_l, $cfg_c, $proof);
    let (st_root, st_null, st_leaf, root_l, nulls_l, leaves_l, encs_l) =
        ($st_root, $st_null, $st_leaf, $root_l, $nulls_l, $leaves_l, $encs_l);
    let (root_c, nulls_c, leaves_c, encs_c, delivery, h1) = ($root_c, $nulls_c, $leaves_c, $encs_c, $delivery, $h1);
    let (p_down, p_up_spot, p_up_ema, now_s, blobs, clock) = ($p_down, $p_up_spot, $p_up_ema, $now_s, $blobs, $clock);
    let (publics, ext) = checked_publics(
        pool_l, pool_c, m, r, cfg_l, cfg_c, st_root, st_null, st_leaf, root_l, &nulls_l, &leaves_l, &encs_l, root_c,
        &nulls_c, &leaves_c, &encs_c, &delivery, h1, p_down, p_up_spot, p_up_ema, now_s, &blobs, clock, 0, $kx, $ky, 0,
    );
    let index = apply_by!(
        book, pool_l, pool_c, publics, ext, proof, st_root, st_null, st_leaf, root_l, nulls_l, leaves_l, encs_l, root_c,
        nulls_c, leaves_c, encs_c, delivery, h1, blobs, false, true, $verify,
    );
    let (pool_l, pool_c) = (object::id(pool_l), object::id(pool_c));
    event::emit(Acted { st_null, st_leaf, index, pool_l, pool_c, delivery, h1, blobs });
}

/// The pair lane: both markets' checks and direction digests, then the writes, held to both pools' new-business room.
macro fun act_pair_by<$A, $B>(
    $book: &mut StateBook,
    $pool_a: &mut Pool<$A>,
    $pool_b: &mut Pool<$B>,
    $m_ab: &Market<$A, $B>,
    $m_ba: &Market<$B, $A>,
    $r_ab: &Reading,
    $r_ba: &Reading,
    $cfg_a: &FeeConfig<$A>,
    $cfg_b: &FeeConfig<$B>,
    $proof: vector<u8>,
    $st_root: u256,
    $fault_root: u256,
    $st_null: u256,
    $st_leaf: u256,
    $root_a: u256,
    $nulls_a: vector<u256>,
    $leaves_a: vector<u256>,
    $encs_a: vector<vector<u8>>,
    $root_b: u256,
    $nulls_b: vector<u256>,
    $leaves_b: vector<u256>,
    $encs_b: vector<vector<u8>>,
    $delivery: vector<u256>,
    $h1: u256,
    $prices_ab: vector<u64>,
    $prices_ba: vector<u64>,
    $now_s: u64,
    $blobs: vector<vector<u8>>,
    $clock: &Clock,
    $kx: u256,
    $ky: u256,
    $verify: |vector<u8>, vector<u8>| -> bool,
) {
    let (book, pool_a, pool_b, m_ab, m_ba, r_ab, r_ba) = ($book, $pool_a, $pool_b, $m_ab, $m_ba, $r_ab, $r_ba);
    let (cfg_a, cfg_b, proof, st_root, st_null, st_leaf) = ($cfg_a, $cfg_b, $proof, $st_root, $st_null, $st_leaf);
    let (root_a, nulls_a, leaves_a, encs_a) = ($root_a, $nulls_a, $leaves_a, $encs_a);
    let (root_b, nulls_b, leaves_b, encs_b) = ($root_b, $nulls_b, $leaves_b, $encs_b);
    let (delivery, h1, prices_ab, prices_ba, now_s, blobs, clock) =
        ($delivery, $h1, $prices_ab, $prices_ba, $now_s, $blobs, $clock);
    assert_pair_order<$A, $B>();
    let fault_root = $fault_root;
    assert!(book.is_known_fault_root(fault_root), E_FAULT_ROOT);
    let dir_ab = priced_dir(pool_b, pool_a, m_ab, r_ab, cfg_b, cfg_a, &prices_ab);
    let dir_ba = priced_dir(pool_a, pool_b, m_ba, r_ba, cfg_a, cfg_b, &prices_ba);
    let (publics, ext) = publics_of(
        dir_ab, dir_ba, st_root, st_null, st_leaf, root_a, &nulls_a, &leaves_a, &encs_a, root_b, &nulls_b, &leaves_b,
        &encs_b, &delivery, h1, now_s, &blobs, clock, 0, $kx, $ky, fault_root, 0,
    );
    let index = apply_by!(
        book, pool_a, pool_b, publics, ext, proof, st_root, st_null, st_leaf, root_a, nulls_a, leaves_a, encs_a, root_b,
        nulls_b, leaves_b, encs_b, delivery, h1, blobs, true, true, $verify,
    );
    let (pool_a, pool_b) = (object::id(pool_a), object::id(pool_b));
    event::emit(Acted2 { st_null, st_leaf, index, pool_a, pool_b, delivery, h1, blobs });
}

/// The writes every call makes once `verify` accepts `publics`: pool X takes public slot 2's rows, pool Y slot 3's.
/// `$room_x`, `$room_y` hold that pool to the new-business room. Returns the new leaf's index.
macro fun apply_by<$X, $Y>(
    $book: &mut StateBook,
    $pool_x: &mut Pool<$X>,
    $pool_y: &mut Pool<$Y>,
    $publics: vector<u8>,
    $ext: u256,
    $proof: vector<u8>,
    $st_root: u256,
    $st_null: u256,
    $st_leaf: u256,
    $root_x: u256,
    $nulls_x: vector<u256>,
    $leaves_x: vector<u256>,
    $encs_x: vector<vector<u8>>,
    $root_y: u256,
    $nulls_y: vector<u256>,
    $leaves_y: vector<u256>,
    $encs_y: vector<vector<u8>>,
    $delivery: vector<u256>,
    $h1: u256,
    $blobs: vector<vector<u8>>,
    $room_x: bool,
    $room_y: bool,
    $verify: |vector<u8>, vector<u8>| -> bool,
): u64 {
    let (book, pool_x, pool_y, publics, ext, proof) = ($book, $pool_x, $pool_y, $publics, $ext, $proof);
    let (st_root, st_null, st_leaf, root_x, nulls_x, leaves_x, encs_x) =
        ($st_root, $st_null, $st_leaf, $root_x, $nulls_x, $leaves_x, $encs_x);
    let (root_y, nulls_y, leaves_y, encs_y, delivery, h1, blobs) =
        ($root_y, $nulls_y, $leaves_y, $encs_y, $delivery, $h1, $blobs);
    assert!($verify(publics, proof), E_BAD_PROOF);
    if ($room_x) pool::assert_new_business_room(pool_x, NEW_BUSINESS_PAIRS);
    if ($room_y) pool::assert_new_business_room(pool_y, NEW_BUSINESS_PAIRS);
    let outer = outer::parse_for(st_leaf, blobs[OUTER_SLOT]);
    let index = book.apply(st_root, st_null, st_leaf, delivery, h1, outer, ext);
    pool::room_apply(pool_x, LoanW4 {}, root_x, nulls_x, leaves_x, encs_x);
    pool::room_apply(pool_y, LoanW4 {}, root_y, nulls_y, leaves_y, encs_y);
    index
}

/// The unpriced lane after its door: the publics over the zero price, slot 0, applied as an exit.
macro fun act_unpriced_by<$C, $L>(
    $book: &mut StateBook,
    $pool_l: &mut Pool<$L>,
    $pool_c: &mut Pool<$C>,
    $m: &Market<$C, $L>,
    $cfg_l: &FeeConfig<$L>,
    $cfg_c: &FeeConfig<$C>,
    $proof: vector<u8>,
    $st_root: u256,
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
    $now_s: u64,
    $blobs: vector<vector<u8>>,
    $clock: &Clock,
    $kx: u256,
    $ky: u256,
    $verify: |vector<u8>, vector<u8>| -> bool,
) {
    let (book, pool_l, pool_c, m, cfg_l, cfg_c, proof) = ($book, $pool_l, $pool_c, $m, $cfg_l, $cfg_c, $proof);
    let (st_root, st_null, st_leaf, root_l, nulls_l, leaves_l, encs_l) =
        ($st_root, $st_null, $st_leaf, $root_l, $nulls_l, $leaves_l, $encs_l);
    let (root_c, nulls_c, leaves_c, encs_c, delivery, h1) = ($root_c, $nulls_c, $leaves_c, $encs_c, $delivery, $h1);
    let (now_s, blobs, clock) = ($now_s, $blobs, $clock);
    let h_dir = dir_of(pool_l, pool_c, m, cfg_l, cfg_c, digests::prices(0, 0, 0, &vector[0, 0, 0], 0));
    let (publics, ext) = publics_of(
        NO_DIR, h_dir, st_root, st_null, st_leaf, root_l, &nulls_l, &leaves_l, &encs_l, root_c, &nulls_c, &leaves_c,
        &encs_c, &delivery, h1, now_s, &blobs, clock, 0, $kx, $ky, state_book::no_fault_root(), 0,
    );
    let index = apply_by!(
        book, pool_l, pool_c, publics, ext, proof, st_root, st_null, st_leaf, root_l, nulls_l, leaves_l, encs_l, root_c,
        nulls_c, leaves_c, encs_c, delivery, h1, blobs, false, false, $verify,
    );
    let (pool_l, pool_c) = (object::id(pool_l), object::id(pool_c));
    event::emit(Acted { st_null, st_leaf, index, pool_l, pool_c, delivery, h1, blobs });
}

/// Every check on the inputs of a one-market `loan_action` proof, and its public inputs with `slot` in `hCtx`; `ext`
/// for the book. The Seal policy calls it too, so a read is judged on the same digests as an action. It folds the
/// empty fault root: the live one let any `prove_fault` stale every proof in flight (review r1 F-1). `imt_root` is 0
/// on every entry; only the keeper read folds a spent-IMT root.
public(package) fun checked_publics<C, L>(
    pool_l: &Pool<L>,
    pool_c: &Pool<C>,
    m: &Market<C, L>,
    r: &Reading,
    cfg_l: &FeeConfig<L>,
    cfg_c: &FeeConfig<C>,
    st_root: u256,
    st_null: u256,
    st_leaf: u256,
    root_l: u256,
    nulls_l: &vector<u256>,
    leaves_l: &vector<u256>,
    encs_l: &vector<vector<u8>>,
    root_c: u256,
    nulls_c: &vector<u256>,
    leaves_c: &vector<u256>,
    encs_c: &vector<vector<u8>>,
    delivery: &vector<u256>,
    h1: u256,
    p_down: u64,
    p_up_spot: u64,
    p_up_ema: u64,
    now_s: u64,
    blobs: &vector<vector<u8>>,
    clock: &Clock,
    slot: u256,
    kx: u256,
    ky: u256,
    imt_root: u256,
): (vector<u8>, u256) {
    let h_dir = priced_dir(pool_l, pool_c, m, r, cfg_l, cfg_c, &vector[p_down, p_up_spot, p_up_ema]);
    publics_of(
        NO_DIR, h_dir, st_root, st_null, st_leaf, root_l, nulls_l, leaves_l, encs_l, root_c, nulls_c, leaves_c,
        encs_c, delivery, h1, now_s, blobs, clock, slot, kx, ky, state_book::no_fault_root(), imt_root,
    )
}

/// One market's direction digest over its reading: `prices` is `[p_down, p_up_spot, p_up_ema]`, each inside the
/// market's windows.
fun priced_dir<C, L>(
    pool_l: &Pool<L>,
    pool_c: &Pool<C>,
    m: &Market<C, L>,
    r: &Reading,
    cfg_l: &FeeConfig<L>,
    cfg_c: &FeeConfig<C>,
    prices: &vector<u64>,
): u256 {
    m.assert_reading(r);
    assert!(prices.length() == 3, E_PRICE_WINDOW);
    let (p_down, p_up_spot, p_up_ema) = (prices[0], prices[1], prices[2]);
    assert!(
        market::open_price_ok(r, p_down, p_down) && market::liquidate_price_ok(r, p_up_spot, p_up_ema),
        E_PRICE_WINDOW,
    );
    let h_px = digests::prices(p_down, p_up_spot, p_up_ema, &floor::floors(r), r.expo());
    dir_of(pool_l, pool_c, m, cfg_l, cfg_c, h_px)
}

/// The checks that read no price, and `hDir` over the price digest `h_px`.
fun dir_of<C, L>(
    pool_l: &Pool<L>,
    pool_c: &Pool<C>,
    m: &Market<C, L>,
    cfg_l: &FeeConfig<L>,
    cfg_c: &FeeConfig<C>,
    h_px: u256,
): u256 {
    let (pool_l_id, pool_c_id) = (object::id(pool_l), object::id(pool_c));
    assert!(pool_l_id == m.pool_l() && pool_c_id == m.pool_c(), E_WRONG_POOL);
    assert!(object::id(cfg_l) == pool_l.fee_cfg_id() && object::id(cfg_c) == pool_c.fee_cfg_id(), E_FEE_CFG);
    digests::dir(digests::venue(object::id(m), pool_l_id, pool_c_id), h_px, market_cfg(m, cfg_l, cfg_c), m.ltv_limit())
}

/// The eight publics in the circuit's order: slot 2 is `Poseidon8(DOM_V4L, pool X rows)`, slot 3
/// `Poseidon8(DOM_V4C, pool Y rows)`, X = L and Y = C for one market, X = A and Y = B for a pair.
fun publics_of(
    h_dir_ab: u256,
    h_dir_ba: u256,
    st_root: u256,
    st_null: u256,
    st_leaf: u256,
    root_x: u256,
    nulls_x: &vector<u256>,
    leaves_x: &vector<u256>,
    encs_x: &vector<vector<u8>>,
    root_y: u256,
    nulls_y: &vector<u256>,
    leaves_y: &vector<u256>,
    encs_y: &vector<vector<u8>>,
    delivery: &vector<u256>,
    h1: u256,
    now_s: u64,
    blobs: &vector<vector<u8>>,
    clock: &Clock,
    slot: u256,
    kx: u256,
    ky: u256,
    fault_root: u256,
    imt_root: u256,
): (vector<u8>, u256) {
    assert_now(now_s, clock);
    assert_blobs(blobs);
    assert!(in_field(&vector[st_root, st_null, st_leaf, root_x, root_y, h1]) && in_field(delivery), E_FIELD);
    let ext = digests::ext(encs_x, encs_y, blobs);
    let h_ctx = digests::ctx2(
        h_dir_ab,
        h_dir_ba,
        now_s,
        grid_start_s(clock),
        ext,
        slot,
        kx,
        ky,
        h1,
        fault_root,
    );
    let publics = digests::public_inputs_bytes(vector[
        st_null,
        st_leaf,
        digests::pool_rows(domains::dom_v4l(), root_x, nulls_x, leaves_x),
        digests::pool_rows(domains::dom_v4c(), root_y, nulls_y, leaves_y),
        digests::delivery(delivery),
        h_ctx,
        st_root,
        imt_root,
    ]);
    (publics, ext)
}

/// One call shape per pair: a second order would name the direction by its type arguments alone.
fun assert_pair_order<A, B>() {
    let a = type_name::with_original_ids<A>().into_string().into_bytes();
    let b = type_name::with_original_ids<B>().into_string().into_bytes();
    assert!(lex_lt(&a, &b), E_PAIR_ORDER);
}

fun lex_lt(a: &vector<u8>, b: &vector<u8>): bool {
    let n = a.length().min(b.length());
    let mut i = 0;
    while (i < n) {
        if (a[i] != b[i]) return a[i] < b[i];
        i = i + 1;
    };
    a.length() < b.length()
}

/// `StateCfg` of the live market: both pools' current fee commits and versions, the market's rates and decimals,
/// and its heartbeat gap.
public fun market_cfg<C, L>(m: &Market<C, L>, cfg_l: &FeeConfig<L>, cfg_c: &FeeConfig<C>): u256 {
    let (_, liq_bps, bonus_bps, keeper_liq_bps, keeper_default_bps) = m.params();
    let (c_dec, l_dec) = m.decimals();
    digests::market_cfg(
        cfg_l.commit(), cfg_l.version(), cfg_c.commit(), cfg_c.version(), liq_bps, bonus_bps, keeper_liq_bps,
        keeper_default_bps, c_dec, l_dec, floor::hb_gap_s(m),
    )
}

/// The clock's second rounded up to the close grid. OPEN and REFI_OPEN prove their hidden close against it.
public fun grid_start_s(clock: &Clock): u64 {
    (clock.timestamp_ms() / 1000).div_ceil(CLOSE_STEP_S) * CLOSE_STEP_S
}

/// `now_s` is on the 15 s grid, not ahead of the clock's second and at most `NOW_WINDOW_S` behind it.
fun assert_now(now_s: u64, clock: &Clock) {
    assert!(now_s % NOW_STEP_S == 0, E_NOW_STEP);
    let clock_s = clock.timestamp_ms() / 1000;
    assert!(now_s <= clock_s && clock_s - now_s <= NOW_WINDOW_S, E_NOW);
}

fun assert_blobs(blobs: &vector<vector<u8>>) {
    let lens = BLOB_LENS;
    assert!(blobs.length() == lens.length(), E_BLOB_LEN);
    lens.length().do!(|i| {
        let len = blobs[i].length();
        assert!(len == lens[i] || i == OUTER_SLOT && len == OUTER_V2_LEN, E_BLOB_LEN);
    });
}

fun in_field(xs: &vector<u256>): bool { xs.all!(|x| *x < r()) }

public fun blob_lens(): vector<u64> { BLOB_LENS }

/// `act` with the Groth16 check replaced by "accept" and the keeper point by `keeper_key::test_point`, returning the
/// publics it would have checked. No fixture proof exists for these worlds; every other line of the entry runs as
/// published.
#[test_only]
public fun act_unverified_for_testing<C, L>(
    book: &mut StateBook,
    pool_l: &mut Pool<L>,
    pool_c: &mut Pool<C>,
    m: &Market<C, L>,
    r: &Reading,
    cfg_l: &FeeConfig<L>,
    cfg_c: &FeeConfig<C>,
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
    clock: &Clock,
): vector<u8> {
    let (kx, ky) = keeper_key::test_point();
    let mut seen = vector[];
    act_by!(
        book, pool_l, pool_c, m, r, cfg_l, cfg_c, proof, st_root, st_null, st_leaf, root_l, nulls_l, leaves_l, encs_l,
        root_c, nulls_c, leaves_c, encs_c, delivery, h1, p_down, p_up_spot, p_up_ema, now_s, blobs, clock, kx, ky,
        |publics, _| {
            seen = publics;
            true
        },
    );
    seen
}

/// `act_pair` as `act_unverified_for_testing` runs `act`, with no pass.
#[test_only]
public fun act_pair_unverified_for_testing<A, B>(
    book: &mut StateBook,
    pool_a: &mut Pool<A>,
    pool_b: &mut Pool<B>,
    m_ab: &Market<A, B>,
    m_ba: &Market<B, A>,
    r_ab: &Reading,
    r_ba: &Reading,
    cfg_a: &FeeConfig<A>,
    cfg_b: &FeeConfig<B>,
    proof: vector<u8>,
    st_root: u256,
    fault_root: u256,
    st_null: u256,
    st_leaf: u256,
    root_a: u256,
    nulls_a: vector<u256>,
    leaves_a: vector<u256>,
    encs_a: vector<vector<u8>>,
    root_b: u256,
    nulls_b: vector<u256>,
    leaves_b: vector<u256>,
    encs_b: vector<vector<u8>>,
    delivery: vector<u256>,
    h1: u256,
    prices_ab: vector<u64>,
    prices_ba: vector<u64>,
    now_s: u64,
    blobs: vector<vector<u8>>,
    clock: &Clock,
): vector<u8> {
    let (kx, ky) = keeper_key::test_point();
    let mut seen = vector[];
    act_pair_by!(
        book, pool_a, pool_b, m_ab, m_ba, r_ab, r_ba, cfg_a, cfg_b, proof, st_root, fault_root, st_null, st_leaf,
        root_a, nulls_a, leaves_a, encs_a, root_b, nulls_b, leaves_b, encs_b, delivery, h1, prices_ab, prices_ba, now_s,
        blobs, clock, kx, ky, |publics, _| {
            seen = publics;
            true
        },
    );
    seen
}

/// `act` with its Groth16 check, the keeper point `keeper_key::test_point` and no pass: `keeper_key::point` aborts
/// until the key is set, so this is the one way a test reaches `apply_by`'s check on a real verdict.
#[test_only]
public fun act_verified_for_testing<C, L>(
    book: &mut StateBook,
    pool_l: &mut Pool<L>,
    pool_c: &mut Pool<C>,
    m: &Market<C, L>,
    r: &Reading,
    cfg_l: &FeeConfig<L>,
    cfg_c: &FeeConfig<C>,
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
    clock: &Clock,
) {
    let (kx, ky) = keeper_key::test_point();
    act_by!(
        book, pool_l, pool_c, m, r, cfg_l, cfg_c, proof, st_root, st_null, st_leaf, root_l, nulls_l, leaves_l, encs_l,
        root_c, nulls_c, leaves_c, encs_c, delivery, h1, p_down, p_up_spot, p_up_ema, now_s, blobs, clock, kx, ky,
        |publics, proof| loan_action_vk::verify(publics, proof),
    )
}

/// `act_unpriced` as `act_unverified_for_testing` runs `act`.
#[test_only]
public fun act_unpriced_unverified_for_testing<C, L>(
    book: &mut StateBook,
    pool_l: &mut Pool<L>,
    pool_c: &mut Pool<C>,
    m: &Market<C, L>,
    price: &PriceInfoObject,
    cfg_l: &FeeConfig<L>,
    cfg_c: &FeeConfig<C>,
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
    now_s: u64,
    blobs: vector<vector<u8>>,
    clock: &Clock,
): vector<u8> {
    unpriced::assert_open(unpriced::pyth_down(m, price, clock), pool_c, NEW_BUSINESS_PAIRS);
    let (kx, ky) = keeper_key::test_point();
    let mut seen = vector[];
    act_unpriced_by!(
        book, pool_l, pool_c, m, cfg_l, cfg_c, proof, st_root, st_null, st_leaf, root_l, nulls_l, leaves_l, encs_l,
        root_c, nulls_c, leaves_c, encs_c, delivery, h1, now_s, blobs, clock, kx, ky, |publics, _| {
            seen = publics;
            true
        },
    );
    seen
}

/// `act_unpriced_standin` as `act_unverified_for_testing` runs `act`.
#[test_only]
public fun act_unpriced_standin_unverified_for_testing<C, L>(
    book: &mut StateBook,
    pool_l: &mut Pool<L>,
    pool_c: &mut Pool<C>,
    m: &Market<C, L>,
    price: &StandinPrice,
    cfg_l: &FeeConfig<L>,
    cfg_c: &FeeConfig<C>,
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
    now_s: u64,
    blobs: vector<vector<u8>>,
    clock: &Clock,
): vector<u8> {
    unpriced::assert_open(unpriced::standin_down(m, price, clock), pool_c, NEW_BUSINESS_PAIRS);
    let (kx, ky) = keeper_key::test_point();
    let mut seen = vector[];
    act_unpriced_by!(
        book, pool_l, pool_c, m, cfg_l, cfg_c, proof, st_root, st_null, st_leaf, root_l, nulls_l, leaves_l, encs_l,
        root_c, nulls_c, leaves_c, encs_c, delivery, h1, now_s, blobs, clock, kx, ky, |publics, _| {
            seen = publics;
            true
        },
    );
    seen
}

#[test_only]
public fun acted_parts(e: &Acted): (u256, u256, u64, ID, ID, vector<u256>, u256, vector<vector<u8>>) {
    (e.st_null, e.st_leaf, e.index, e.pool_l, e.pool_c, e.delivery, e.h1, e.blobs)
}

#[test_only]
public fun acted_for_testing(
    st_null: u256,
    st_leaf: u256,
    index: u64,
    pool_l: ID,
    pool_c: ID,
    delivery: vector<u256>,
    h1: u256,
    blobs: vector<vector<u8>>,
): Acted {
    Acted { st_null, st_leaf, index, pool_l, pool_c, delivery, h1, blobs }
}

#[test_only]
public fun acted2_for_testing(
    st_null: u256,
    st_leaf: u256,
    index: u64,
    pool_a: ID,
    pool_b: ID,
    delivery: vector<u256>,
    h1: u256,
    blobs: vector<vector<u8>>,
): Acted2 {
    Acted2 { st_null, st_leaf, index, pool_a, pool_b, delivery, h1, blobs }
}

#[test_only]
public fun acted2_parts(e: &Acted2): (u256, u256, u64, ID, ID, vector<u256>, u256, vector<vector<u8>>) {
    (e.st_null, e.st_leaf, e.index, e.pool_a, e.pool_b, e.delivery, e.h1, e.blobs)
}

#[test_only]
public fun codes_for_testing(): vector<u64> {
    vector[
        E_WRONG_POOL,
        E_FEE_CFG,
        E_FIELD,
        E_NOW_STEP,
        E_NOW,
        E_PRICE_WINDOW,
        E_BLOB_LEN,
        E_PASS_ROOM,
        E_BAD_PROOF,
        E_FAULT_MOVED,
        E_PAIR_ORDER,
        E_FAULT_ROOT,
    ]
}
