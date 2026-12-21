/// F7 (keeper key release): what holds whenever a keeper-read policy returns. The Groth16 check passed on the publics
/// `action::checked_publics` builds from the same arguments with slot `DOM_V4KREAD` and the pinned keeper point, on
/// the reading the entry takes from its price object.
module essey_v4_seal_specs::keeper_read;

use essey_v3_config::fee_config::FeeConfig;
use essey_v3_market::market::Market;
use essey_v3_oracle_local::standin::PriceInfoObject as StandinPrice;
use essey_v3_oracle_local::standin_oracle;
use essey_v4::action;
use essey_v4::domains;
use essey_v4::keeper_key;
use essey_v4::loan_action_vk;
use essey_v4::outer;
use essey_v4::seal_policy;
use essey_v4::state_book::StateBook;
use essey_v4_membership::membership::PassKey;
use essey_v4_pool::pool::Pool;
use pyth::price_info::PriceInfoObject;
use sui::clock::Clock;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::seal_policy::seal_approve_keeper_read))]
fun seal_approve_keeper_read_spec<C, L>(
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
    seal_policy::seal_approve_keeper_read(
        id, book, pool_l, pool_c, m, price, cfg_l, cfg_c, key, tag, nonce, pass_proof, proof, st_root, st_null, st_leaf,
        root_l, nulls_l, leaves_l, encs_l, root_c, nulls_c, leaves_c, encs_c, delivery, h1, p_down, p_up_spot, p_up_ema,
        now_s, blobs, imt_root, clock, ctx,
    );
    ensures(id == outer::keeper_key_id(st_leaf));
    ensures(nonce != 0);
    ensures(book.is_known_root(st_root));
    ensures(book.is_known_imt_root(imt_root));
    let (kx, ky) = keeper_key::point();
    let r = seal_policy::read_pyth(m, price, clock);
    let (publics, _) = action::checked_publics(
        pool_l, pool_c, m, &r, cfg_l, cfg_c, st_root, st_null, st_leaf, root_l, &nulls_l, &leaves_l, &encs_l, root_c,
        &nulls_c, &leaves_c, &encs_c, &delivery, h1, p_down, p_up_spot, p_up_ema, now_s, &blobs, clock,
        domains::dom_v4kread(), kx, ky, imt_root,
    );
    ensures(loan_action_vk::verify(publics, proof));
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::seal_policy::seal_approve_keeper_read_standin))]
fun seal_approve_keeper_read_standin_spec<C, L>(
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
    seal_policy::seal_approve_keeper_read_standin(
        id, book, pool_l, pool_c, m, price, cfg_l, cfg_c, key, tag, nonce, pass_proof, proof, st_root, st_null, st_leaf,
        root_l, nulls_l, leaves_l, encs_l, root_c, nulls_c, leaves_c, encs_c, delivery, h1, p_down, p_up_spot, p_up_ema,
        now_s, blobs, imt_root, clock, ctx,
    );
    ensures(id == outer::keeper_key_id(st_leaf));
    ensures(nonce != 0);
    ensures(book.is_known_root(st_root));
    ensures(book.is_known_imt_root(imt_root));
    let (kx, ky) = keeper_key::point();
    let r = standin_oracle::read(price, clock);
    let (publics, _) = action::checked_publics(
        pool_l, pool_c, m, &r, cfg_l, cfg_c, st_root, st_null, st_leaf, root_l, &nulls_l, &leaves_l, &encs_l, root_c,
        &nulls_c, &leaves_c, &encs_c, &delivery, h1, p_down, p_up_spot, p_up_ema, now_s, &blobs, clock,
        domains::dom_v4kread(), kx, ky, imt_root,
    );
    ensures(loan_action_vk::verify(publics, proof));
}
