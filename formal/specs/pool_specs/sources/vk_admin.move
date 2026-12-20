/// Wave 4-E: the functions that make the objects a pool reads its keys and fees from. Each spec gives what a call
/// that returns was given; what it writes is a Lean theorem over the generated model (Proofs/PoolMake.lean),
/// because the objects these functions share are not returned to the caller.
/// `replace_vk_frame`: kind and id kept, version up by one, hash of the new bytes (pool_vk.move:39-43).
/// `issue_vk_kinds`: kind 10, 11 or 12 (pool.move:294). `new_pool_decimals`: a coin of 6 or 9 decimals
/// (pool.move:693-697). `fee_create_field`: a non-zero commit below the field order (fee_config.move:38-39).
module essey_v4_pool_specs::vk_admin;

use essey_v3_config::domains;
use essey_v3_config::fee_config::{Self, FeeAdminCap, FeeConfig};
use essey_v4_pool::pool::{Self, PoolAdminCap};
use essey_v4_pool::pool_vk::VerifyingKey;
use sui::coin_registry::Currency;
use sui::hash::blake2b256;

#[mode(spec), ext(spec_only)]
use prover::prover::{clone, ensures};

#[mode(spec), ext(spec(prove, ignore_abort))]
fun replace_vk_frame(cap: &PoolAdminCap, vk: &mut VerifyingKey, vk_bytes: vector<u8>) {
    let old = clone!(vk);
    let hash = blake2b256(&vk_bytes);
    pool::replace_vk(cap, vk, vk_bytes);
    ensures(vk.kind() == old.kind());
    ensures((vk.version() as u128) == (old.version() as u128) + 1);
    ensures(vk.vk_hash() == hash);
    ensures(object::id(vk) == object::id(old));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun issue_vk_kinds(cap: &PoolAdminCap, kind: u8, vk_bytes: vector<u8>, ctx: &mut TxContext): ID {
    let id = pool::issue_vk(cap, kind, vk_bytes, ctx);
    ensures(kind == 10 || kind == 11 || kind == 12);
    id
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun new_pool_decimals<T>(
    cap: &PoolAdminCap,
    cfg: &FeeConfig<T>,
    relayer_fee: u64,
    currency: &Currency<T>,
    ctx: &mut TxContext,
) {
    let decimals = currency.decimals();
    pool::new_pool(cap, cfg, relayer_fee, currency, ctx);
    ensures(decimals == 6 || decimals == 9);
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun fee_create_field<C>(cap: &FeeAdminCap, init_commit: u256, ctx: &mut TxContext): ID {
    let id = fee_config::create<C>(cap, init_commit, ctx);
    ensures(init_commit != 0 && init_commit < domains::r());
    id
}
