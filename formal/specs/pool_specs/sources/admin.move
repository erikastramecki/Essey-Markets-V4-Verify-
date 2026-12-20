/// L1 admin: `set_mode` stores `mode` only when `mode <= 2`, and it does not move balance or faucet.
/// `take_faucet` runs only in mode 2 and moves the faucet reserve out, leaving balance unchanged.
/// L1.25, G1: the `*_admin_frame` specs give, for each function that takes `&PoolAdminCap` and `&mut Pool`, what a
/// call that returns leaves alone: `balance`, `faucet` and `mode` where the function is not the one that writes
/// them, and the pinned key of every kind (`vk_version`, `vk_hash` for kinds 10, 11 and 12) unless it is `pin_vk`.
/// L1.15, L1.28: `pin_vk_pins` gives what `pin_vk` refuses and writes.
module essey_v4_pool_specs::admin;

use essey_v3_config::fee_config::FeeConfig;
use essey_v4_pool::pool::{Self, Pool, PoolAdminCap};
use essey_v4_pool::pool_vk::VerifyingKey;
use sui::coin::Coin;

#[mode(spec), ext(spec_only)]
use prover::prover::{clone, ensures};

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_pool::pool::set_mode))]
fun set_mode_spec<T>(_cap: &PoolAdminCap, p: &mut Pool<T>, mode: u8) {
    let old = clone!(p);
    pool::set_mode(_cap, p, mode);
    ensures(p.mode_for_spec() == mode);
    ensures(mode <= 2);
    ensures(p.balance_value_for_spec() == old.balance_value_for_spec());
    ensures(p.faucet_value_for_spec() == old.faucet_value_for_spec());
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_pool::pool::take_faucet))]
fun take_faucet_spec<T>(_cap: &PoolAdminCap, p: &mut Pool<T>, ctx: &mut TxContext): Coin<T> {
    let old = clone!(p);
    let coin = pool::take_faucet(_cap, p, ctx);
    ensures(old.mode_for_spec() == 2);
    ensures(p.balance_value_for_spec() == old.balance_value_for_spec());
    ensures(p.faucet_value_for_spec() == 0);
    ensures(coin.value() == old.faucet_value_for_spec());
    coin
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun allow_room_admin_frame<T, W: drop>(cap: &PoolAdminCap, p: &mut Pool<T>) {
    let old = clone!(p);
    let v10 = pool::vk_version(p, 10);
    let v11 = pool::vk_version(p, 11);
    let v12 = pool::vk_version(p, 12);
    let h10 = pool::vk_hash(p, 10);
    let h11 = pool::vk_hash(p, 11);
    let h12 = pool::vk_hash(p, 12);
    pool::allow_room<T, W>(cap, p);
    ensures(p.balance_value_for_spec() == old.balance_value_for_spec());
    ensures(p.faucet_value_for_spec() == old.faucet_value_for_spec());
    ensures(p.mode_for_spec() == old.mode_for_spec());
    ensures(pool::vk_version(p, 10) == v10 && pool::vk_version(p, 11) == v11 && pool::vk_version(p, 12) == v12);
    ensures(pool::vk_hash(p, 10) == h10 && pool::vk_hash(p, 11) == h11 && pool::vk_hash(p, 12) == h12);
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun deny_room_admin_frame<T, W: drop>(cap: &PoolAdminCap, p: &mut Pool<T>) {
    let old = clone!(p);
    let v10 = pool::vk_version(p, 10);
    let v11 = pool::vk_version(p, 11);
    let v12 = pool::vk_version(p, 12);
    let h10 = pool::vk_hash(p, 10);
    let h11 = pool::vk_hash(p, 11);
    let h12 = pool::vk_hash(p, 12);
    pool::deny_room<T, W>(cap, p);
    ensures(p.balance_value_for_spec() == old.balance_value_for_spec());
    ensures(p.faucet_value_for_spec() == old.faucet_value_for_spec());
    ensures(p.mode_for_spec() == old.mode_for_spec());
    ensures(pool::vk_version(p, 10) == v10 && pool::vk_version(p, 11) == v11 && pool::vk_version(p, 12) == v12);
    ensures(pool::vk_hash(p, 10) == h10 && pool::vk_hash(p, 11) == h11 && pool::vk_hash(p, 12) == h12);
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun migrate_admin_frame<T>(cap: &PoolAdminCap, p: &mut Pool<T>) {
    let old = clone!(p);
    let v10 = pool::vk_version(p, 10);
    let v11 = pool::vk_version(p, 11);
    let v12 = pool::vk_version(p, 12);
    let h10 = pool::vk_hash(p, 10);
    let h11 = pool::vk_hash(p, 11);
    let h12 = pool::vk_hash(p, 12);
    pool::migrate(cap, p);
    ensures(p.balance_value_for_spec() == old.balance_value_for_spec());
    ensures(p.faucet_value_for_spec() == old.faucet_value_for_spec());
    ensures(p.mode_for_spec() == old.mode_for_spec());
    ensures(pool::vk_version(p, 10) == v10 && pool::vk_version(p, 11) == v11 && pool::vk_version(p, 12) == v12);
    ensures(pool::vk_hash(p, 10) == h10 && pool::vk_hash(p, 11) == h11 && pool::vk_hash(p, 12) == h12);
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun set_faucet_grant_admin_frame<T>(cap: &PoolAdminCap, p: &mut Pool<T>, value: u64) {
    let old = clone!(p);
    let v10 = pool::vk_version(p, 10);
    let v11 = pool::vk_version(p, 11);
    let v12 = pool::vk_version(p, 12);
    let h10 = pool::vk_hash(p, 10);
    let h11 = pool::vk_hash(p, 11);
    let h12 = pool::vk_hash(p, 12);
    pool::set_faucet_grant(cap, p, value);
    ensures(p.balance_value_for_spec() == old.balance_value_for_spec());
    ensures(p.faucet_value_for_spec() == old.faucet_value_for_spec());
    ensures(p.mode_for_spec() == old.mode_for_spec());
    ensures(pool::vk_version(p, 10) == v10 && pool::vk_version(p, 11) == v11 && pool::vk_version(p, 12) == v12);
    ensures(pool::vk_hash(p, 10) == h10 && pool::vk_hash(p, 11) == h11 && pool::vk_hash(p, 12) == h12);
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun set_edge_fee_cfg_admin_frame<T>(cap: &PoolAdminCap, p: &mut Pool<T>, cfg: &FeeConfig<T>) {
    let old = clone!(p);
    let v10 = pool::vk_version(p, 10);
    let v11 = pool::vk_version(p, 11);
    let v12 = pool::vk_version(p, 12);
    let h10 = pool::vk_hash(p, 10);
    let h11 = pool::vk_hash(p, 11);
    let h12 = pool::vk_hash(p, 12);
    pool::set_edge_fee_cfg(cap, p, cfg);
    ensures(p.balance_value_for_spec() == old.balance_value_for_spec());
    ensures(p.faucet_value_for_spec() == old.faucet_value_for_spec());
    ensures(p.mode_for_spec() == old.mode_for_spec());
    ensures(pool::vk_version(p, 10) == v10 && pool::vk_version(p, 11) == v11 && pool::vk_version(p, 12) == v12);
    ensures(pool::vk_hash(p, 10) == h10 && pool::vk_hash(p, 11) == h11 && pool::vk_hash(p, 12) == h12);
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun set_mode_admin_frame<T>(cap: &PoolAdminCap, p: &mut Pool<T>, mode: u8) {
    let old = clone!(p);
    let v10 = pool::vk_version(p, 10);
    let v11 = pool::vk_version(p, 11);
    let v12 = pool::vk_version(p, 12);
    let h10 = pool::vk_hash(p, 10);
    let h11 = pool::vk_hash(p, 11);
    let h12 = pool::vk_hash(p, 12);
    pool::set_mode(cap, p, mode);
    ensures(pool::vk_version(p, 10) == v10 && pool::vk_version(p, 11) == v11 && pool::vk_version(p, 12) == v12);
    ensures(pool::vk_hash(p, 10) == h10 && pool::vk_hash(p, 11) == h11 && pool::vk_hash(p, 12) == h12);
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun fund_faucet_admin_frame<T>(cap: &PoolAdminCap, p: &mut Pool<T>, c: Coin<T>) {
    let old = clone!(p);
    let v10 = pool::vk_version(p, 10);
    let v11 = pool::vk_version(p, 11);
    let v12 = pool::vk_version(p, 12);
    let h10 = pool::vk_hash(p, 10);
    let h11 = pool::vk_hash(p, 11);
    let h12 = pool::vk_hash(p, 12);
    let value = c.value();
    pool::fund_faucet(cap, p, c);
    ensures(p.balance_value_for_spec() == old.balance_value_for_spec());
    ensures(p.faucet_value_for_spec().to_int() == old.faucet_value_for_spec().to_int().add(value.to_int()));
    ensures(p.mode_for_spec() == old.mode_for_spec());
    ensures(pool::vk_version(p, 10) == v10 && pool::vk_version(p, 11) == v11 && pool::vk_version(p, 12) == v12);
    ensures(pool::vk_hash(p, 10) == h10 && pool::vk_hash(p, 11) == h11 && pool::vk_hash(p, 12) == h12);
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun take_faucet_admin_frame<T>(cap: &PoolAdminCap, p: &mut Pool<T>, ctx: &mut TxContext): Coin<T> {
    let old = clone!(p);
    let v10 = pool::vk_version(p, 10);
    let v11 = pool::vk_version(p, 11);
    let v12 = pool::vk_version(p, 12);
    let h10 = pool::vk_hash(p, 10);
    let h11 = pool::vk_hash(p, 11);
    let h12 = pool::vk_hash(p, 12);
    let coin = pool::take_faucet(cap, p, ctx);
    ensures(p.mode_for_spec() == old.mode_for_spec());
    ensures(pool::vk_version(p, 10) == v10 && pool::vk_version(p, 11) == v11 && pool::vk_version(p, 12) == v12);
    ensures(pool::vk_hash(p, 10) == h10 && pool::vk_hash(p, 11) == h11 && pool::vk_hash(p, 12) == h12);
    coin
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun pin_vk_pins<T>(cap: &PoolAdminCap, p: &mut Pool<T>, vk: &VerifyingKey) {
    let old = clone!(p);
    let kind = vk.kind();
    let v10 = pool::vk_version(p, 10);
    let v11 = pool::vk_version(p, 11);
    let v12 = pool::vk_version(p, 12);
    let h10 = pool::vk_hash(p, 10);
    let h11 = pool::vk_hash(p, 11);
    let h12 = pool::vk_hash(p, 12);
    pool::pin_vk(cap, p, vk);
    ensures(kind == 10 || kind == 11 || kind == 12);
    ensures(pool::vk_version(p, kind) == vk.version() && pool::vk_hash(p, kind) == vk.vk_hash());
    ensures(kind == 10 || (pool::vk_version(p, 10) == v10 && pool::vk_hash(p, 10) == h10));
    ensures(kind == 11 || (pool::vk_version(p, 11) == v11 && pool::vk_hash(p, 11) == h11));
    ensures(kind == 12 || (pool::vk_version(p, 12) == v12 && pool::vk_hash(p, 12) == h12));
    ensures(p.balance_value_for_spec() == old.balance_value_for_spec());
    ensures(p.faucet_value_for_spec() == old.faucet_value_for_spec());
    ensures(p.mode_for_spec() == old.mode_for_spec());
}
