#[test_only]
module essey_v4_pool::harness;

use essey_v3_config::domains;
use essey_v3_config::fee_config::{Self, FeeAdminCap, FeeConfig};
use essey_v3_config::keys;
use essey_v4_pool::pool::{Self, FaucetCap, Pool, PoolAdminCap};
use sui::clock::{Self, Clock};
use sui::coin::{Self, Coin};
use sui::poseidon::poseidon_bn254;
use sui::sui::SUI;
use sui::test_scenario::{Self as ts, Scenario};

const ADMIN: address = @0xA11CE;
const RELAYER: address = @0xE1A7;
const FRESH: address = @0xF2E5;
const NOW: u64 = 1_794_000_000_000;
const HOUR: u64 = 3_600_000;

public fun admin(): address { ADMIN }
public fun relayer(): address { RELAYER }
public fun fresh(): address { FRESH }
public fun now(): u64 { NOW }
public fun hour(): u64 { HOUR }

/// Poseidon9(DOM_FEE, 0, 0, 0, 2, 3, 4, 5, 1). The pinned opening for the test pool.
public fun zero_commit(): u256 {
    poseidon_bn254(&vector[domains::dom_fee(), 0, 0, 0, 2, 3, 4, 5, 1])
}

public fun enc(): vector<u8> {
    let mut v = vector[];
    let mut i = 0u64;
    while (i < 128) {
        v.push_back(0x11);
        i = i + 1;
    };
    v
}

public fun encs(n: u64): vector<vector<u8>> {
    let mut v = vector[];
    let mut i = 0u64;
    while (i < n) {
        v.push_back(enc());
        i = i + 1;
    };
    v
}

public fun start(): (Scenario, Clock) {
    let mut sc = ts::begin(ADMIN);
    let mut clock = clock::create_for_testing(sc.ctx());
    clock.set_for_testing(NOW);
    fee_config::init_for_testing(sc.ctx());
    pool::init_for_testing(sc.ctx());
    (sc, clock)
}

public fun boot(sc: &mut Scenario): (u256, ID) { boot_fee(sc, 0) }

public fun boot_fee(sc: &mut Scenario, relayer_fee: u64): (u256, ID) {
    let commit = zero_commit();
    sc.next_tx(ADMIN);
    let fee_cap = ts::take_from_address<FeeAdminCap>(sc, ADMIN);
    fee_config::create<SUI>(&fee_cap, commit, sc.ctx());
    ts::return_to_address(ADMIN, fee_cap);
    sc.next_tx(ADMIN);
    let cfg = sc.take_shared<FeeConfig<SUI>>();
    let id = object::id(&cfg);
    let admin = ts::take_from_address<PoolAdminCap>(sc, ADMIN);
    pool::new_for_testing<SUI>(&admin, &cfg, relayer_fee, 9, sc.ctx());
    ts::return_shared(cfg);
    ts::return_to_address(ADMIN, admin);
    (commit, id)
}

public fun open_as(
    sc: &mut Scenario,
    sender: address,
): (Pool<SUI>, FeeConfig<SUI>, PoolAdminCap, FaucetCap) {
    sc.next_tx(sender);
    (
        sc.take_shared<Pool<SUI>>(),
        sc.take_shared<FeeConfig<SUI>>(),
        ts::take_from_address<PoolAdminCap>(sc, ADMIN),
        ts::take_from_address<FaucetCap>(sc, ADMIN),
    )
}

public fun open(sc: &mut Scenario): (Pool<SUI>, FeeConfig<SUI>, PoolAdminCap, FaucetCap) {
    open_as(sc, ADMIN)
}

public fun shut(
    pool: Pool<SUI>,
    cfg: FeeConfig<SUI>,
    admin: PoolAdminCap,
    faucet: FaucetCap,
) {
    ts::return_shared(pool);
    ts::return_shared(cfg);
    ts::return_to_address(ADMIN, admin);
    ts::return_to_address(ADMIN, faucet);
}

public fun end(sc: Scenario, clock: Clock) {
    clock.destroy_for_testing();
    sc.end();
}

public fun stub(pool: &mut Pool<SUI>) { pool::enable_stub_for_testing(pool) }

public fun deposit(
    pool: &mut Pool<SUI>,
    cfg: &FeeConfig<SUI>,
    clock: &Clock,
    ctx: &mut TxContext,
    value: u64,
    note: u256,
    fee_note: u256,
) {
    pool::allow_amount_for_testing(pool, value);
    pool::deposit<SUI>(
        pool,
        cfg,
        coin::mint_for_testing<SUI>(value, ctx),
        vector[1],
        note,
        fee_note,
        1,
        2,
        3,
        zero_commit(),
        enc(),
        enc(),
        clock,
        ctx,
    );
}

public fun transfer(
    pool: &mut Pool<SUI>,
    cfg: &FeeConfig<SUI>,
    clock: &Clock,
    ctx: &mut TxContext,
    root: u256,
    n0: u256,
    n1: u256,
    outs: vector<u256>,
    relayer_fee: u64,
) {
    pool::transfer<SUI>(
        pool, cfg, vector[1], root, n0, n1, outs, 1, 2, 3, zero_commit(), RELAYER, relayer_fee, encs(4),
        clock, ctx,
    );
}

public fun withdraw(
    pool: &mut Pool<SUI>,
    cfg: &FeeConfig<SUI>,
    clock: &Clock,
    ctx: &mut TxContext,
    root: u256,
    n0: u256,
    n1: u256,
    amount: u64,
    recipient: address,
    relayer_fee: u64,
) {
    pool::allow_amount_for_testing(pool, amount);
    pool::withdraw<SUI>(
        pool, cfg, vector[1], root, n0, n1, vector[4, 5, 6, 7], 1, 2, 3, zero_commit(),
        amount, recipient, RELAYER, relayer_fee, encs(4), clock, ctx,
    );
}

/// Room id from B06 `keys::id_of_key`, not a second implementation of that conversion.
public fun room(): ID { keys::id_of_key(42) }

public fun burn(c: Coin<SUI>): u64 { coin::burn_for_testing(c) }
