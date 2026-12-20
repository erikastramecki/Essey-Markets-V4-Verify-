/// One commitment per coin type, under one cap. E-5, E-20, E-47.
/// A claim of 0 is refused: the previous slot starts at 0, and a zero clock would otherwise accept it.
module essey_v3_config::fee_config;

use essey_v3_config::domains;
use sui::clock::Clock;
use sui::event;

const MAX_GRACE_MS: u64 = 3_600_000;

const E_NOT_CURRENT: u64 = 40_001;
const E_GRACE_TOO_LONG: u64 = 40_002;
const E_ZERO_COMMIT: u64 = 40_003;
const E_FIELD: u64 = 40_004;

public struct FeeAdminCap has key, store { id: UID }

public struct FeeConfig<phantom C> has key {
    id: UID,
    version: u64,
    fee_commit: u256,
    prev_commit: u256,
    prev_valid_until_ms: u64,
}

public struct FeeConfigUpdated has copy, drop {
    cfg: ID,
    version: u64,
}

fun init(ctx: &mut TxContext) {
    transfer::public_transfer(FeeAdminCap { id: object::new(ctx) }, ctx.sender());
}

public fun create<C>(_cap: &FeeAdminCap, init_commit: u256, ctx: &mut TxContext): ID {
    assert!(init_commit != 0, E_ZERO_COMMIT);
    assert!(init_commit < domains::r(), E_FIELD);
    let cfg = FeeConfig<C> {
        id: object::new(ctx),
        version: 1,
        fee_commit: init_commit,
        prev_commit: 0,
        prev_valid_until_ms: 0,
    };
    let id = object::id(&cfg);
    transfer::share_object(cfg);
    id
}

public fun update<C>(
    _cap: &FeeAdminCap,
    cfg: &mut FeeConfig<C>,
    new_commit: u256,
    grace_ms: u64,
    clock: &Clock,
) {
    assert!(new_commit != 0, E_ZERO_COMMIT);
    assert!(new_commit < domains::r(), E_FIELD);
    assert!(grace_ms <= MAX_GRACE_MS, E_GRACE_TOO_LONG);
    cfg.prev_commit = cfg.fee_commit;
    cfg.prev_valid_until_ms = clock.timestamp_ms() + grace_ms;
    cfg.fee_commit = new_commit;
    cfg.version = cfg.version + 1;
    event::emit(FeeConfigUpdated { cfg: object::id(cfg), version: cfg.version });
}

/// True when `claimed` is the current commit, or the previous one inside the grace window.
/// A claim of 0 is never acceptable. The pool aborts 41_006 on false, then calls `accept`
/// (A §12.2 `pool_fee_commit_stale_aborts_41006`). `prev_commit` stays unreadable.
public fun acceptable<C>(cfg: &FeeConfig<C>, claimed: u256, clock: &Clock): bool {
    if (claimed == 0) return false;
    if (claimed == cfg.fee_commit) return true;
    claimed == cfg.prev_commit && clock.timestamp_ms() <= cfg.prev_valid_until_ms
}

public fun accept<C>(cfg: &FeeConfig<C>, claimed: u256, clock: &Clock): u256 {
    assert!(claimed != 0, E_ZERO_COMMIT);
    assert!(acceptable(cfg, claimed, clock), E_NOT_CURRENT);
    claimed
}

public fun version<C>(cfg: &FeeConfig<C>): u64 { cfg.version }

public fun commit<C>(cfg: &FeeConfig<C>): u256 { cfg.fee_commit }

#[test_only]
public fun init_for_testing(ctx: &mut TxContext) { init(ctx) }

#[test_only]
public fun prev_for_testing<C>(cfg: &FeeConfig<C>): (u256, u64) {
    (cfg.prev_commit, cfg.prev_valid_until_ms)
}

#[test_only]
public fun updated_for_testing(cfg: ID, version: u64): FeeConfigUpdated {
    FeeConfigUpdated { cfg, version }
}

#[test_only]
public fun bounds_for_testing(): (u64, u64, u64, u64, u64) {
    (E_NOT_CURRENT, E_GRACE_TOO_LONG, E_ZERO_COMMIT, E_FIELD, MAX_GRACE_MS)
}
