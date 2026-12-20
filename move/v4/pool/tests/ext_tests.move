/// V-ADV-04, the part that needs no proof. The five hashes are the vectors in
/// `packages/sdk-v3/test/ext.test.ts`, which reads this file and fails if they differ.
#[test_only]
module essey_v4_pool::ext_tests;

use essey_v4_pool::harness;
use essey_v4_pool::pool;
use std::unit_test::assert_eq;
use sui::coin::Coin;
use sui::sui::SUI;
use sui::test_scenario as ts;

const ABOVE_R: address = @0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff;

#[test]
fun ext_hash_matches_sdk_vectors() {
    let withdraw = pool::ext_kind_withdraw();
    assert_eq!(
        pool::ext_hash(0, harness::fresh(), harness::relayer(), 0, withdraw),
        1375616822908363561948847109310681712252433696391041244513041308516869597944,
    );
    assert_eq!(
        pool::ext_hash(0, harness::fresh(), @0x0, 0, withdraw),
        5682046769636484423352402622618811721163661241250632043088842476104486806347,
    );
    assert_eq!(
        pool::ext_hash(0, @0x0, harness::relayer(), 0, pool::ext_kind_transfer()),
        7805238769862229091908449778850367804612179881583889760625139432394983438001,
    );
    assert_eq!(
        pool::ext_hash(
            7,
            @0x1111111111111111111111111111111111111111111111111111111111111122,
            @0x0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a,
            0x0102030405060708,
            200,
        ),
        20900075004989896527024502699671543624057797385823538175246756765019712490827,
    );
    assert_eq!(
        pool::ext_hash(0, ABOVE_R, harness::relayer(), 0, withdraw),
        18748396106864277040668994506843002172253595682447332462673688047283073257664,
    );
}

#[test]
fun ext_hash_moves_with_every_field() {
    let kind = pool::ext_kind_withdraw();
    let base = pool::ext_hash(0, harness::fresh(), harness::relayer(), 0, kind);
    assert!(base != pool::ext_hash(1, harness::fresh(), harness::relayer(), 0, kind));
    assert!(base != pool::ext_hash(0, harness::admin(), harness::relayer(), 0, kind));
    assert!(base != pool::ext_hash(0, harness::fresh(), harness::admin(), 0, kind));
    assert!(base != pool::ext_hash(0, harness::relayer(), harness::fresh(), 0, kind));
    assert!(base != pool::ext_hash(0, harness::fresh(), harness::relayer(), 1, kind));
    assert!(base != pool::ext_hash(0, harness::fresh(), harness::relayer(), 0, pool::ext_kind_transfer()));
}

#[test]
fun withdraw_pays_a_recipient_above_r() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 1_000, 2, 3);
    let root = pool.root();
    harness::withdraw(&mut pool, &cfg, &clock, sc.ctx(), root, 20, 21, 400, ABOVE_R, 0);
    harness::shut(pool, cfg, admin, faucet);
    sc.next_tx(ABOVE_R);
    assert_eq!(harness::burn(sc.take_from_sender<Coin<SUI>>()), 400);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_015, location = essey_v4_pool::pool)]
fun withdraw_changed_fee_aborts_41015() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 1_000, 2, 3);
    let root = pool.root();
    harness::withdraw(&mut pool, &cfg, &clock, sc.ctx(), root, 20, 21, 400, harness::fresh(), 1);
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

/// A self-submitted call names no relayer, so it has nobody to pay a fee to.
fun self_submitted(pool_fee: u64, relayer_fee: u64, is_withdraw: bool) {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    pool::set_relayer_fee_for_testing(&mut pool, pool_fee);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 1_000, 2, 3);
    let root = pool.root();
    let commit = harness::zero_commit();
    pool::allow_amount_for_testing(&mut pool, 400);
    if (is_withdraw) pool::withdraw<SUI>(
        &mut pool, &cfg, vector[1], root, 20, 21, vector[4, 5, 6, 7], 1, 2, 3, commit,
        400, harness::fresh(), @0x0, relayer_fee, harness::encs(4), &clock, sc.ctx(),
    ) else pool::transfer<SUI>(
        &mut pool, &cfg, vector[1], root, 10, 11, vector[4, 5, 6, 7], 1, 2, 3, commit,
        @0x0, relayer_fee, harness::encs(4), &clock, sc.ctx(),
    );
    harness::shut(pool, cfg, admin, faucet);
    harness::end(sc, clock);
}

#[test, expected_failure(abort_code = 41_018, location = essey_v4_pool::pool)]
fun withdraw_fee_without_a_relayer_aborts_41018() { self_submitted(7, 7, true) }

#[test, expected_failure(abort_code = 41_018, location = essey_v4_pool::pool)]
fun transfer_fee_without_a_relayer_aborts_41018() { self_submitted(7, 7, false) }

#[test]
fun a_self_submitted_withdraw_with_fee_0_passes() { self_submitted(0, 0, true) }

#[test]
fun a_self_submitted_transfer_with_fee_0_passes() { self_submitted(0, 0, false) }

/// The pool constant is 0 (E-25), so a non-zero fee exists only through the test hook.
#[test]
fun relayer_fee_goes_to_the_bound_relayer_not_the_sender() {
    let (mut sc, clock) = harness::start();
    harness::boot(&mut sc);
    let (mut pool, cfg, admin, faucet) = harness::open(&mut sc);
    harness::stub(&mut pool);
    pool::set_relayer_fee_for_testing(&mut pool, 5);
    harness::deposit(&mut pool, &cfg, &clock, sc.ctx(), 1_000, 2, 3);
    let root = pool.root();
    harness::withdraw(&mut pool, &cfg, &clock, sc.ctx(), root, 20, 21, 400, harness::fresh(), 5);
    let root = pool.root();
    harness::transfer(&mut pool, &cfg, &clock, sc.ctx(), root, 10, 11, vector[4, 5, 6, 7], 5);
    assert_eq!(pool.balance(), 590);
    harness::shut(pool, cfg, admin, faucet);
    sc.next_tx(harness::relayer());
    assert_eq!(harness::burn(sc.take_from_sender<Coin<SUI>>()), 5);
    assert_eq!(harness::burn(sc.take_from_sender<Coin<SUI>>()), 5);
    assert!(!ts::has_most_recent_for_address<Coin<SUI>>(harness::admin()));
    harness::end(sc, clock);
}
