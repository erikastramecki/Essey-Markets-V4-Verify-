/// `finish`, `expire`, `cancel`, `open`, `seal_approve_listing` and `vault::claim`. The pool's tree holds
/// `fx::tree_leaves()`, the three bid locks lane C3's reference put in one tree, so `fx::root()` is a known
/// root. `settle_for_testing` runs `finish` after its proof; the `finish_*` tests check the real Z1 SaleSettle proofs.
#[test_only]
module essey_v3_sale::sale_room_tests;

use essey_v3_config::domains;
use essey_v3_config::fee_config::{Self, FeeAdminCap, FeeConfig};
use essey_v3_config::keys::{Self, KeyAdminCap, KeyRegistry};
use essey_v3_config::seal_servers;
use essey_v3_sale::rows;
use essey_v3_sale::funds_read_fixtures as ffx;
use essey_v3_sale::sale_fixtures as fx;
use essey_v3_sale::sale_room::{Self, RoomUpdated, SaleRoom, SaleW};
use essey_v3_sale::vault::{Self, ItemVault, VaultUpdated};
use privacy_v3::membership::{Self, Membership, PassAdminCap, PassKey};
use privacy_v3::pool::{Self, NewCommitment, NewNullifier, Pool, PoolAdminCap};
use std::type_name;
use std::unit_test::{assert_eq, destroy};
use sui::address;
use sui::bcs;
use sui::clock::{Self, Clock};
use sui::coin::{Self, Coin, CoinMetadata, DenyCapV2, TreasuryCap};
use sui::dynamic_object_field;
use sui::event;
use sui::hash::{blake2b256, keccak256};
use sui::sui::SUI;
use sui::test_scenario::{Self as ts, Scenario};

const ADMIN: address = @0xA11CE;
const RELAYER: address = @0xE1A7;
const NOW: u64 = 1_794_000_000_000;
/// PRV-27 (b): `NOW` is on the 5-minute step; one step of bidding, six of finishing.
const STEP: u64 = 300_000;
const CLOSE: u64 = 1_794_000_300_000;
const FINISH_BY: u64 = 1_794_002_100_000;
const MEMO_LEN: u64 = 384;
const SELLER_TAG: u256 = 0x5e11e7;

public struct Item has key, store { id: UID }

public struct World {
    sc: Scenario,
    clock: Clock,
    fee_cap: FeeAdminCap,
    pool_cap: PoolAdminCap,
    pool: Pool<SUI>,
    cfg: FeeConfig<SUI>,
    room: SaleRoom<SUI>,
    vault: ItemVault<Item>,
}

/// What a caller hands `sale_room::finish` beside the room, vault, pool, config and clock.
public struct Settle has drop {
    proof: vector<u8>,
    root: u256,
    n_lock: u256,
    n_dummy: u256,
    leaves: vector<u256>,
    item_claim: u256,
    eph: vector<u256>,
    fee_commit: u256,
    encs: vector<vector<u8>>,
}

/// The four 128-byte ciphertexts lane C3 hashed into `fx::enc_hash()`, every byte xor `seed`.
fun encs_xor(seed: u8): vector<vector<u8>> {
    vector[0x11u8, 0x22, 0x33, 0x44].map!(|b| vector::tabulate!(128, |_| b ^ seed))
}

fun encs(): vector<vector<u8>> { encs_xor(0) }

fun winner(): Settle {
    Settle {
        proof: fx::winner_proof(),
        root: fx::root(),
        n_lock: fx::winner_n_lock(),
        n_dummy: fx::winner_n_dummy(),
        leaves: fx::winner_leaves(),
        item_claim: fx::winner_item_claim(),
        eph: fx::winner_eph(),
        fee_commit: fx::fee_commit(),
        encs: encs(),
    }
}

fun second_bid(): Settle {
    Settle {
        proof: fx::second_bid_proof(),
        root: fx::root(),
        n_lock: fx::second_bid_n_lock(),
        n_dummy: fx::second_bid_n_dummy(),
        leaves: fx::second_bid_leaves(),
        item_claim: fx::second_bid_item_claim(),
        eph: fx::second_bid_eph(),
        fee_commit: fx::fee_commit(),
        encs: encs(),
    }
}

fun zero_leaf(): u256 { address::from_bytes(keccak256(&b"tornado")).to_u256() % domains::r() }

/// A pool whose tree is `fx::tree_leaves()` then the zero leaf: lane C3's `poolTree` of the three bid locks.
fun new_pool(sc: &mut Scenario, fee_cap: &FeeAdminCap, pool_cap: &PoolAdminCap): (Pool<SUI>, FeeConfig<SUI>) {
    let cfg_id = fee_config::create<SUI>(fee_cap, fx::fee_commit(), sc.ctx());
    sc.next_tx(ADMIN);
    let cfg = sc.take_shared_by_id<FeeConfig<SUI>>(cfg_id);
    pool::new_for_testing<SUI>(pool_cap, &cfg, 0, 9, sc.ctx());
    sc.next_tx(ADMIN);
    let mut pool = sc.take_shared_by_id<Pool<SUI>>(ts::most_recent_id_shared<Pool<SUI>>().destroy_some());
    pool::allow_room<SUI, SaleW>(pool_cap, &mut pool);
    let t = fx::tree_leaves();
    pool::insert_into_tree_0_for_testing(&mut pool, t[0], t[1]);
    pool::insert_into_tree_0_for_testing(&mut pool, t[2], zero_leaf());
    (pool, cfg)
}

fun new_vault(sc: &mut Scenario, room: ID): ItemVault<Item> {
    vault::new_for_testing(room, fx::sale_key(), Item { id: object::new(sc.ctx()) }, sc.ctx())
}

/// Clock at `now`, one pool, and a key registry that allows `SaleW` and lists `Item` and `Junk`.
fun base_at(now: u64): (Scenario, Clock, FeeAdminCap, PoolAdminCap, Pool<SUI>, FeeConfig<SUI>) {
    let mut sc = ts::begin(ADMIN);
    let mut clock = clock::create_for_testing(sc.ctx());
    clock.set_for_testing(now);
    fee_config::init_for_testing(sc.ctx());
    pool::init_for_testing(sc.ctx());
    keys::init_for_testing(sc.ctx());
    sc.next_tx(ADMIN);
    let key_cap = sc.take_from_sender<KeyAdminCap>();
    let mut reg = sc.take_shared<KeyRegistry>();
    keys::allow<SaleW>(&key_cap, &mut reg);
    keys::allow_item<Item>(&key_cap, &mut reg);
    keys::allow_item<Junk>(&key_cap, &mut reg);
    ts::return_shared(reg);
    ts::return_to_address(ADMIN, key_cap);
    let fee_cap = sc.take_from_sender<FeeAdminCap>();
    let pool_cap = sc.take_from_sender<PoolAdminCap>();
    let (pool, cfg) = new_pool(&mut sc, &fee_cap, &pool_cap);
    (sc, clock, fee_cap, pool_cap, pool, cfg)
}

fun base(): (Scenario, Clock, FeeAdminCap, PoolAdminCap, Pool<SUI>, FeeConfig<SUI>) { base_at(NOW) }

/// An OPEN room placed with the test-only constructor, at `NOW`.
fun open_room(): World {
    let (mut sc, clock, fee_cap, pool_cap, pool, cfg) = base();
    let mut room = sale_room::new_for_testing<SUI>(
        fx::sale_key(), object::id(&pool), fx::seller_commit(), fx::seller_item_fallback(), CLOSE, FINISH_BY,
        sc.ctx(),
    );
    room.set_posted_for_testing(fx::posted_commit());
    let vault = new_vault(&mut sc, object::id(&room));
    sc.next_tx(ADMIN);
    World { sc, clock, fee_cap, pool_cap, pool, cfg, room, vault }
}

fun closed_room(): World {
    let mut w = open_room();
    w.clock.set_for_testing(CLOSE);
    w
}

fun finish_with(
    room: &mut SaleRoom<SUI>,
    vault: &mut ItemVault<Item>,
    pool: &mut Pool<SUI>,
    cfg: &FeeConfig<SUI>,
    clock: &Clock,
    c: Settle,
) {
    let (l, e) = (c.leaves, c.eph);
    sale_room::finish(
        room, vault, pool, cfg, c.proof, c.root, c.n_lock, c.n_dummy, l[0], l[1], l[2], c.item_claim, l[3],
        e[0], e[1], e[2], c.fee_commit, c.encs, clock,
    );
}

fun finish(w: &mut World, c: Settle) { finish_with(&mut w.room, &mut w.vault, &mut w.pool, &w.cfg, &w.clock, c) }

fun finish_into(w: &mut World, vault: &mut ItemVault<Item>, c: Settle) {
    finish_with(&mut w.room, vault, &mut w.pool, &w.cfg, &w.clock, c);
}

fun finish_on(w: &mut World, pool: &mut Pool<SUI>, cfg: &FeeConfig<SUI>, c: Settle) {
    finish_with(&mut w.room, &mut w.vault, pool, cfg, &w.clock, c);
}

fun finish_with_cfg(w: &mut World, cfg: &FeeConfig<SUI>, c: Settle) {
    finish_with(&mut w.room, &mut w.vault, &mut w.pool, cfg, &w.clock, c);
}

fun expire_into(w: &mut World, vault: &mut ItemVault<Item>) {
    sale_room::expire(&mut w.room, vault, &mut w.pool, &w.clock);
}

fun expire_on(w: &mut World, pool: &mut Pool<SUI>) { sale_room::expire(&mut w.room, &mut w.vault, pool, &w.clock) }

/// `finish` past its proof (`settle_for_testing`).
fun settle(w: &mut World, c: Settle) {
    sale_room::settle_for_testing(
        &mut w.room, &mut w.vault, &mut w.pool, &w.cfg, c.root, c.n_lock, c.n_dummy, c.leaves, c.encs,
        c.item_claim, &w.clock,
    );
}

fun settled(): World {
    let mut w = closed_room();
    settle(&mut w, winner());
    w
}

fun expire(w: &mut World) { sale_room::expire(&mut w.room, &mut w.vault, &mut w.pool, &w.clock) }

fun expired(): World {
    let mut w = open_room();
    w.clock.set_for_testing(FINISH_BY);
    expire(&mut w);
    w
}

fun other_pool(w: &mut World): (Pool<SUI>, FeeConfig<SUI>) { new_pool(&mut w.sc, &w.fee_cap, &w.pool_cap) }

fun other_vault(w: &mut World): ItemVault<Item> { new_vault(&mut w.sc, object::id(&w.pool)) }

fun other_cfg(w: &mut World): FeeConfig<SUI> {
    let id = fee_config::create<SUI>(&w.fee_cap, fx::fee_commit(), w.sc.ctx());
    w.sc.next_tx(ADMIN);
    w.sc.take_shared_by_id<FeeConfig<SUI>>(id)
}

fun pause(w: &mut World) { pool::set_paused(&w.pool_cap, &mut w.pool, true) }

/// A new commitment with the longest grace the config allows.
fun update_fee(w: &mut World) { fee_config::update(&w.fee_cap, &mut w.cfg, 777, 3_600_000, &w.clock) }

/// A `room_apply` under the sale witness on the room's pool: what the loan package's `reclaim` does to a bid's
/// lock (freeze D21, lane P `room_apply`), with its own fresh dummy and leaves.
fun spend_in_pool(w: &mut World, n0: u256, n1: u256) {
    let leaves = vector[71, 72, 73, 74];
    pool::room_apply(&mut w.pool, sale_room::witness_for_testing(), fx::root(), vector[n0, n1], leaves, encs());
}

fun room_events(): u64 { event::events_by_type<RoomUpdated>().length() }

fun done(w: World) {
    let World { sc, clock, fee_cap, pool_cap, pool, cfg, room, vault } = w;
    ts::return_shared(pool);
    ts::return_shared(cfg);
    ts::return_to_address(ADMIN, fee_cap);
    ts::return_to_address(ADMIN, pool_cap);
    destroy(room);
    destroy(vault);
    clock.destroy_for_testing();
    sc.end();
}

// ---- the fixture tree and finish's public inputs ----

#[test]
fun the_fixture_tree_is_the_pools_tree_and_its_root_is_known() {
    let w = open_room();
    assert_eq!(pool::root(&w.pool), fx::root());
    assert!(pool::is_known_root(&w.pool, fx::root()));
    assert_eq!(rows::enc_hash(&encs()), fx::enc_hash());
    done(w);
}

fun publics_of(w: &World, c: &Settle, outs: vector<u256>, encs: &vector<vector<u8>>): vector<u8> {
    sale_room::finish_publics(
        &w.room, &w.cfg, c.root, c.n_lock, c.n_dummy, outs[0], outs[1], outs[2], outs[3], outs[4], outs[5],
        outs[6], outs[7], c.fee_commit, encs, &w.clock,
    )
}

/// Freeze §3.5: `[root, nLock, nDummy, hCtx, hOut]`, against lane C3's reference row.
#[test]
fun finish_builds_the_reference_public_inputs() {
    let w = closed_room();
    let want = rows::public_inputs_bytes(fx::winner_publics());
    assert_eq!(publics_of(&w, &winner(), fx::winner_outs(), &encs()), want);
    let second = rows::public_inputs_bytes(fx::second_bid_publics());
    assert_eq!(publics_of(&w, &second_bid(), fx::second_bid_outs(), &encs()), second);
    done(w);
}

#[test]
fun finish_builds_the_other_ciphertexts_row_only_from_those_ciphertexts() {
    let w = closed_room();
    let want = rows::public_inputs_bytes(fx::winner_other_encs_publics());
    assert_eq!(publics_of(&w, &winner(), fx::winner_outs(), &encs_xor(0x44)), want);
    assert!(publics_of(&w, &winner(), fx::winner_outs(), &encs()) != want);
    done(w);
}

/// No call reaches the row of a proof made for relayer 0xe1a7: `fold_settle_ctx` fixes @0x0 and 0.
#[test]
fun finish_never_builds_the_relayer_e1a7_row() {
    let w = closed_room();
    let e1a7 = rows::public_inputs_bytes(fx::relayer_e1a7_publics());
    assert!(publics_of(&w, &winner(), fx::winner_outs(), &encs()) != e1a7);
    done(w);
}

#[test, expected_failure(abort_code = 40_001, location = essey_v3_config::fee_config)]
fun finish_publics_with_a_fee_commit_the_config_does_not_hold_aborts_40001() {
    let w = closed_room();
    let mut c = winner();
    c.fee_commit = 777;
    publics_of(&w, &c, fx::winner_outs(), &encs());
    done(w);
}

#[test]
fun finish_publics_accept_the_previous_fee_commit_inside_the_grace_window() {
    let mut w = closed_room();
    update_fee(&mut w);
    let want = rows::public_inputs_bytes(fx::winner_publics());
    assert_eq!(publics_of(&w, &winner(), fx::winner_outs(), &encs()), want);
    done(w);
}

#[test, expected_failure(abort_code = 40_001, location = essey_v3_config::fee_config)]
fun finish_publics_refuse_the_previous_fee_commit_after_the_grace_window_40001() {
    let mut w = closed_room();
    update_fee(&mut w);
    w.clock.set_for_testing(CLOSE + 3_600_001);
    publics_of(&w, &winner(), fx::winner_outs(), &encs());
    done(w);
}

// ---- finish: the checks before the proof ----

#[test, expected_failure(abort_code = 44_003, location = essey_v3_sale::sale_room)]
fun finish_before_close_aborts_44003() {
    let mut w = open_room();
    w.clock.set_for_testing(CLOSE - 1);
    finish(&mut w, winner());
    done(w);
}

#[test, expected_failure(abort_code = 44_004, location = essey_v3_sale::sale_room)]
fun finish_at_finish_by_aborts_44004() {
    let mut w = open_room();
    w.clock.set_for_testing(FINISH_BY);
    finish(&mut w, winner());
    done(w);
}

#[test, expected_failure(abort_code = 44_001, location = essey_v3_sale::sale_room)]
fun finish_after_a_settlement_aborts_44001() {
    let mut w = settled();
    finish(&mut w, second_bid());
    done(w);
}

#[test, expected_failure(abort_code = 44_001, location = essey_v3_sale::sale_room)]
fun finish_after_expire_aborts_44001() {
    let mut w = expired();
    finish(&mut w, winner());
    done(w);
}

#[test, expected_failure(abort_code = 44_023, location = essey_v3_sale::sale_room)]
fun finish_into_another_rooms_vault_aborts_44023() {
    let mut w = closed_room();
    let mut other = other_vault(&mut w);
    finish_into(&mut w, &mut other, winner());
    destroy(other);
    done(w);
}

#[test, expected_failure(abort_code = 44_010, location = essey_v3_sale::sale_room)]
fun finish_on_another_pool_aborts_44010() {
    let mut w = closed_room();
    let (mut pool, cfg) = other_pool(&mut w);
    finish_on(&mut w, &mut pool, &cfg, winner());
    destroy(pool);
    destroy(cfg);
    done(w);
}

#[test, expected_failure(abort_code = 44_022, location = essey_v3_sale::sale_room)]
fun finish_with_a_fee_config_the_pool_did_not_pin_aborts_44022() {
    let mut w = closed_room();
    let cfg = other_cfg(&mut w);
    finish_with_cfg(&mut w, &cfg, winner());
    destroy(cfg);
    done(w);
}

#[test, expected_failure(abort_code = 44_022, location = essey_v3_sale::sale_room)]
fun finish_with_the_pools_edge_fee_config_aborts_44022() {
    let mut w = closed_room();
    let cfg = other_cfg(&mut w);
    pool::set_edge_fee_cfg(&w.pool_cap, &mut w.pool, &cfg);
    finish_with_cfg(&mut w, &cfg, winner());
    destroy(cfg);
    done(w);
}

#[test, expected_failure(abort_code = 40_001, location = essey_v3_config::fee_config)]
fun finish_with_a_fee_commit_the_config_does_not_hold_aborts_40001() {
    let mut w = closed_room();
    let mut c = winner();
    c.fee_commit = 777;
    finish(&mut w, c);
    done(w);
}

/// One test per u256 argument: r in that slot aborts before the proof.
macro fun finish_with_r_at($slot: u64) {
    let mut w = closed_room();
    let mut c = winner();
    let r = domains::r();
    let slot = $slot;
    if (slot == 0) c.root = r;
    if (slot == 1) c.n_lock = r;
    if (slot == 2) c.n_dummy = r;
    if (slot >= 3 && slot <= 6) *vector::borrow_mut(&mut c.leaves, slot - 3) = r;
    if (slot == 7) c.item_claim = r;
    if (slot >= 8) *vector::borrow_mut(&mut c.eph, slot - 8) = r;
    finish(&mut w, c);
    done(w);
}

#[test, expected_failure(abort_code = 44_025, location = essey_v3_sale::sale_room)]
fun finish_with_root_r_aborts_44025() { finish_with_r_at!(0) }

#[test, expected_failure(abort_code = 44_025, location = essey_v3_sale::sale_room)]
fun finish_with_n_lock_r_aborts_44025() { finish_with_r_at!(1) }

#[test, expected_failure(abort_code = 44_025, location = essey_v3_sale::sale_room)]
fun finish_with_n_dummy_r_aborts_44025() { finish_with_r_at!(2) }

#[test, expected_failure(abort_code = 44_025, location = essey_v3_sale::sale_room)]
fun finish_with_seller_out_r_aborts_44025() { finish_with_r_at!(3) }

#[test, expected_failure(abort_code = 44_025, location = essey_v3_sale::sale_room)]
fun finish_with_change_r_aborts_44025() { finish_with_r_at!(5) }

#[test, expected_failure(abort_code = 44_025, location = essey_v3_sale::sale_room)]
fun finish_with_pad_r_aborts_44025() { finish_with_r_at!(6) }

#[test, expected_failure(abort_code = 44_025, location = essey_v3_sale::sale_room)]
fun finish_with_item_claim_r_aborts_44025() { finish_with_r_at!(7) }

#[test, expected_failure(abort_code = 44_025, location = essey_v3_sale::sale_room)]
fun finish_with_fee_ct_r_aborts_44025() { finish_with_r_at!(10) }

// ---- finish: after the proof ----

/// Freeze §4: nullifiers `[n_lock, n_dummy]`, leaves `[seller_out, fee_out, change, pad]` with their
/// ciphertexts in that order, and the item claim to the vault, never to the tree.
#[test]
fun settle_spends_both_nullifiers_inserts_the_four_leaves_in_order_and_sets_the_item_claim() {
    let mut w = closed_room();
    let index = w.pool.next_index();
    settle(&mut w, winner());
    let nulls = event::events_by_type<NewNullifier>();
    assert_eq!(nulls.map_ref!(|e| pool::nullifier_of(e)), vector[fx::winner_n_lock(), fx::winner_n_dummy()]);
    let leaves = event::events_by_type<NewCommitment>();
    assert_eq!(leaves.length(), 4);
    let want = fx::winner_leaves();
    let encs = encs();
    4u64.do!(|i| {
        let (at, leaf, enc) = pool::commitment_parts(&leaves[i]);
        assert_eq!(at, index + i);
        assert_eq!(leaf, want[i]);
        assert_eq!(enc, encs[i]);
    });
    assert!(w.pool.is_spent(fx::winner_n_lock()) && w.pool.is_spent(fx::winner_n_dummy()));
    assert_eq!(w.pool.next_index(), index + 4);
    assert_eq!(w.vault.claim_of(), option::some(fx::winner_item_claim()));
    assert_eq!(w.room.state(), 1);
    assert_eq!(room_events(), 1);
    done(w);
}

#[test]
fun settle_in_the_last_millisecond_of_the_window() {
    let mut w = open_room();
    w.clock.set_for_testing(FINISH_BY - 1);
    settle(&mut w, winner());
    assert_eq!(w.room.state(), 1);
    done(w);
}

/// Condition 5, sale side: the bid's reclaim landed first, so its lock nullifier is in the pool's table.
#[test, expected_failure(abort_code = 41_004, location = privacy_v3::pool)]
fun a_settle_on_a_lock_the_pool_already_spent_aborts_41004() {
    let mut w = closed_room();
    spend_in_pool(&mut w, fx::winner_n_lock(), 9_001);
    settle(&mut w, winner());
    done(w);
}

/// Condition 5, the other order: after a settle the same lock nullifier cannot be spent again, which is
/// where the bid's reclaim aborts.
#[test, expected_failure(abort_code = 41_004, location = privacy_v3::pool)]
fun after_a_settle_the_winning_lock_nullifier_cannot_be_spent_again_41004() {
    let mut w = settled();
    spend_in_pool(&mut w, fx::winner_n_lock(), 9_001);
    done(w);
}

/// A losing bid's lock is untouched by the settlement: its reclaim still lands.
#[test]
fun after_a_settle_another_bids_lock_nullifier_is_still_spendable() {
    let mut w = settled();
    assert!(!w.pool.is_spent(fx::second_bid_n_lock()));
    spend_in_pool(&mut w, fx::second_bid_n_lock(), 9_001);
    assert!(w.pool.is_spent(fx::second_bid_n_lock()));
    done(w);
}

#[test, expected_failure(abort_code = 41_004, location = privacy_v3::pool)]
fun a_settle_whose_dummy_nullifier_was_spent_aborts_41004() {
    let mut w = closed_room();
    spend_in_pool(&mut w, 9_001, fx::winner_n_dummy());
    settle(&mut w, winner());
    done(w);
}

#[test, expected_failure(abort_code = 41_002, location = privacy_v3::pool)]
fun a_settle_against_a_root_the_pool_never_had_aborts_41002() {
    let mut w = closed_room();
    let mut c = winner();
    c.root = c.root + 1;
    settle(&mut w, c);
    done(w);
}

#[test, expected_failure(abort_code = 41_003, location = privacy_v3::pool)]
fun a_settle_whose_two_nullifiers_are_equal_aborts_41003() {
    let mut w = closed_room();
    let mut c = winner();
    c.n_dummy = c.n_lock;
    settle(&mut w, c);
    done(w);
}

#[test, expected_failure(abort_code = 41_017, location = privacy_v3::pool)]
fun a_settle_with_three_ciphertexts_aborts_41017() {
    let mut w = closed_room();
    let mut c = winner();
    c.encs.pop_back();
    settle(&mut w, c);
    done(w);
}

#[test, expected_failure(abort_code = 41_001, location = privacy_v3::pool)]
fun a_settle_on_a_paused_pool_aborts_41001() {
    let mut w = closed_room();
    pause(&mut w);
    settle(&mut w, winner());
    done(w);
}

#[test, expected_failure(abort_code = 41_008, location = privacy_v3::pool)]
fun a_settle_on_a_pool_that_denied_the_sale_witness_aborts_41008() {
    let mut w = closed_room();
    pool::deny_room<SUI, SaleW>(&w.pool_cap, &mut w.pool);
    settle(&mut w, winner());
    done(w);
}

// ---- finish with a Z1 SaleSettle proof ----

#[test]
fun finish_settles_with_the_winner_proof() {
    let mut w = closed_room();
    finish(&mut w, winner());
    assert_eq!(w.room.state(), 1);
    assert!(w.pool.is_spent(fx::winner_n_lock()));
    assert_eq!(w.vault.claim_of(), option::some(fx::winner_item_claim()));
    done(w);
}

#[test]
fun finish_settles_with_the_second_bids_proof() {
    let mut w = closed_room();
    finish(&mut w, second_bid());
    assert!(w.pool.is_spent(fx::second_bid_n_lock()) && !w.pool.is_spent(fx::winner_n_lock()));
    done(w);
}

#[test, expected_failure(abort_code = 44_017, location = essey_v3_sale::sale_room)]
fun finish_refuses_a_proof_made_for_other_ciphertexts_44017() {
    let mut w = closed_room();
    let mut c = winner();
    c.proof = fx::winner_other_encs_proof();
    finish(&mut w, c);
    done(w);
}

#[test]
fun a_proof_made_for_other_ciphertexts_passes_with_those_ciphertexts() {
    let mut w = closed_room();
    let mut c = winner();
    c.proof = fx::winner_other_encs_proof();
    c.encs = encs_xor(0x44);
    finish(&mut w, c);
    assert_eq!(w.room.state(), 1);
    done(w);
}

#[test, expected_failure(abort_code = 44_017, location = essey_v3_sale::sale_room)]
fun finish_refuses_a_proof_made_for_relayer_e1a7_44017() {
    let mut w = closed_room();
    let mut c = winner();
    c.proof = fx::relayer_e1a7_proof();
    finish(&mut w, c);
    done(w);
}

#[test, expected_failure(abort_code = 44_017, location = essey_v3_sale::sale_room)]
fun finish_refuses_the_winner_proof_with_the_second_bids_lock_44017() {
    let mut w = closed_room();
    let mut c = winner();
    c.n_lock = fx::second_bid_n_lock();
    finish(&mut w, c);
    done(w);
}

#[test, expected_failure(abort_code = 44_017, location = essey_v3_sale::sale_room)]
fun finish_refuses_the_winner_proof_with_another_change_note_44017() {
    let mut w = closed_room();
    let mut c = winner();
    *vector::borrow_mut(&mut c.leaves, 2) = fx::second_bid_leaves()[2];
    finish(&mut w, c);
    done(w);
}

#[test]
fun after_a_real_finish_the_winners_item_proof_claims() {
    let mut w = closed_room();
    finish(&mut w, winner());
    claim(&mut w, item_winner());
    assert_claimed_to(&mut w, fx::item_recipient());
    done(w);
}

// ---- expire ----

#[test]
fun expire_sets_the_fallback_claim_and_touches_no_leaf() {
    let mut w = open_room();
    w.clock.set_for_testing(FINISH_BY);
    let index = w.pool.next_index();
    expire(&mut w);
    assert_eq!(w.room.state(), 2);
    assert_eq!(w.vault.claim_of(), option::some(fx::seller_item_fallback()));
    assert_eq!(w.pool.next_index(), index);
    assert_eq!(room_events(), 1);
    done(w);
}

/// A bid's reclaim does not depend on the room: its lock is spendable before and after expire.
#[test]
fun after_expire_every_bid_lock_is_still_spendable_in_the_pool() {
    let mut w = expired();
    spend_in_pool(&mut w, fx::winner_n_lock(), fx::second_bid_n_lock());
    done(w);
}

#[test, expected_failure(abort_code = 44_004, location = essey_v3_sale::sale_room)]
fun expire_inside_the_finish_window_aborts_44004() {
    let mut w = open_room();
    w.clock.set_for_testing(FINISH_BY - 1);
    expire(&mut w);
    done(w);
}

#[test, expected_failure(abort_code = 44_001, location = essey_v3_sale::sale_room)]
fun expire_after_finish_aborts_44001() {
    let mut w = settled();
    w.clock.set_for_testing(FINISH_BY);
    expire(&mut w);
    done(w);
}

#[test, expected_failure(abort_code = 44_023, location = essey_v3_sale::sale_room)]
fun expire_into_another_rooms_vault_aborts_44023() {
    let mut w = open_room();
    w.clock.set_for_testing(FINISH_BY);
    let mut other = other_vault(&mut w);
    expire_into(&mut w, &mut other);
    destroy(other);
    done(w);
}

#[test, expected_failure(abort_code = 44_010, location = essey_v3_sale::sale_room)]
fun expire_on_another_pool_aborts_44010() {
    let mut w = open_room();
    w.clock.set_for_testing(FINISH_BY);
    let (mut pool, cfg) = other_pool(&mut w);
    expire_on(&mut w, &mut pool);
    destroy(pool);
    destroy(cfg);
    done(w);
}

/// reply 2b: a pool pause stops every entry, exits included.
#[test, expected_failure(abort_code = 41_001, location = privacy_v3::pool)]
fun expire_on_a_paused_pool_aborts_41001() {
    let mut w = open_room();
    w.clock.set_for_testing(FINISH_BY);
    pause(&mut w);
    expire(&mut w);
    done(w);
}

// ---- open ----

/// What a caller hands `sale_room::open`, beside the registry, pool, pass and item.
public struct Open has copy, drop {
    sale_key: u256,
    seller_commit: u256,
    fallback: u256,
    posted: u256,
    listing: Option<vector<u8>>,
    memo: vector<u8>,
    close_ms: u64,
    finish_by_ms: u64,
}

fun memo_of(byte: u8): vector<u8> { vector::tabulate!(MEMO_LEN, |_| byte) }

fun seller_memo(): vector<u8> { memo_of(0x53) }

fun args(): Open {
    Open {
        sale_key: fx::sale_key(),
        seller_commit: fx::seller_commit(),
        fallback: fx::seller_item_fallback(),
        posted: fx::posted_commit(),
        listing: option::none(),
        memo: seller_memo(),
        close_ms: CLOSE,
        finish_by_ms: FINISH_BY,
    }
}

/// The seller pass, as an action over `signed` (the arguments it was made for), its tag, scope key,
/// nonce and kind. `pool`, `item` and `item_type` replace the real ones when set.
public struct Spec has copy, drop {
    tag: u256,
    scope_key: u256,
    action_key: u256,
    nonce: u64,
    kind: vector<u8>,
    signed: Open,
    pool: Option<ID>,
    item: Option<ID>,
    item_type: Option<vector<u8>>,
}

fun spec(signed: Open): Spec {
    Spec {
        tag: SELLER_TAG,
        scope_key: signed.sale_key,
        action_key: signed.sale_key,
        nonce: 0,
        kind: b"open",
        signed,
        pool: option::none(),
        item: option::none(),
        item_type: option::none(),
    }
}

/// `type_name::with_original_ids<T>()` as ASCII bytes, the way the item type is bound (R2 L1).
fun type_bytes<T>(): vector<u8> { type_name::with_original_ids<T>().into_string().into_bytes() }

fun mint(sp: &Spec, pool_id: ID, item_id: ID, item_type: vector<u8>): Membership {
    let pool_id = if (sp.pool.is_some()) *sp.pool.borrow() else pool_id;
    let item_id = if (sp.item.is_some()) *sp.item.borrow() else item_id;
    let item_type = if (sp.item_type.is_some()) *sp.item_type.borrow() else item_type;
    let args = encode(&sp.signed, pool_id, item_id, item_type);
    pass(sp.tag, sp.scope_key, sale_room::action_hash(sp.action_key, sp.nonce, sp.kind, args))
}

/// The test's own encoding of 0039 Q1c plus R2 L1, written apart from `sale_room`'s: struct order,
/// bcs scalars, the pool id's 32 bytes, the posted commit, blake2b256 of the listing bytes (of `b""`
/// for none), the memo's raw bytes, then the item id's 32 bytes and bcs of the item type's bytes.
fun encode(o: &Open, pool_id: ID, item_id: ID, item_type: vector<u8>): vector<u8> {
    let listing = if (o.listing.is_some()) *o.listing.borrow() else vector[];
    let mut b = vector[];
    b.append(bcs::to_bytes(&o.sale_key));
    b.append(object::id_to_bytes(&pool_id));
    b.append(bcs::to_bytes(&o.seller_commit));
    b.append(bcs::to_bytes(&o.fallback));
    b.append(bcs::to_bytes(&o.posted));
    b.append(blake2b256(&listing));
    b.append(o.memo);
    b.append(bcs::to_bytes(&o.close_ms));
    b.append(bcs::to_bytes(&o.finish_by_ms));
    b.append(object::id_to_bytes(&item_id));
    b.append(bcs::to_bytes(&item_type));
    b
}

fun call_open<T: key + store>(
    reg: &mut KeyRegistry,
    pool: &mut Pool<SUI>,
    p: Membership,
    item: T,
    o: Open,
    clock: &Clock,
    ctx: &mut TxContext,
): ID {
    sale_room::open(
        reg, pool, p, item, o.sale_key, o.seller_commit, o.fallback, o.posted, o.listing, o.memo, o.close_ms,
        o.finish_by_ms, clock, ctx,
    )
}

/// The pass is minted once the item exists, so it can name the item's id.
fun open_on(sc: &mut Scenario, pool: &mut Pool<SUI>, clock: &Clock, o: Open, sp: Spec): ID {
    sc.next_tx(ADMIN);
    let mut reg = sc.take_shared<KeyRegistry>();
    let item = Item { id: object::new(sc.ctx()) };
    let p = mint(&sp, object::id(pool), object::id(&item), type_bytes<Item>());
    let id = call_open(&mut reg, pool, p, item, o, clock, sc.ctx());
    ts::return_shared(reg);
    id
}

/// The room and vault the real `open` shared, called with `o` at `now` and the pass `sp` describes.
fun opened_at_by(now: u64, o: Open, sp: Spec): World {
    let (mut sc, clock, fee_cap, pool_cap, mut pool, cfg) = base_at(now);
    let id = open_on(&mut sc, &mut pool, &clock, o, sp);
    sc.next_tx(ADMIN);
    let room = sc.take_shared_by_id<SaleRoom<SUI>>(id);
    let vault = sc.take_shared<ItemVault<Item>>();
    World { sc, clock, fee_cap, pool_cap, pool, cfg, room, vault }
}

fun opened_by(o: Open, sp: Spec): World { opened_at_by(NOW, o, sp) }

fun opened(o: Open): World { opened_by(o, spec(o)) }

fun opened_at(now: u64, o: Open): World { opened_at_by(now, o, spec(o)) }

/// The pass is made for `signed`, the call carries `o`.
fun opened_signed(o: Open, signed: Open): World { opened_by(o, spec(signed)) }

fun fill(b: &mut vector<u8>, byte: u8, n: u64) { n.do!(|_| b.push_back(byte)) }

/// BCS of a Seal `EncryptedObject` (G2 identity as nonce), the layout
/// `seal::bf_hmac_encryption::parse_encrypted_object` reads.
fun sealed_with(
    pkg: address,
    id: vector<u8>,
    servers: vector<address>,
    threshold: u8,
    blob_len: u64,
    aad: Option<vector<u8>>,
): vector<u8> {
    let mut b = vector[0u8];
    b.append(bcs::to_bytes(&pkg));
    b.append(bcs::to_bytes(&id));
    b.push_back(servers.length() as u8);
    servers.length().do!(|i| {
        b.append(bcs::to_bytes(&servers[i]));
        b.push_back(i as u8 + 1);
    });
    b.push_back(threshold);
    b.push_back(0);
    b.push_back(0xc0);
    fill(&mut b, 0, 95);
    b.push_back(servers.length() as u8);
    fill(&mut b, 7, 32 * servers.length());
    fill(&mut b, 8, 32);
    b.push_back(1);
    let mut blob = vector[];
    fill(&mut blob, 5, blob_len);
    b.append(bcs::to_bytes(&blob));
    b.append(bcs::to_bytes(&aad));
    fill(&mut b, 9, 32);
    b
}

fun ct(pkg: address, id: vector<u8>, servers: vector<address>, threshold: u8, blob_len: u64): vector<u8> {
    sealed_with(pkg, id, servers, threshold, blob_len, option::none())
}

/// The pinned listing blob length (R2 L3), and a listing of it.
const LISTING_BLOB: u64 = 1024;

fun listing(sale_key: u256): vector<u8> { listing_for(sale_key, LISTING_BLOB) }

fun listing_for(sale_key: u256, blob_len: u64): vector<u8> {
    ct(
        sale_room::package_id(), sale_room::listing_key_id(sale_key), seal_servers::key_servers(),
        seal_servers::threshold(), blob_len,
    )
}

fun with_listing(bytes: vector<u8>): Open {
    let mut o = args();
    o.listing = option::some(bytes);
    o
}

#[test]
fun open_stores_every_argument_the_pass_bound_and_shares_the_room_and_vault() {
    let w = opened(args());
    let (sale_key, pool_id, seller_commit, fallback, posted, close_ms, finish_by_ms) = w.room.stored_for_testing();
    assert_eq!(sale_key, fx::sale_key());
    assert_eq!(pool_id, object::id(&w.pool));
    assert_eq!(seller_commit, fx::seller_commit());
    assert_eq!(fallback, fx::seller_item_fallback());
    assert_eq!(posted, fx::posted_commit());
    assert_eq!(close_ms, CLOSE);
    assert_eq!(finish_by_ms, FINISH_BY);
    assert!(w.room.listing_for_testing().is_none());
    assert_eq!(w.room.state(), 0);
    assert_eq!(w.room.memo(), seller_memo());
    assert_eq!(w.room.seller_tag_for_testing(), SELLER_TAG);
    assert_eq!(w.room.nonce_for_testing(), 1);
    assert_eq!(w.vault.room_of(), object::id(&w.room));
    assert!(w.vault.claim_of().is_none());
    assert_eq!(pool::room_reserved(&w.pool, object::id(&w.room)), 0);
    done(w);
}

#[test]
fun open_registers_the_sale_key_to_the_room() {
    let mut w = opened(args());
    w.sc.next_tx(ADMIN);
    let reg = w.sc.take_shared<KeyRegistry>();
    let (kind, object) = reg.bound(fx::sale_key());
    assert_eq!(kind, keys::kind_sale());
    assert_eq!(object, object::id(&w.room));
    ts::return_shared(reg);
    done(w);
}

#[test]
fun open_emits_one_room_update() {
    let (mut sc, clock, fee_cap, pool_cap, mut pool, cfg) = base();
    let o = args();
    open_on(&mut sc, &mut pool, &clock, o, spec(o));
    assert_eq!(room_events(), 1);
    sc.next_tx(ADMIN);
    let room = sc.take_shared<SaleRoom<SUI>>();
    let vault = sc.take_shared<ItemVault<Item>>();
    done(World { sc, clock, fee_cap, pool_cap, pool, cfg, room, vault });
}

/// The bytes `encode` writes for a pool id of 0xB0, an item id of 0xC0 and the type `ITEM_TYPE`,
/// against an independent Python encoding (`ARGS_ACTION`), then the E-38 action hash at nonce 0.
#[test]
fun the_open_arguments_are_the_q1c_encoding_with_the_item() {
    let pool_id = object::id_from_address(@0xB0);
    let item_id = object::id_from_address(@0xC0);
    let t = ITEM_TYPE;
    assert_eq!(
        sale_room::action_hash(fx::sale_key(), 0, b"open", encode(&args(), pool_id, item_id, t)),
        ARGS_ACTION,
    );
    assert_eq!(
        sale_room::action_hash(fx::sale_key(), 0, b"open", encode(&with_listing(x"010203"), pool_id, item_id, t)),
        LISTED_ACTION,
    );
}

/// The bound type is the package's original id, which follows `Published.toml` under the test env.
#[test]
fun the_item_type_is_the_original_id_and_the_name() {
    let mut t = sale_room::package_id().to_string().into_bytes();
    t.append(b"::sale_room_tests::Item");
    assert_eq!(type_bytes<Item>(), t);
}

public struct Junk has key, store { id: UID }

const ITEM_TYPE: vector<u8> = b"0000000000000000000000000000000000000000000000000000000000000000::sale_room_tests::Item";
/// Python `hashlib.blake2b(digest_size=32)` over `args()` without R1's bounds and max_bids (scratchpad
/// `z1-s/q1c.py`, which reproduces R1's pair 65358…, 12023… from R1's encoding), then the E-38 action hash.
const ARGS_ACTION: u256 = 20872772583771081502987263900112288473888656803569555492318363128085995837962;
const LISTED_ACTION: u256 = 6275449817535419446516185553914721901996618027964876514550114099360449571450;

/// R2 L1: a seller pass made for one item does not open the room over another object of its type.
#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun the_seller_pass_does_not_open_with_another_item() {
    let o = args();
    let mut sp = spec(o);
    sp.item = option::some(object::id_from_address(@0xC0));
    done(opened_by(o, sp));
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun the_seller_pass_does_not_open_with_another_item_type() {
    let (mut sc, clock, _fee_cap, _pool_cap, mut pool, _cfg) = base();
    sc.next_tx(ADMIN);
    let mut reg = sc.take_shared<KeyRegistry>();
    let junk = Junk { id: object::new(sc.ctx()) };
    let p = mint(&spec(args()), object::id(&pool), object::id(&junk), type_bytes<Item>());
    call_open(&mut reg, &mut pool, p, junk, args(), &clock, sc.ctx());
    abort
}

/// `open` over `item` with a pass made for its own id and type, so only the item's type decides.
fun open_over<T: key + store>(sc: &mut Scenario, pool: &mut Pool<SUI>, clock: &Clock, item: T, o: Open) {
    sc.next_tx(ADMIN);
    let mut reg = sc.take_shared<KeyRegistry>();
    let p = mint(&spec(o), object::id(pool), object::id(&item), type_bytes<T>());
    call_open(&mut reg, pool, p, item, o, clock, sc.ctx());
    ts::return_shared(reg);
}

public struct Base {
    sc: Scenario,
    clock: Clock,
    fee_cap: FeeAdminCap,
    pool_cap: PoolAdminCap,
    pool: Pool<SUI>,
    cfg: FeeConfig<SUI>,
}

fun base_world(): Base {
    let (sc, clock, fee_cap, pool_cap, pool, cfg) = base();
    Base { sc, clock, fee_cap, pool_cap, pool, cfg }
}

/// `open` took `item`: its vault is shared.
fun opens_over<T: key + store>(item: T, w: Base) {
    let Base { mut sc, clock, fee_cap, pool_cap, mut pool, cfg } = w;
    open_over(&mut sc, &mut pool, &clock, item, args());
    sc.next_tx(ADMIN);
    ts::return_shared(sc.take_shared<ItemVault<T>>());
    ts::return_shared(pool);
    ts::return_shared(cfg);
    ts::return_to_address(ADMIN, fee_cap);
    ts::return_to_address(ADMIN, pool_cap);
    clock.destroy_for_testing();
    sc.end();
}

/// `open` over `item`; the test's `expected_failure` names the abort.
fun refuses<T: key + store>(w: Base, item: T) {
    let Base { mut sc, clock, fee_cap: _fee_cap, pool_cap: _pool_cap, mut pool, cfg: _cfg } = w;
    open_over(&mut sc, &mut pool, &clock, item, args());
    abort
}

#[test]
fun a_seller_pass_made_for_a_junk_opens_over_that_junk() {
    let mut w = base_world();
    let junk = Junk { id: object::new(w.sc.ctx()) };
    opens_over(junk, w);
}

/// design decision 0079-1(b): a `Coin` is no sale item.
#[test, expected_failure(abort_code = 44_033, location = essey_v3_sale::sale_room)]
fun open_with_a_sui_coin_aborts_44033() {
    let mut w = base_world();
    let c = coin::mint_for_testing<SUI>(1, w.sc.ctx());
    refuses(w, c);
}

#[test, expected_failure(abort_code = 44_033, location = essey_v3_sale::sale_room)]
fun open_with_a_coin_of_another_type_aborts_44033() {
    let mut w = base_world();
    let c = coin::mint_for_testing<Junk>(1, w.sc.ctx());
    refuses(w, c);
}

fun list<T: key + store>(sc: &mut Scenario) {
    sc.next_tx(ADMIN);
    let cap = sc.take_from_sender<KeyAdminCap>();
    let mut reg = sc.take_shared<KeyRegistry>();
    keys::allow_item<T>(&cap, &mut reg);
    ts::return_shared(reg);
    sc.return_to_sender(cap);
}

fun unlist<T: key + store>(sc: &mut Scenario) {
    sc.next_tx(ADMIN);
    let cap = sc.take_from_sender<KeyAdminCap>();
    let mut reg = sc.take_shared<KeyRegistry>();
    keys::deny_item<T>(&cap, &mut reg);
    ts::return_shared(reg);
    sc.return_to_sender(cap);
}

/// design decision 0153 §6: `essey_v3_sale::coin::Coin<SUI>` is in no package the chain refuses, and is not listed.
#[test, expected_failure(abort_code = 44_034, location = essey_v3_sale::sale_room)]
fun open_with_an_unlisted_type_aborts_44034() {
    let mut w = base_world();
    let item = essey_v3_sale::coin::new<SUI>(w.sc.ctx());
    refuses(w, item);
}

#[test]
fun a_listed_struct_named_coin_of_another_package_opens() {
    let mut w = base_world();
    list<essey_v3_sale::coin::Coin<SUI>>(&mut w.sc);
    let item = essey_v3_sale::coin::new<SUI>(w.sc.ctx());
    opens_over(item, w);
}

#[test, expected_failure(abort_code = 44_034, location = essey_v3_sale::sale_room)]
fun open_after_the_item_type_was_removed_aborts_44034() {
    let mut w = base_world();
    unlist<Item>(&mut w.sc);
    let item = Item { id: object::new(w.sc.ctx()) };
    refuses(w, item);
}

/// 0153 §6 Q2: a removal is for new opens. The room and vault `open` made before it still end.
#[test]
fun a_room_opened_before_its_type_was_removed_still_cancels_into_its_vault() {
    let mut w = unbid();
    unlist<Item>(&mut w.sc);
    cancel(&mut w, cancel_pass(1));
    assert_eq!(w.room.state(), 3);
    assert_eq!(w.vault.claim_of(), option::some(fx::seller_item_fallback()));
    done(w);
}

#[test]
fun a_room_opened_before_its_type_was_removed_still_expires_into_its_vault() {
    let mut w = unbid();
    unlist<Item>(&mut w.sc);
    w.clock.set_for_testing(FINISH_BY);
    expire(&mut w);
    assert_eq!(w.room.state(), 2);
    assert_eq!(w.vault.claim_of(), option::some(fx::seller_item_fallback()));
    done(w);
}

public struct SALE_ROOM_TESTS has drop {}

#[allow(deprecated_usage)]
fun currency(sc: &mut Scenario): (TreasuryCap<SALE_ROOM_TESTS>, CoinMetadata<SALE_ROOM_TESTS>) {
    let otw = sui::test_utils::create_one_time_witness<SALE_ROOM_TESTS>();
    coin::create_currency(otw, 6, b"T", b"T", b"", option::none(), sc.ctx())
}

#[allow(deprecated_usage)]
fun deny_cap(sc: &mut Scenario): DenyCapV2<SALE_ROOM_TESTS> {
    let otw = sui::test_utils::create_one_time_witness<SALE_ROOM_TESTS>();
    let (cap, deny, meta) = coin::create_regulated_currency_v2(otw, 6, b"T", b"T", b"", option::none(), false, sc.ctx());
    destroy(cap);
    destroy(meta);
    deny
}

fun sui_coin(sc: &mut Scenario): Coin<SUI> { coin::mint_for_testing(7, sc.ctx()) }

/// 0153 §6 Q3: every type of package 0x2 is refused before the list is read; 0x3, 0xb and 0xdee9: keys_tests.move.
#[test, expected_failure(abort_code = 44_033, location = essey_v3_sale::sale_room)]
fun open_with_a_treasury_cap_aborts_44033() {
    let mut w = base_world();
    let (cap, meta) = currency(&mut w.sc);
    destroy(meta);
    refuses(w, cap);
}

#[test, expected_failure(abort_code = 44_033, location = essey_v3_sale::sale_room)]
fun open_with_a_deny_cap_v2_aborts_44033() {
    let mut w = base_world();
    let deny = deny_cap(&mut w.sc);
    refuses(w, deny);
}

#[test, expected_failure(abort_code = 44_033, location = essey_v3_sale::sale_room)]
fun open_with_an_object_bag_holding_a_coin_aborts_44033() {
    let mut w = base_world();
    let mut bag = sui::object_bag::new(w.sc.ctx());
    bag.add(0u64, sui_coin(&mut w.sc));
    refuses(w, bag);
}

#[test, expected_failure(abort_code = 44_033, location = essey_v3_sale::sale_room)]
fun open_with_a_kiosk_aborts_44033() {
    let mut w = base_world();
    let (kiosk, cap) = sui::kiosk::new(w.sc.ctx());
    destroy(cap);
    refuses(w, kiosk);
}

public struct CoinBox has key, store { id: UID, coin: Coin<SUI> }

/// 0153 §6 Q4, the limit of the list: it reads a type's name. A listed type opens with a `Coin` in
/// a field, and with one under its `UID`. Only the cap holder's reading of the package stops these.
#[test]
fun a_listed_struct_that_holds_a_coin_opens() {
    let mut w = base_world();
    list<CoinBox>(&mut w.sc);
    let item = CoinBox { id: object::new(w.sc.ctx()), coin: sui_coin(&mut w.sc) };
    opens_over(item, w);
}

#[test]
fun a_listed_item_with_a_coin_as_a_dynamic_field_opens() {
    let mut w = base_world();
    let mut item = Item { id: object::new(w.sc.ctx()) };
    dynamic_object_field::add(&mut item.id, 0u64, sui_coin(&mut w.sc));
    opens_over(item, w);
}

/// Python `blake2b(b"list3" ‖ sale_key as 32 bytes little-endian, digest_size=32)`.
#[test]
fun the_listing_key_id_is_e36_over_list3_and_the_sale_key() {
    assert_eq!(
        sale_room::listing_key_id(fx::sale_key()),
        x"f934611f21218e3727cc3c8e59841d3ca9f2076ada2149e95607b1b142f4a517",
    );
    assert_eq!(
        sale_room::listing_key_id(166),
        x"d0ed12430fd4ef9d015d9c434e6b35cafe1849d05271aed99efd33f1aff9b9bb",
    );
}

#[test]
fun the_pinned_package_is_this_package() {
    let here = type_name::with_original_ids<Item>().address_string();
    assert_eq!(sale_room::package_id(), address::from_ascii_bytes(here.as_bytes()));
}

#[test]
fun open_with_a_pinned_listing_stores_it() {
    let w = opened(with_listing(listing(fx::sale_key())));
    let listing = w.room.listing_for_testing();
    assert!(listing.is_some());
    assert_eq!(*listing.borrow().id(), sale_room::listing_key_id(fx::sale_key()));
    assert_eq!(listing.borrow().blob().length(), LISTING_BLOB);
    done(w);
}

/// A pinned listing whose AAD is `aad_len` bytes: no AAD is pinned (design decision 0061 §2.4), so an
/// AAD is how a listing reaches the 2048-byte input cap with the blob length fixed.
fun padded_listing(aad_len: u64): vector<u8> {
    let id = sale_room::listing_key_id(fx::sale_key());
    let aad = option::some(vector::tabulate!(aad_len, |_| 0x0c));
    sealed_with(sale_room::package_id(), id, seal_servers::key_servers(), 2, LISTING_BLOB, aad)
}

#[test, expected_failure(abort_code = 44_007, location = essey_v3_sale::sale_room)]
fun open_with_a_listing_blob_one_byte_short_aborts_44007() {
    done(opened(with_listing(listing_for(fx::sale_key(), LISTING_BLOB - 1))));
}

#[test, expected_failure(abort_code = 44_007, location = essey_v3_sale::sale_room)]
fun open_with_a_listing_blob_one_byte_long_aborts_44007() {
    done(opened(with_listing(listing_for(fx::sale_key(), LISTING_BLOB + 1))));
}

/// R2 L2: Seal's parser accepts a server named twice, which would hand one server two shares.
#[test, expected_failure(abort_code = 44_007, location = essey_v3_sale::sale_room)]
fun audr2_listing_with_a_duplicated_server_aborts_44007() {
    let ks = seal_servers::key_servers();
    let servers = vector[ks[0], ks[1], ks[0]];
    let bytes = ct(sale_room::package_id(), sale_room::listing_key_id(fx::sale_key()), servers, 2, LISTING_BLOB);
    done(opened(with_listing(bytes)));
}

#[test]
fun open_with_a_listing_of_exactly_2048_bytes() {
    let bytes = padded_listing(593);
    assert_eq!(bytes.length(), 2048);
    let w = opened(with_listing(bytes));
    assert!(w.room.listing_for_testing().is_some());
    done(w);
}

#[test, expected_failure(abort_code = 44_007, location = essey_v3_sale::sale_room)]
fun open_with_a_listing_of_2049_bytes_aborts_44007() {
    let bytes = padded_listing(594);
    assert_eq!(bytes.length(), 2049);
    done(opened(with_listing(bytes)));
}

#[test, expected_failure(abort_code = 44_007, location = essey_v3_sale::sale_room)]
fun open_with_an_empty_some_listing_aborts_44007() {
    done(opened(with_listing(vector[])));
}

fun good_listing(): vector<u8> { listing(fx::sale_key()) }

fun with_byte(mut b: vector<u8>, i: u64, v: u8): vector<u8> {
    *vector::borrow_mut(&mut b, i) = v;
    b
}

fun prefix(b: vector<u8>, n: u64): vector<u8> { vector::tabulate!(n, |i| b[i]) }

/// 66 bytes end before the services count.
#[test, expected_failure(abort_code = 44_007, location = essey_v3_sale::sale_room)]
fun open_with_a_listing_cut_before_the_services_count_aborts_44007() {
    done(opened(with_listing(prefix(good_listing(), 66))));
}

#[test, expected_failure(abort_code = 44_007, location = essey_v3_sale::sale_room)]
fun open_with_a_listing_of_version_1_aborts_44007() {
    done(opened(with_listing(with_byte(good_listing(), 0, 1))));
}

#[test, expected_failure(abort_code = 44_007, location = essey_v3_sale::sale_room)]
fun open_with_a_listing_whose_id_is_not_32_bytes_aborts_44007() {
    done(opened(with_listing(with_byte(good_listing(), 33, 0xff))));
}

#[test, expected_failure(abort_code = 44_007, location = essey_v3_sale::sale_room)]
fun open_with_a_listing_naming_4_services_aborts_44007() {
    done(opened(with_listing(with_byte(good_listing(), 66, 4))));
}

#[test, expected_failure(abort_code = 44_007, location = essey_v3_sale::sale_room)]
fun open_with_a_listing_for_another_sale_key_aborts_44007() {
    done(opened(with_listing(listing(fx::sale_key() + 1))));
}

#[test, expected_failure(abort_code = 44_007, location = essey_v3_sale::sale_room)]
fun open_with_a_listing_for_another_package_aborts_44007() {
    let bytes = ct(
        @0xBAD, sale_room::listing_key_id(fx::sale_key()), seal_servers::key_servers(),
        seal_servers::threshold(), LISTING_BLOB,
    );
    done(opened(with_listing(bytes)));
}

#[test, expected_failure(abort_code = 44_007, location = essey_v3_sale::sale_room)]
fun open_with_a_listing_at_threshold_1_aborts_44007() {
    let bytes = ct(
        sale_room::package_id(), sale_room::listing_key_id(fx::sale_key()), seal_servers::key_servers(), 1, LISTING_BLOB,
    );
    done(opened(with_listing(bytes)));
}

#[test, expected_failure(abort_code = 44_007, location = essey_v3_sale::sale_room)]
fun open_with_a_listing_on_a_foreign_server_aborts_44007() {
    let mut servers = seal_servers::key_servers();
    *vector::borrow_mut(&mut servers, 2) = @0x5E;
    let bytes = ct(sale_room::package_id(), sale_room::listing_key_id(fx::sale_key()), servers, 2, LISTING_BLOB);
    done(opened(with_listing(bytes)));
}

/// `args()` with a bid window of `bid_steps` and a finish window of `finish_steps`, from `NOW`.
fun on_grid(bid_steps: u64, finish_steps: u64): Open {
    let mut o = args();
    o.close_ms = NOW + bid_steps * STEP;
    o.finish_by_ms = o.close_ms + finish_steps * STEP;
    o
}

fun open_on_grid(bid_steps: u64, finish_steps: u64) {
    let w = opened(on_grid(bid_steps, finish_steps));
    assert_eq!(w.room.close_ms(), NOW + bid_steps * STEP);
    assert_eq!(w.room.finish_by_ms(), NOW + (bid_steps + finish_steps) * STEP);
    done(w);
}

#[test]
fun open_with_a_bid_window_of_1_step() { open_on_grid(1, 6) }

#[test]
fun open_with_a_bid_window_of_72_steps() { open_on_grid(72, 6) }

#[test]
fun open_with_a_finish_window_of_72_steps() { open_on_grid(1, 72) }

/// DECISION-R1-SALE-GRID (decided): the SDK's sets (`time-grid.ts:11-12`).
#[test]
fun the_grid_is_the_decision_s_sets_inside_the_old_bounds() {
    let (step, bid_set, finish_set, memo_len) = sale_room::grid_for_testing();
    assert_eq!(step, STEP);
    assert_eq!(bid_set, vector[1, 6, 24, 72]);
    assert_eq!(finish_set, vector[6, 24, 72]);
    assert_eq!(memo_len, MEMO_LEN);
}

#[test, expected_failure(abort_code = 44_041, location = essey_v3_sale::sale_room)]
fun open_closing_now_aborts_44041() {
    let mut o = args();
    o.close_ms = NOW;
    done(opened(o));
}

#[test, expected_failure(abort_code = 44_041, location = essey_v3_sale::sale_room)]
fun open_with_a_bid_window_of_2_steps_aborts_44041() { done(opened(on_grid(2, 6))) }

#[test, expected_failure(abort_code = 44_041, location = essey_v3_sale::sale_room)]
fun open_with_a_finish_window_of_5_steps_aborts_44041() { done(opened(on_grid(1, 5))) }

#[test, expected_failure(abort_code = 44_041, location = essey_v3_sale::sale_room)]
fun open_finishing_at_close_aborts_44041() {
    let mut o = args();
    o.finish_by_ms = CLOSE;
    done(opened(o));
}

#[test, expected_failure(abort_code = 44_041, location = essey_v3_sale::sale_room)]
fun open_mid_step_closing_at_the_next_step_aborts_44041() {
    done(opened_at(NOW + STEP - 1, args()));
}

#[test, expected_failure(abort_code = 44_036, location = essey_v3_sale::sale_room)]
fun open_with_a_memo_one_byte_short_aborts_44036() {
    let mut o = args();
    o.memo.pop_back();
    done(opened(o));
}

#[test, expected_failure(abort_code = 44_036, location = essey_v3_sale::sale_room)]
fun open_with_a_memo_one_byte_long_aborts_44036() {
    let mut o = args();
    o.memo.push_back(0);
    done(opened(o));
}

macro fun open_with_r_at($slot: u64) {
    let mut o = args();
    let slot = $slot;
    if (slot == 0) o.seller_commit = domains::r();
    if (slot == 1) o.fallback = domains::r();
    if (slot == 2) o.posted = domains::r();
    done(opened(o));
}

#[test, expected_failure(abort_code = 44_025, location = essey_v3_sale::sale_room)]
fun open_with_a_seller_commit_outside_the_field_aborts_44025() { open_with_r_at!(0) }

#[test, expected_failure(abort_code = 44_025, location = essey_v3_sale::sale_room)]
fun open_with_a_fallback_outside_the_field_aborts_44025() { open_with_r_at!(1) }

#[test, expected_failure(abort_code = 44_025, location = essey_v3_sale::sale_room)]
fun open_with_a_posted_commit_outside_the_field_aborts_44025() { open_with_r_at!(2) }

#[test, expected_failure(abort_code = 40_022, location = essey_v3_config::keys)]
fun open_with_sale_key_0_aborts_40022() {
    let mut o = args();
    o.sale_key = 0;
    done(opened(o));
}

#[test, expected_failure(abort_code = 40_021, location = essey_v3_config::keys)]
fun open_twice_with_one_sale_key_aborts_40021() {
    let w = opened(args());
    let o = args();
    let World { mut sc, clock, fee_cap, pool_cap, mut pool, cfg, room, vault } = w;
    open_on(&mut sc, &mut pool, &clock, o, spec(o));
    done(World { sc, clock, fee_cap, pool_cap, pool, cfg, room, vault });
}

#[test, expected_failure(abort_code = 41_001, location = privacy_v3::pool)]
fun open_on_a_paused_pool_aborts_41001() {
    let (mut sc, clock, _fee_cap, pool_cap, mut pool, _cfg) = base();
    pool::set_paused(&pool_cap, &mut pool, true);
    let o = args();
    open_on(&mut sc, &mut pool, &clock, o, spec(o));
    abort
}

#[test, expected_failure(abort_code = 44_012, location = essey_v3_sale::sale_room)]
fun open_by_a_pass_scoped_to_another_key_aborts_44012() {
    let o = args();
    let mut sp = spec(o);
    sp.scope_key = o.sale_key + 1;
    done(opened_by(o, sp));
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun open_by_a_pass_for_nonce_1_aborts_41105() {
    let o = args();
    let mut sp = spec(o);
    sp.nonce = 1;
    done(opened_by(o, sp));
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun open_by_a_cancel_pass_aborts_41105() {
    let o = args();
    let mut sp = spec(o);
    sp.kind = b"cancel";
    done(opened_by(o, sp));
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun open_by_a_pass_for_another_pool_aborts_41105() {
    let o = args();
    let mut sp = spec(o);
    sp.pool = option::some(object::id_from_address(@0xB0));
    done(opened_by(o, sp));
}

/// One test per stored argument: the pass was made for the default, the call changes one value.
macro fun open_signed_for_default($change: |&mut Open|) {
    let mut o = args();
    $change(&mut o);
    done(opened_signed(o, args()));
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun open_with_another_seller_commit_than_signed_aborts_41105() {
    open_signed_for_default!(|o| o.seller_commit = o.seller_commit + 1);
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun open_with_another_fallback_than_signed_aborts_41105() {
    open_signed_for_default!(|o| o.fallback = o.fallback + 1);
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun open_with_a_posted_commit_other_than_signed_aborts_41105() {
    open_signed_for_default!(|o| o.posted = o.posted + 1);
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun open_with_a_listing_the_pass_did_not_sign_aborts_41105() {
    open_signed_for_default!(|o| o.listing = option::some(listing(fx::sale_key())));
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun open_with_a_memo_other_than_signed_aborts_41105() {
    open_signed_for_default!(|o| o.memo = memo_of(0x54));
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun open_with_another_close_than_signed_aborts_41105() {
    open_signed_for_default!(|o| *o = on_grid(6, 6));
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun open_with_another_finish_by_than_signed_aborts_41105() {
    open_signed_for_default!(|o| *o = on_grid(1, 24));
}

// ---- seal_approve_listing (design decision 0069 §2; Z1 PRV-22 a) ----

/// Membership fixtures of `privacy_v3::membership_fixtures` (move/v3/pool/tests/membership_fixtures.move),
/// all for `id_of_key(166)`, issuer (`READER_AX`, `READER_AY`), epoch 0, member: `seal_list` over
/// `seal_listing(_, SEAL_VIEWER)` at nonce 0, 1 and R - 1, `seal_bid` at nonce 1, and `sender_n1`, a
/// SENDER-domain pass bound to `LISTING_READER` at nonce 1. Listing reads use nonce 1.
const LISTING_KEY: u256 = 166;
const LISTING_READER: address = @0x443cddd1470f1ea4a9464eeadea5a1b2c3d4e5f60718293a4b5c6d7e8f901234;
/// The session address the SEAL fixtures bind (`membership_fixtures::seal_viewer`, design decision 0075).
const SEAL_VIEWER: address = @0x5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e5e;
const READER_AX: u256 = 15944627324083773346390189001500210680939402028015651549526524193195473201952;
const READER_AY: u256 = 17251889856797524237981285661279357764562574766148660962999867467495459148286;
const READER_TAG: u256 = 1651468198645267371540596504027351375923161084031155006633141021316676448712;
const READER_EXPIRY: u64 = 1793606400000;
const READER_NOW: u64 = 1793000000000;
/// `READER_NOW` is 200_000 ms into its step: one step from the next grid point.
const READER_CLOSE: u64 = READER_NOW + 400_000;
const LIST_N1_TAG: u256 = 1351432134907614614056894988574461189893330864551197885187781316757742552072;
const LIST_NMAX_TAG: u256 = 3504130987393512338302087616288536220418373379376237651787606190280926941374;
const LIST_NMAX: u256 = 21888242871839275222246405745257275088548364400416034343698204186575808495616;
fun seal_list_proof(): vector<u8> {
    x"6ad9f3c8fd8f25533f4938fa1ed6ed1295f41341f85e8e160df0a48dfb34eb95988f2865305414646fd02a671c62ee7d03f85c751ae8e0b2ecd0b16c70cb0d13f9a52f49069d13938b47e75d6add8b2111c66e6fcc2f903a336288fd5065dd90d2c1970065054500be3075bd6b311017a0f2f3847fcb4ea61ec21c552adc8da6"
}

fun seal_list_n1_proof(): vector<u8> {
    x"103591eadfcd823fa6fc19a7dae46c4902851e27b1707b0019f62e48f0807e05f43425aa793112d8829aa0ba9fd34f78d90f425d2651776b6e7420ac66aae01424bcdcb7e5b695a3b3a81ca2a99370c89b0d59dc58801e556b2b29c3374f779ee549d451efb0a92e7864314ef38fb1b0884123ff9b006bec3349d5afb08c3516"
}

fun seal_list_nmax_proof(): vector<u8> {
    x"cd7ccc183f4744a0f435e7b564f1efb5a3e361a3ba5e0dcd5c58421f26518d0ccadf80760921ea60092035e3ab6b7903a9024e18a2a47e99f54561862dce2a1ec9fcb6d936b662d0c694c302c3890eb47ae1cbe274d9909fd5e51bb6ce4ef7afeb73a6eb95373b515935a2db9b05bb85e7b972874f12b587e4c6432ceb9c9e87"
}

fun seal_bid_n1_proof(): vector<u8> {
    x"499348d38499170f06c93419abc0036e37637359d961cc379483403d81edb4aab664f64fe8b926e5cc14c7512317532419495d2f309d156e72b27e7b1472ed1713ea3eb8e76fe4be20cc017813031f832fc0bec246fc6c4253ef2f6048381b88c3510c6465c86c336f872e8049e4bf1195951f19fdb74abd1002f616cb53aa9a"
}

fun sender_n1_proof(): vector<u8> {
    x"89a295a0c1d28a47958571bcd67254197ff6ebe380ee8d56a9ac56527c4666926dfefa7ea5f252883e5e100131c48b527c5c7e0cc5e6536f540321eab1822a2e267950eed6715e1895cba6c805d9501fff7f18a5ac4a84b237eaa121fe8f9e2ab81d7d8011aafa7f49c8434215094a6269dcc148754041c47ff2708d7b34f005"
}

/// What a reader hands `seal_approve_listing` beside the room, pool, config, key and clock.
public struct Read has copy, drop {
    id: vector<u8>,
    sender: address,
    tag: u256,
    nonce: u256,
    expiry: u64,
    proof: vector<u8>,
    root: u256,
    fee_commit: u256,
    funds: vector<u8>,
}

/// The nonce-1 member read with its funds proof over the pool root that holds the reader's note.
fun good_read(): Read {
    Read {
        id: sale_room::listing_key_id(LISTING_KEY),
        sender: SEAL_VIEWER,
        tag: LIST_N1_TAG,
        nonce: 1,
        expiry: READER_EXPIRY,
        proof: seal_list_n1_proof(),
        root: ffx::main_root(),
        fee_commit: fx::fee_commit(),
        funds: ffx::main_proof(),
    }
}

/// A room the real `open` made under `LISTING_KEY` with seller tag `tag`, with or without a pinned
/// listing, the member PassKey on the fixture issuer, and the clock before the pass expiry.
fun seal_world(listed: bool, tag: u256): (World, PassKey, PassAdminCap) {
    let mut o = args();
    o.sale_key = LISTING_KEY;
    o.close_ms = READER_CLOSE;
    o.finish_by_ms = o.close_ms + 6 * STEP;
    if (listed) o.listing = option::some(listing(LISTING_KEY));
    let mut sp = spec(o);
    sp.tag = tag;
    let mut w = opened_at_by(READER_NOW, o, sp);
    membership::init_for_testing(w.sc.ctx());
    w.sc.next_tx(ADMIN);
    let mut cap = w.sc.take_from_sender<PassAdminCap>();
    let mut key = w.sc.take_shared<PassKey>();
    membership::rotate(&mut cap, &mut key, READER_AX, READER_AY);
    let l = ffx::main_leaves();
    assert_eq!(w.pool.root(), fx::root());
    pool::insert_into_tree_0_for_testing(&mut w.pool, l[4], l[5]);
    (w, key, cap)
}

fun listing_world(listed: bool): (World, PassKey, PassAdminCap) { seal_world(listed, SELLER_TAG) }

fun read_on(w: &mut World, pool: &Pool<SUI>, cfg: &FeeConfig<SUI>, key: &PassKey, r: Read) {
    w.sc.next_tx(r.sender);
    sale_room::seal_approve_listing_for_testing(
        r.id, &w.room, pool, cfg, key, r.tag, r.expiry, r.proof, r.nonce, r.root, r.fee_commit, r.funds,
        &w.clock, w.sc.ctx(),
    );
}

fun read_with_cfg(w: &mut World, cfg: &FeeConfig<SUI>, key: &PassKey, r: Read) {
    w.sc.next_tx(r.sender);
    sale_room::seal_approve_listing_for_testing(
        r.id, &w.room, &w.pool, cfg, key, r.tag, r.expiry, r.proof, r.nonce, r.root, r.fee_commit, r.funds,
        &w.clock, w.sc.ctx(),
    );
}

fun read(w: &mut World, key: &PassKey, r: Read) {
    w.sc.next_tx(r.sender);
    sale_room::seal_approve_listing_for_testing(
        r.id, &w.room, &w.pool, &w.cfg, key, r.tag, r.expiry, r.proof, r.nonce, r.root, r.fee_commit, r.funds,
        &w.clock, w.sc.ctx(),
    );
}

fun listing_done(w: World, key: PassKey, cap: PassAdminCap) {
    ts::return_shared(key);
    ts::return_to_address(ADMIN, cap);
    done(w);
}

#[test]
fun a_member_with_a_funds_proof_reads_the_listing() {
    assert_eq!(object::id_from_address(ffx::kit_room()), keys::id_of_key(LISTING_KEY));
    assert_eq!(ffx::kit_viewer(), SEAL_VIEWER);
    assert_eq!(ffx::nonce(), good_read().nonce);
    let (mut w, key, cap) = listing_world(true);
    read(&mut w, &key, good_read());
    listing_done(w, key, cap);
}

/// PRV-22 (a): a good pass, a known root and an accepted fee commit still need the funds proof of this read.
#[test, expected_failure(abort_code = 44_027, location = essey_v3_sale::sale_room)]
fun a_good_listing_pass_alone_is_not_enough_the_funds_proof_decides() {
    let (mut w, key, cap) = listing_world(true);
    let mut r = good_read();
    r.funds = ffx::other_nonce_proof();
    read(&mut w, &key, r);
    listing_done(w, key, cap);
}

/// The funds proof holds for its own root only, even when another root is known to the pool.
#[test, expected_failure(abort_code = 44_027, location = essey_v3_sale::sale_room)]
fun a_funds_proof_against_another_known_root_is_refused_44027() {
    let (mut w, key, cap) = listing_world(true);
    let mut r = good_read();
    r.root = fx::root();
    read(&mut w, &key, r);
    listing_done(w, key, cap);
}

/// `fee_config::acceptable` takes the previous commit inside its grace window, and the funds proof opens it.
#[test]
fun a_listing_read_against_the_previous_fee_commit_in_grace_passes_with_the_funds_proof() {
    let (mut w, key, cap) = listing_world(true);
    update_fee(&mut w);
    read(&mut w, &key, good_read());
    listing_done(w, key, cap);
}

/// The pass at nonce r - 1 is valid, but the funds proof is bound to nonce 1.
#[test, expected_failure(abort_code = 44_027, location = essey_v3_sale::sale_room)]
fun a_listing_read_at_nonce_r_minus_1_needs_a_funds_proof_for_that_nonce_44027() {
    let (mut w, key, cap) = listing_world(true);
    let mut r = good_read();
    r.tag = LIST_NMAX_TAG;
    r.nonce = LIST_NMAX;
    r.proof = seal_list_nmax_proof();
    read(&mut w, &key, r);
    listing_done(w, key, cap);
}

#[test, expected_failure(abort_code = 44_027, location = essey_v3_sale::sale_room)]
fun a_listing_read_against_a_root_the_pool_never_had_is_refused_44027() {
    let (mut w, key, cap) = listing_world(true);
    let mut r = good_read();
    r.root = fx::root() + 1;
    read(&mut w, &key, r);
    listing_done(w, key, cap);
}

#[test, expected_failure(abort_code = 44_025, location = essey_v3_sale::sale_room)]
fun a_listing_read_with_root_r_is_refused_44025() {
    let (mut w, key, cap) = listing_world(true);
    let mut r = good_read();
    r.root = domains::r();
    read(&mut w, &key, r);
    listing_done(w, key, cap);
}

#[test, expected_failure(abort_code = 44_027, location = essey_v3_sale::sale_room)]
fun a_listing_read_against_a_fee_commit_the_config_does_not_hold_is_refused_44027() {
    let (mut w, key, cap) = listing_world(true);
    let mut r = good_read();
    r.fee_commit = 777;
    read(&mut w, &key, r);
    listing_done(w, key, cap);
}

#[test, expected_failure(abort_code = 44_027, location = essey_v3_sale::sale_room)]
fun a_listing_read_against_fee_commit_0_is_refused_44027() {
    let (mut w, key, cap) = listing_world(true);
    let mut r = good_read();
    r.fee_commit = 0;
    read(&mut w, &key, r);
    listing_done(w, key, cap);
}

#[test, expected_failure(abort_code = 44_027, location = essey_v3_sale::sale_room)]
fun a_listing_read_against_the_previous_fee_commit_after_grace_is_refused_44027() {
    let (mut w, key, cap) = listing_world(true);
    update_fee(&mut w);
    let now = w.clock.timestamp_ms();
    w.clock.set_for_testing(now + 3_600_001);
    read(&mut w, &key, good_read());
    listing_done(w, key, cap);
}

/// The wrong coin's pool is a type error (`Pool<C>` of the room); another pool of the coin is refused.
#[test, expected_failure(abort_code = 44_010, location = essey_v3_sale::sale_room)]
fun a_listing_read_on_another_pool_is_refused_44010() {
    let (mut w, key, cap) = listing_world(true);
    let (pool, cfg) = other_pool(&mut w);
    read_on(&mut w, &pool, &cfg, &key, good_read());
    destroy(pool);
    destroy(cfg);
    listing_done(w, key, cap);
}

#[test, expected_failure(abort_code = 44_022, location = essey_v3_sale::sale_room)]
fun a_listing_read_with_a_fee_config_the_pool_did_not_pin_is_refused_44022() {
    let (mut w, key, cap) = listing_world(true);
    let cfg = other_cfg(&mut w);
    read_with_cfg(&mut w, &cfg, &key, good_read());
    destroy(cfg);
    listing_done(w, key, cap);
}

/// design decision 0075, I1: a key server replaying a request under its own session address moves the SEAL lane.
#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun the_same_listing_read_under_another_sender_is_refused_41101() {
    let (mut w, key, cap) = listing_world(true);
    let mut r = good_read();
    r.sender = @0xBEEF;
    read(&mut w, &key, r);
    listing_done(w, key, cap);
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_listing_proof_bound_to_one_session_is_refused_for_another_sender_41101() {
    let (mut w, key, cap) = listing_world(true);
    let mut r = good_read();
    r.sender = LISTING_READER;
    read(&mut w, &key, r);
    listing_done(w, key, cap);
}

/// A transaction `sender` signs and `sponsor` pays gas for (AUD-SSB-R1 F3).
fun sponsored(sender: address, sponsor: address): TxContext {
    let tx_hash = x"5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b";
    tx_context::create(sender, tx_hash, 0, READER_NOW, 0, 1_000, 1_000, 10_000_000, option::some(sponsor))
}

fun read_sponsored(w: &World, key: &PassKey, sender: address, sponsor: address) {
    let ctx = sponsored(sender, sponsor);
    let r = good_read();
    sale_room::seal_approve_listing_for_testing(
        r.id, &w.room, &w.pool, &w.cfg, key, r.tag, r.expiry, r.proof, r.nonce, r.root, r.fee_commit, r.funds,
        &w.clock, &ctx,
    );
}

/// The sponsored read binds its sender: it passes the pass and the funds proof.
#[test]
fun a_sponsored_listing_read_binds_the_sender() {
    let (w, key, cap) = listing_world(true);
    read_sponsored(&w, &key, SEAL_VIEWER, LISTING_READER);
    listing_done(w, key, cap);
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_listing_proof_bound_to_the_sponsor_is_refused_for_its_sender_41101() {
    let (w, key, cap) = listing_world(true);
    read_sponsored(&w, &key, LISTING_READER, SEAL_VIEWER);
    listing_done(w, key, cap);
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_sender_domain_pass_is_refused_for_the_listing_41101() {
    let (mut w, key, cap) = listing_world(true);
    let mut r = good_read();
    r.sender = LISTING_READER;
    r.proof = sender_n1_proof();
    read(&mut w, &key, r);
    listing_done(w, key, cap);
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_bid_seal_pass_is_refused_for_the_listing_41101() {
    let (mut w, key, cap) = listing_world(true);
    let mut r = good_read();
    r.proof = seal_bid_n1_proof();
    read(&mut w, &key, r);
    listing_done(w, key, cap);
}

/// VER-SALE-SEAL-BID-R1 F1, 0077-1: a valid nonce-0 listing proof is refused.
#[test, expected_failure(abort_code = 44_027, location = essey_v3_sale::sale_room)]
fun a_listing_read_at_nonce_0_is_refused_44027() {
    let (mut w, key, cap) = listing_world(true);
    let mut r = good_read();
    r.tag = READER_TAG;
    r.nonce = 0;
    r.proof = seal_list_proof();
    read(&mut w, &key, r);
    listing_done(w, key, cap);
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_listing_proof_at_nonce_1_is_refused_at_nonce_2_41101() {
    let (mut w, key, cap) = listing_world(true);
    let mut r = good_read();
    r.nonce = 2;
    read(&mut w, &key, r);
    listing_done(w, key, cap);
}

#[test, expected_failure(abort_code = 41_107, location = privacy_v3::membership)]
fun a_listing_nonce_of_r_is_refused_41107() {
    assert!(LIST_NMAX + 1 == domains::r());
    let (mut w, key, cap) = listing_world(true);
    let mut r = good_read();
    r.tag = READER_TAG;
    r.nonce = domains::r();
    r.proof = seal_list_proof();
    read(&mut w, &key, r);
    listing_done(w, key, cap);
}

#[test, expected_failure(abort_code = 44_027, location = essey_v3_sale::sale_room)]
fun the_listing_key_for_another_id_is_refused_44027() {
    let (mut w, key, cap) = listing_world(true);
    let mut r = good_read();
    r.id = sale_room::listing_key_id(LISTING_KEY + 1);
    read(&mut w, &key, r);
    listing_done(w, key, cap);
}

#[test, expected_failure(abort_code = 44_027, location = essey_v3_sale::sale_room)]
fun the_listing_key_of_a_room_with_no_listing_is_refused_44027() {
    let (mut w, key, cap) = listing_world(false);
    read(&mut w, &key, good_read());
    listing_done(w, key, cap);
}

#[test, expected_failure(abort_code = 41_102, location = privacy_v3::membership)]
fun the_listing_key_after_the_pass_expiry_is_refused_41102() {
    let (mut w, key, cap) = listing_world(true);
    w.clock.set_for_testing(READER_EXPIRY);
    read(&mut w, &key, good_read());
    listing_done(w, key, cap);
}

/// design decision 0061 §2.5: OPEN only.
#[test, expected_failure(abort_code = 44_027, location = essey_v3_sale::sale_room)]
fun the_listing_key_of_a_cancelled_room_is_refused_44027() {
    let (mut w, key, cap) = listing_world(true);
    let action = sale_room::action_hash(LISTING_KEY, 1, b"cancel", vector[]);
    sale_room::cancel(&mut w.room, &mut w.vault, &mut w.pool, pass(SELLER_TAG, LISTING_KEY, action));
    read(&mut w, &key, good_read());
    listing_done(w, key, cap);
}

#[test, expected_failure(abort_code = 44_027, location = essey_v3_sale::sale_room)]
fun the_listing_key_of_an_expired_room_is_refused_44027() {
    let (mut w, key, cap) = listing_world(true);
    let finish_by = w.room.finish_by_ms();
    w.clock.set_for_testing(finish_by);
    expire(&mut w);
    read(&mut w, &key, good_read());
    listing_done(w, key, cap);
}

#[test, expected_failure(abort_code = 44_027, location = essey_v3_sale::sale_room)]
fun the_listing_key_of_a_settled_room_is_refused_44027() {
    let (mut w, key, cap) = listing_world(true);
    w.clock.set_for_testing(READER_CLOSE);
    settle(&mut w, winner());
    read(&mut w, &key, good_read());
    listing_done(w, key, cap);
}

// ---- cancel ----

/// An OPEN room from the real `open`: the seller's tag stored, nonce 0 used by "open".
fun unbid(): World { opened(args()) }

fun pass(tag: u256, key: u256, action: u256): Membership {
    membership::mint_for_testing(
        tag, keys::id_of_key(key), membership::domain_spend(), membership::role_member(),
        option::some(action), 0,
    )
}

/// The seller's pass for "cancel" at `nonce`.
fun cancel_pass(nonce: u64): Membership {
    pass(SELLER_TAG, fx::sale_key(), sale_room::action_hash(fx::sale_key(), nonce, b"cancel", vector[]))
}

fun cancel(w: &mut World, p: Membership) {
    sale_room::cancel(&mut w.room, &mut w.vault, &mut w.pool, p);
}

#[test]
fun cancel_by_the_seller_pass_sets_the_fallback_claim() {
    let mut w = unbid();
    let index = w.pool.next_index();
    cancel(&mut w, cancel_pass(1));
    assert_eq!(w.room.state(), 3);
    assert_eq!(w.vault.claim_of(), option::some(fx::seller_item_fallback()));
    assert_eq!(w.room.nonce_for_testing(), 2);
    assert_eq!(w.pool.next_index(), index);
    assert_eq!(room_events(), 1);
    done(w);
}

/// The room cannot see bids, so it cannot refuse a cancel once bids exist; bidders' locks are untouched and
/// come back through their own reclaim, exactly as after an `expire`.
#[test]
fun cancel_after_close_with_bids_in_the_pool_leaves_their_locks_spendable() {
    let mut w = unbid();
    w.clock.set_for_testing(CLOSE);
    cancel(&mut w, cancel_pass(1));
    assert_eq!(w.room.state(), 3);
    spend_in_pool(&mut w, fx::winner_n_lock(), fx::second_bid_n_lock());
    done(w);
}

/// E-38 against an independent reference: Python `hashlib.blake2b(digest_size=32)` over
/// `b"ess3/act/" ‖ kind ‖ "/" ‖ sale_key (32 B LE) ‖ nonce (8 B LE) ‖ args`, read big-endian, mod r
/// (`/srv/essey/swarm/logs/SALE-ENTRIES/action-hash-ref.txt`).
#[test]
fun the_action_hash_is_the_e38_encoding() {
    assert_eq!(
        sale_room::action_hash(fx::sale_key(), 1, b"cancel", vector[]),
        8443919367930454475746220730812605220505990392903281093394018965018049778737,
    );
    assert_eq!(
        sale_room::action_hash(0x1234, 1, b"cancel", vector[]),
        21743993460683703824321833923379885729665103735549727144141053673336999768827,
    );
    assert_eq!(
        sale_room::action_hash(fx::sale_key(), 0, b"open", x"010203"),
        5068046606455528241863801889354643671710127771219879544982932332882953380698,
    );
}

#[test, expected_failure(abort_code = 44_008, location = essey_v3_sale::sale_room)]
fun cancel_by_another_members_pass_aborts_44008() {
    let mut w = unbid();
    let action = sale_room::action_hash(fx::sale_key(), 1, b"cancel", vector[]);
    cancel(&mut w, pass(SELLER_TAG + 1, fx::sale_key(), action));
    done(w);
}

#[test, expected_failure(abort_code = 44_008, location = essey_v3_sale::sale_room)]
fun cancel_by_a_pass_with_tag_0_aborts_44008() {
    let mut w = unbid();
    let action = sale_room::action_hash(fx::sale_key(), 1, b"cancel", vector[]);
    cancel(&mut w, pass(0, fx::sale_key(), action));
    done(w);
}

#[test, expected_failure(abort_code = 44_012, location = essey_v3_sale::sale_room)]
fun cancel_by_a_pass_scoped_to_another_key_aborts_44012() {
    let mut w = unbid();
    let action = sale_room::action_hash(fx::sale_key(), 1, b"cancel", vector[]);
    cancel(&mut w, pass(SELLER_TAG, fx::sale_key() + 1, action));
    done(w);
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun cancel_by_a_pass_for_the_used_nonce_aborts_41105() {
    let mut w = unbid();
    cancel(&mut w, cancel_pass(0));
    done(w);
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun cancel_by_a_pass_for_another_action_aborts_41105() {
    let mut w = unbid();
    let action = sale_room::action_hash(fx::sale_key(), 1, b"expire", vector[]);
    cancel(&mut w, pass(SELLER_TAG, fx::sale_key(), action));
    done(w);
}

#[test, expected_failure(abort_code = 44_001, location = essey_v3_sale::sale_room)]
fun cancel_twice_aborts_44001() {
    let mut w = unbid();
    cancel(&mut w, cancel_pass(1));
    cancel(&mut w, cancel_pass(2));
    done(w);
}

#[test, expected_failure(abort_code = 44_001, location = essey_v3_sale::sale_room)]
fun cancel_after_expire_aborts_44001() {
    let mut w = unbid();
    w.clock.set_for_testing(FINISH_BY);
    expire(&mut w);
    cancel(&mut w, cancel_pass(1));
    done(w);
}

#[test, expected_failure(abort_code = 44_001, location = essey_v3_sale::sale_room)]
fun cancel_after_a_settlement_aborts_44001() {
    let mut w = settled();
    cancel(&mut w, cancel_pass(1));
    done(w);
}

#[test, expected_failure(abort_code = 44_023, location = essey_v3_sale::sale_room)]
fun cancel_into_another_rooms_vault_aborts_44023() {
    let mut w = unbid();
    let mut other = other_vault(&mut w);
    sale_room::cancel(&mut w.room, &mut other, &mut w.pool, cancel_pass(1));
    destroy(other);
    done(w);
}

#[test, expected_failure(abort_code = 44_010, location = essey_v3_sale::sale_room)]
fun cancel_on_another_pool_aborts_44010() {
    let mut w = unbid();
    let (mut pool, cfg) = other_pool(&mut w);
    sale_room::cancel(&mut w.room, &mut w.vault, &mut pool, cancel_pass(1));
    destroy(pool);
    destroy(cfg);
    done(w);
}

#[test, expected_failure(abort_code = 41_001, location = privacy_v3::pool)]
fun cancel_on_a_paused_pool_aborts_41001() {
    let mut w = unbid();
    pause(&mut w);
    cancel(&mut w, cancel_pass(1));
    done(w);
}

// ---- vault::claim (R1's ItemClaim proofs; ItemClaim is unchanged) ----

/// What a caller hands `vault::claim`.
public struct Claim has drop { proof: vector<u8>, n: u256, recipient: address, relayer: address }

/// Every ItemClaim fixture but two is proved for `fx::item_recipient()` and `RELAYER`.
fun item_claim(proof: vector<u8>, n: u256): Claim {
    Claim { proof, n, recipient: fx::item_recipient(), relayer: RELAYER }
}

fun item_winner(): Claim { item_claim(fx::item_winner_proof(), fx::item_winner_n()) }

fun item_seller(): Claim { item_claim(fx::item_seller_proof(), fx::item_seller_n()) }

fun claim(w: &mut World, c: Claim) { vault::claim(&mut w.vault, c.proof, c.n, c.recipient, c.relayer) }

/// One `VaultUpdated` whose BCS is the vault id: the §2.10 shape `VaultUpdated{id}` and no other field.
fun assert_one_vault_updated(w: &World) {
    let events = event::events_by_type<VaultUpdated>();
    assert_eq!(events.length(), 1);
    assert_eq!(bcs::to_bytes(&events[0]), object::id(&w.vault).to_bytes());
}

/// The world's one `Item` is at `to`, the vault is empty and one `VaultUpdated` names the vault.
fun assert_claimed_to(w: &mut World, to: address) {
    assert_one_vault_updated(w);
    assert!(!w.vault.holds_item_for_testing());
    w.sc.next_tx(ADMIN);
    destroy(w.sc.take_from_address<Item>(to));
}

fun cancelled(): World {
    let mut w = unbid();
    cancel(&mut w, cancel_pass(1));
    w
}

#[test]
fun a_winners_proof_moves_the_item_to_the_recipient_and_empties_the_vault() {
    let mut w = settled();
    assert!(w.vault.holds_item_for_testing());
    w.sc.next_tx(ADMIN);
    claim(&mut w, item_winner());
    assert_claimed_to(&mut w, fx::item_recipient());
    done(w);
}

#[test, expected_failure(abort_code = 44_101, location = essey_v3_sale::vault)]
fun claim_before_a_claim_is_set_aborts_44101() {
    let mut w = open_room();
    claim(&mut w, item_winner());
    done(w);
}

#[test, expected_failure(abort_code = 44_102, location = essey_v3_sale::vault)]
fun a_second_claim_aborts_44102() {
    let mut w = settled();
    claim(&mut w, item_winner());
    claim(&mut w, item_winner());
    done(w);
}

#[test, expected_failure(abort_code = 44_103, location = essey_v3_sale::vault)]
fun claim_with_a_proof_made_for_another_recipient_aborts_44103() {
    let mut w = settled();
    claim(&mut w, item_claim(fx::item_other_recipient_proof(), fx::item_other_recipient_n()));
    done(w);
}

#[test, expected_failure(abort_code = 44_103, location = essey_v3_sale::vault)]
fun claim_with_a_proof_made_for_another_relayer_aborts_44103() {
    let mut w = settled();
    claim(&mut w, item_claim(fx::item_other_relayer_proof(), fx::item_other_relayer_n()));
    done(w);
}

#[test, expected_failure(abort_code = 44_103, location = essey_v3_sale::vault)]
fun claim_with_a_proof_made_for_another_room_aborts_44103() {
    let mut w = settled();
    claim(&mut w, item_claim(fx::item_other_room_proof(), fx::item_other_room_n()));
    done(w);
}

/// The second bid's key opens a commitment the vault never holds once bid 1 settled.
#[test, expected_failure(abort_code = 44_103, location = essey_v3_sale::vault)]
fun claim_with_a_losers_proof_aborts_44103() {
    let mut w = settled();
    claim(&mut w, item_claim(fx::item_loser0_proof(), fx::item_loser0_n()));
    done(w);
}

#[test, expected_failure(abort_code = 44_103, location = essey_v3_sale::vault)]
fun the_sellers_fallback_proof_does_not_claim_a_settled_item_44103() {
    let mut w = settled();
    claim(&mut w, item_seller());
    done(w);
}

#[test]
fun after_expire_the_sellers_fallback_proof_claims() {
    let mut w = expired();
    w.sc.next_tx(ADMIN);
    claim(&mut w, item_seller());
    assert_claimed_to(&mut w, fx::item_recipient());
    done(w);
}

#[test, expected_failure(abort_code = 44_103, location = essey_v3_sale::vault)]
fun after_expire_a_winners_proof_aborts_44103() {
    let mut w = expired();
    claim(&mut w, item_winner());
    done(w);
}

/// The vault here is the one the real `open` made: its `room_field` is the `sale_key` `open` took.
#[test]
fun after_cancel_the_sellers_fallback_proof_claims() {
    let mut w = cancelled();
    w.sc.next_tx(ADMIN);
    claim(&mut w, item_seller());
    assert_claimed_to(&mut w, fx::item_recipient());
    done(w);
}

#[test, expected_failure(abort_code = 0x40000, location = std::option)]
fun a_second_set_claim_aborts_in_fill() {
    let mut w = settled();
    w.vault.set_claim(fx::seller_item_fallback());
    done(w);
}

#[test]
fun the_codes_are_the_vault_range() {
    assert_eq!(vault::abort_codes_for_testing(), vector[44_101, 44_102, 44_103]);
}

/// Z1 retires the bid, pick, slash and reclaim codes; the rest keep their R1 values.
#[test]
fun the_codes_are_the_sale_room_range() {
    assert_eq!(sale_room::abort_codes_for_testing(), vector[
        44_001, 44_003, 44_004, 44_007, 44_008, 44_010, 44_012, 44_017, 44_022, 44_023, 44_025, 44_027, 44_033,
        44_034, 44_036, 44_041,
    ]);
}

// ---- open_by_sender (D1) ----

const HOLDER: address = @0xD1D1D1D1D1D1D1D1D1D1D1D1D1D1D1D1D1D1D1D1D1D1D1D1D1D1D1D1D1D1D1D1;
const OTHER_HOLDER: address = @0xD2D2D2D2D2D2D2D2D2D2D2D2D2D2D2D2D2D2D2D2D2D2D2D2D2D2D2D2D2D2D2D2;
/// Python `hashlib.blake2b(digest_size=32)` over the bytes of `ARGS_ACTION` and of `LISTED_ACTION` with the
/// sender 0xC0 where the item id stood, under the kind `open_by_sender`. `packages/sdk-v3/test/sales-seller.test.ts`
/// pins the listed one against the SDK's encoding.
const SENDER_ACTION: u256 = 11090865051198872337541941314640080795192289398938737521477970304585174114745;
const SENDER_LISTED_ACTION: u256 = 12183271181403127179165901394994571464225796181213051038430979600103104004257;

/// The seller pass `open_by_sender` takes from `sender`: `encode` with the sender's 32 bytes as the bound id.
fun sender_spec(o: Open, sender: address): Spec {
    let mut sp = spec(o);
    sp.kind = b"open_by_sender";
    sp.item = option::some(object::id_from_address(sender));
    sp
}

fun call_open_by_sender<T: key + store>(
    reg: &mut KeyRegistry,
    pool: &mut Pool<SUI>,
    p: Membership,
    item: T,
    o: Open,
    clock: &Clock,
    ctx: &mut TxContext,
): ID {
    sale_room::open_by_sender(
        reg, pool, p, item, o.sale_key, o.seller_commit, o.fallback, o.posted, o.listing, o.memo, o.close_ms,
        o.finish_by_ms, clock, ctx,
    )
}

/// `sender` makes the item and opens in one transaction, as the PTB's `demo::mint` then `open_by_sender` do.
fun open_by_sender_on(sc: &mut Scenario, pool: &mut Pool<SUI>, clock: &Clock, sender: address, sp: Spec): ID {
    sc.next_tx(sender);
    let mut reg = sc.take_shared<KeyRegistry>();
    let item = Item { id: object::new(sc.ctx()) };
    let p = mint(&sp, object::id(pool), object::id(&item), type_bytes<Item>());
    let id = call_open_by_sender(&mut reg, pool, p, item, sp.signed, clock, sc.ctx());
    ts::return_shared(reg);
    id
}

fun opened_by_sender(sender: address, sp: Spec): World {
    let (mut sc, clock, fee_cap, pool_cap, mut pool, cfg) = base();
    let id = open_by_sender_on(&mut sc, &mut pool, &clock, sender, sp);
    sc.next_tx(ADMIN);
    let room = sc.take_shared_by_id<SaleRoom<SUI>>(id);
    let vault = sc.take_shared<ItemVault<Item>>();
    World { sc, clock, fee_cap, pool_cap, pool, cfg, room, vault }
}

fun holds(hay: &vector<u8>, needle: &vector<u8>): bool {
    let (n, m) = (hay.length(), needle.length());
    let mut i = 0;
    while (i + m <= n) {
        let mut j = 0;
        while (j < m && hay[i + j] == needle[j]) j = j + 1;
        if (j == m) return true;
        i = i + 1;
    };
    false
}

#[test]
fun open_by_sender_opens_over_an_item_made_in_the_same_transaction() {
    let w = opened_by_sender(HOLDER, sender_spec(args(), HOLDER));
    let (sale_key, pool_id, seller_commit, fallback, posted, close_ms, finish_by_ms) = w.room.stored_for_testing();
    assert_eq!(sale_key, fx::sale_key());
    assert_eq!(pool_id, object::id(&w.pool));
    assert_eq!(seller_commit, fx::seller_commit());
    assert_eq!(fallback, fx::seller_item_fallback());
    assert_eq!(posted, fx::posted_commit());
    assert_eq!(close_ms, CLOSE);
    assert_eq!(finish_by_ms, FINISH_BY);
    assert_eq!(w.room.state(), 0);
    assert_eq!(w.room.seller_tag_for_testing(), SELLER_TAG);
    assert_eq!(w.room.nonce_for_testing(), 1);
    assert_eq!(w.vault.room_of(), object::id(&w.room));
    assert!(w.vault.claim_of().is_none());
    done(w);
}

#[test]
fun the_open_by_sender_arguments_are_the_q1c_encoding_with_the_sender() {
    let pool_id = object::id_from_address(@0xB0);
    let sender = object::id_from_address(@0xC0);
    assert_eq!(
        sale_room::action_hash(fx::sale_key(), 0, b"open_by_sender", encode(&args(), pool_id, sender, ITEM_TYPE)),
        SENDER_ACTION,
    );
    let listed = encode(&with_listing(x"010203"), pool_id, sender, ITEM_TYPE);
    assert_eq!(sale_room::action_hash(fx::sale_key(), 0, b"open_by_sender", listed), SENDER_LISTED_ACTION);
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun a_pass_over_one_sender_does_not_open_from_another() {
    done(opened_by_sender(OTHER_HOLDER, sender_spec(args(), HOLDER)));
}

/// The two opens sign under their own kinds, so neither pass serves the other entry.
#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun an_open_pass_over_the_senders_bytes_does_not_open_by_sender() {
    let mut sp = sender_spec(args(), HOLDER);
    sp.kind = b"open";
    done(opened_by_sender(HOLDER, sp));
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun an_open_by_sender_pass_over_the_item_id_does_not_open() {
    let o = args();
    let mut sp = spec(o);
    sp.kind = b"open_by_sender";
    done(opened_by(o, sp));
}

/// D1: the room and the vault store nothing of who opened. The pool id is the control: `holds` finds it.
#[test]
fun open_by_sender_stores_the_sender_in_neither_the_room_nor_the_vault() {
    let w = opened_by_sender(HOLDER, sender_spec(args(), HOLDER));
    let who = HOLDER.to_bytes();
    let room = bcs::to_bytes(&w.room);
    assert!(holds(&room, &object::id(&w.pool).to_bytes()));
    assert!(!holds(&room, &who));
    assert!(!holds(&bcs::to_bytes(&w.vault), &who));
    done(w);
}

#[test]
fun open_by_sender_emits_one_room_update_that_carries_the_room_id_only() {
    let (mut sc, clock, fee_cap, pool_cap, mut pool, cfg) = base();
    let id = open_by_sender_on(&mut sc, &mut pool, &clock, HOLDER, sender_spec(args(), HOLDER));
    let updates = event::events_by_type<RoomUpdated>();
    assert_eq!(updates.length(), 1);
    assert_eq!(bcs::to_bytes(&updates[0]), id.to_bytes());
    assert_eq!(event::events_by_type<VaultUpdated>().length(), 0);
    sc.next_tx(ADMIN);
    let room = sc.take_shared_by_id<SaleRoom<SUI>>(id);
    let vault = sc.take_shared<ItemVault<Item>>();
    done(World { sc, clock, fee_cap, pool_cap, pool, cfg, room, vault });
}
