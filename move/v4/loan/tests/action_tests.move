#[test_only]
module essey_v4::action_tests;

use essey_v3_config::fee_config::{Self, FeeAdminCap, FeeConfig};
use essey_v3_config::seal_servers;
use essey_v3_market::market::{Self, Market, MarketAdminCap, Registry};
use essey_v3_market::price::{Self, Reading};
use essey_v3_oracle_local::standin::{Self, PriceInfoObject as StandinPrice};
use essey_v3_oracle_local::standin_oracle::{Self, StandinOracle};
use essey_v3_oracle_pyth::pyth_oracle::{Self, PythOracle, PythOracleInverse};
use essey_v4::action::{Self, Acted, Acted2, LoanW4};
use essey_v4::digests;
use essey_v4::domains;
use essey_v4::floor;
use essey_v4::keeper_key;
use essey_v4::outer;
use essey_v4::seal_set_v2;
use essey_v4::state_book::{Self, BookAdminCap, StateBook};
use essey_v4::state_tree;
use essey_v4::tcoll::TCOLL;
use essey_v4::tloan::TLOAN;
use essey_v4_membership::membership::{Self, Membership};
use essey_v4_pool::pool::{Self, Pool, PoolAdminCap};
use pyth::i64;
use pyth::price as pyth_price;
use pyth::price_feed;
use pyth::price_identifier;
use pyth::price_info::{Self, PriceInfoObject};
use seal::bf_hmac_encryption as bf;
use std::unit_test::{assert_eq, destroy};
use sui::bcs;
use sui::clock::{Self, Clock};
use sui::coin_registry;
use sui::event;
use sui::test_scenario::{Self as ts, Scenario};
use sui::test_utils::create_one_time_witness;

public struct TestOracle has drop {}

const ADMIN: address = @0xA11CE;
const NOW_MS: u64 = 1_794_000_000_000;
const NOW_S: u64 = 1_794_000_000;
const PRICE: u64 = 200_000_000;
const R: u256 = 21888242871839275222246405745257275088548364400416034343698204186575808495617;

public struct World {
    book: StateBook,
    pool_l: Pool<TLOAN>,
    pool_c: Pool<TCOLL>,
    m: Market<TCOLL, TLOAN>,
    cfg_l: FeeConfig<TLOAN>,
    cfg_c: FeeConfig<TCOLL>,
}

public struct Args has drop {
    st_root: u256,
    st_null: u256,
    st_leaf: u256,
    root_l: u256,
    nulls_l: vector<u256>,
    leaves_l: vector<u256>,
    root_c: u256,
    nulls_c: vector<u256>,
    leaves_c: vector<u256>,
    delivery: vector<u256>,
    h1: u256,
    p_down: u64,
    p_up_spot: u64,
    p_up_ema: u64,
    now_s: u64,
    blobs: vector<vector<u8>>,
}

#[allow(unused_mut_ref)]
fun begin(): (Scenario, Clock) { begin_on!<TestOracle>(|_| object::id_from_address(@0xFEED)) }

/// A world whose market reads oracle `$W` at the feed `$feed` returns, made in the scenario before the market.
macro fun begin_on<$W>($feed: |&mut Scenario| -> ID): (Scenario, Clock) {
    let mut sc = ts::begin(ADMIN);
    let mut clock = clock::create_for_testing(sc.ctx());
    clock.set_for_testing(NOW_MS);
    fee_config::init_for_testing(sc.ctx());
    pool::init_for_testing(sc.ctx());
    market::init_for_testing(sc.ctx());
    state_book::init_for_testing(sc.ctx());
    sc.next_tx(ADMIN);
    let fee_cap = sc.take_from_sender<FeeAdminCap>();
    let pool_cap = sc.take_from_sender<PoolAdminCap>();
    let cfg_l_id = fee_config::create<TLOAN>(&fee_cap, 11, sc.ctx());
    let cfg_c_id = fee_config::create<TCOLL>(&fee_cap, 12, sc.ctx());
    sc.next_tx(ADMIN);
    let cfg_l = sc.take_shared_by_id<FeeConfig<TLOAN>>(cfg_l_id);
    let cfg_c = sc.take_shared_by_id<FeeConfig<TCOLL>>(cfg_c_id);
    pool::new_for_testing<TLOAN>(&pool_cap, &cfg_l, 0, 6, sc.ctx());
    pool::new_for_testing<TCOLL>(&pool_cap, &cfg_c, 0, 9, sc.ctx());
    ts::return_shared(cfg_l);
    ts::return_shared(cfg_c);
    sc.next_tx(ADMIN);
    let mut pool_l = sc.take_shared<Pool<TLOAN>>();
    let mut pool_c = sc.take_shared<Pool<TCOLL>>();
    pool::allow_room<TLOAN, LoanW4>(&pool_cap, &mut pool_l);
    pool::allow_room<TCOLL, LoanW4>(&pool_cap, &mut pool_c);
    let feed = $feed(&mut sc);
    new_market<$W>(&mut sc, object::id(&pool_c), object::id(&pool_l), feed);
    ts::return_shared(pool_l);
    ts::return_shared(pool_c);
    sc.return_to_sender(fee_cap);
    sc.return_to_sender(pool_cap);
    sc.next_tx(ADMIN);
    (sc, clock)
}

fun new_market<W>(sc: &mut Scenario, pool_c: ID, pool_l: ID, feed: ID) {
    let cap = sc.take_from_sender<MarketAdminCap>();
    let mut registry = sc.take_shared<Registry>();
    let (i1, c1) = coin_registry::new_currency_with_otw(
        create_one_time_witness<TCOLL>(), 8, b"TCOLL".to_string(), b"c".to_string(), b"".to_string(),
        b"".to_string(), sc.ctx(),
    );
    let (tcoll, m1) = coin_registry::finalize_unwrap_for_testing(i1, sc.ctx());
    let (i2, c2) = coin_registry::new_currency_with_otw(
        create_one_time_witness<TLOAN>(), 6, b"TLOAN".to_string(), b"l".to_string(), b"".to_string(),
        b"".to_string(), sc.ctx(),
    );
    let (tloan, m2) = coin_registry::finalize_unwrap_for_testing(i2, sc.ctx());
    market::create<TCOLL, TLOAN, W>(
        &cap, &mut registry, &tcoll, &tloan, feed, pool_c, pool_l, 7_000, 9_000, 500, 100, 50, sc.ctx(),
    );
    market::create<TLOAN, TCOLL, W>(
        &cap, &mut registry, &tloan, &tcoll, feed, pool_l, pool_c, 7_000, 9_000, 500, 100, 50, sc.ctx(),
    );
    destroy(tcoll);
    destroy(tloan);
    destroy(c1);
    destroy(m1);
    destroy(c2);
    destroy(m2);
    ts::return_shared(registry);
    sc.return_to_sender(cap);
}

fun take(sc: &Scenario): World {
    let m = sc.take_shared<Market<TCOLL, TLOAN>>();
    let pool_l = sc.take_shared_by_id<Pool<TLOAN>>(m.pool_l());
    let pool_c = sc.take_shared_by_id<Pool<TCOLL>>(m.pool_c());
    let cfg_l = sc.take_shared_by_id<FeeConfig<TLOAN>>(pool_l.fee_cfg_id());
    let cfg_c = sc.take_shared_by_id<FeeConfig<TCOLL>>(pool_c.fee_cfg_id());
    World { book: sc.take_shared(), pool_l, pool_c, m, cfg_l, cfg_c }
}

fun put(w: World) {
    let World { book, pool_l, pool_c, m, cfg_l, cfg_c } = w;
    ts::return_shared(book);
    ts::return_shared(pool_l);
    ts::return_shared(pool_c);
    ts::return_shared(m);
    ts::return_shared(cfg_l);
    ts::return_shared(cfg_c);
}

fun finish(sc: Scenario, clock: Clock) {
    clock.destroy_for_testing();
    sc.end();
}

fun reading(clock: &Clock): Reading {
    price::new(TestOracle {}, object::id_from_address(@0xFEED), false, PRICE, 0, NOW_S, false, PRICE, 0, NOW_S, true, 8, clock)
}

fun enc(fill: u8): vector<u8> { vector::tabulate!(128, |_| fill) }

fun blobs(fill: u8, leaf: u256): vector<vector<u8>> {
    vector[vector::tabulate!(1024, |_| fill), vector::tabulate!(384, |_| fill), outer::fixture_for_testing(leaf)]
}

/// A call numbered `n`: distinct nullifiers and leaves per `n`, current roots, live prices.
fun args(w: &World, n: u256): Args {
    let base = n * 100;
    Args {
        st_root: w.book.root(),
        st_null: base + 1,
        st_leaf: base + 2,
        root_l: w.pool_l.root(),
        nulls_l: vector[base + 3, base + 4],
        leaves_l: vector[base + 5, base + 6, base + 7, base + 8],
        root_c: w.pool_c.root(),
        nulls_c: vector[base + 9, base + 10],
        leaves_c: vector[base + 11, base + 12, base + 13, base + 14],
        delivery: vector::tabulate!(15, |i| base + 20 + (i as u256)),
        h1: base + 50,
        p_down: PRICE,
        p_up_spot: PRICE,
        p_up_ema: PRICE,
        now_s: NOW_S,
        blobs: blobs(n as u8, base + 2),
    }
}

fun run(w: &mut World, a: Args, clock: &Clock): vector<u8> {
    run_with(w, a, vector[enc(1), enc(2), enc(3), enc(4)], clock)
}

fun run_with(w: &mut World, a: Args, encs_c: vector<vector<u8>>, clock: &Clock): vector<u8> {
    let r = reading(clock);
    let encs = vector[enc(1), enc(2), enc(3), enc(4)];
    w.book.imt_hint_for_testing(a.st_null);
    action::act_unverified_for_testing(
        &mut w.book, &mut w.pool_l, &mut w.pool_c, &w.m, &r, &w.cfg_l, &w.cfg_c, b"proof", a.st_root, a.st_null,
        a.st_leaf, a.root_l, a.nulls_l, a.leaves_l, encs, a.root_c, a.nulls_c, a.leaves_c, encs_c, a.delivery,
        a.h1, a.p_down, a.p_up_spot, a.p_up_ema, a.now_s, a.blobs, clock,
    )
}

#[test]
fun one_call_writes_the_uniform_shape() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let a = args(&w, 1);
    let (st_root, delivery, h1) = (a.st_root, a.delivery, a.h1);
    let outer = bf::parse_encrypted_object(a.blobs[2]);
    let encs = vector[enc(1), enc(2), enc(3), enc(4)];
    let ext = digests::ext(&encs, &encs, &a.blobs);
    let publics = run(&mut w, a, &clock);

    assert_eq!(publics.length(), 8 * 32);
    let mut head = bcs::to_bytes(&101u256);
    head.append(bcs::to_bytes(&102u256));
    assert_eq!(vector::tabulate!(64, |i| publics[i]), head);
    assert_eq!(vector::tabulate!(32, |i| publics[6 * 32 + i]), bcs::to_bytes(&st_root));
    assert_eq!(vector::tabulate!(32, |i| publics[7 * 32 + i]), bcs::to_bytes(&0u256));

    assert_eq!(w.book.next_index(), 1);
    assert!(w.book.is_spent(101) && w.book.has_leaf(102));
    assert!(w.book.root() != st_root && w.book.is_known_root(st_root));
    let (stored, stored_h1, stored_outer, stored_ext) = w.book.record(102);
    assert_eq!(stored, delivery);
    assert_eq!(stored_h1, h1);
    assert!(stored_outer == outer && !w.book.is_faulted(102));
    assert_eq!(stored_ext, ext);
    assert_eq!(w.pool_l.next_index(), 4);
    assert_eq!(w.pool_c.next_index(), 4);
    assert!(w.pool_l.is_spent(103) && w.pool_l.is_spent(104) && w.pool_c.is_spent(109) && w.pool_c.is_spent(110));

    let events = event::events_by_type<Acted>();
    assert_eq!(events.length(), 1);
    let (st_null, st_leaf, index, pool_l, pool_c, d, eh1, b) = events[0].acted_parts();
    assert_eq!(st_null, 101);
    assert_eq!(st_leaf, 102);
    assert_eq!(index, 0);
    assert_eq!(pool_l, object::id(&w.pool_l));
    assert_eq!(pool_c, object::id(&w.pool_c));
    assert_eq!(d, delivery);
    assert_eq!(eh1, h1);
    assert_eq!(b.map!(|x| x.length()), action::blob_lens());
    put(w);
    finish(sc, clock);
}

#[test]
fun every_call_moves_the_same_counters() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    3u256.do!(|i| {
        let a = args(&w, i + 1);
        run(&mut w, a, &clock);
        assert_eq!(w.book.next_index(), (i as u64) + 1);
        assert_eq!(w.pool_l.next_index(), 4 * ((i as u64) + 1));
        assert_eq!(w.pool_c.next_index(), 4 * ((i as u64) + 1));
    });
    put(w);
    finish(sc, clock);
}

#[test]
fun ctx_digest_binds_what_move_reads() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let a = args(&w, 1);
    let encs = vector[enc(1), enc(2), enc(3), enc(4)];
    let want = want_ctx(&w, &encs, &a.blobs, a.h1, &clock);
    let publics = run(&mut w, a, &clock);
    assert_eq!(vector::tabulate!(32, |i| publics[5 * 32 + i]), bcs::to_bytes(&want));
    put(w);
    finish(sc, clock);
}

/// Section 3 ask 1 (enc binding): hCtx follows the note ciphertexts the pools store, so one byte changed in one of
/// them gives another hCtx and a proof made over the original does not verify.
#[test]
fun a_swapped_note_ciphertext_moves_ctx() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let a = args(&w, 1);
    let mut swapped = enc(4);
    *&mut swapped[127] = 5;
    let honest = want_ctx(&w, &vector[enc(1), enc(2), enc(3), enc(4)], &a.blobs, a.h1, &clock);
    let moved = want_ctx(&w, &vector[enc(1), enc(2), enc(3), swapped], &a.blobs, a.h1, &clock);
    let publics = run_with(&mut w, a, vector[enc(1), enc(2), enc(3), swapped], &clock);
    let got = vector::tabulate!(32, |i| publics[5 * 32 + i]);
    assert_eq!(got, bcs::to_bytes(&moved));
    assert!(got != bcs::to_bytes(&honest));
    put(w);
    finish(sc, clock);
}

/// `encs_c` beside pool L's fixed `enc(1..4)`, as `run_with` passes them.
fun want_ctx(w: &World, encs_c: &vector<vector<u8>>, blobs: &vector<vector<u8>>, h1: u256, clock: &Clock): u256 {
    let r = reading(clock);
    let h_dir = one_dir(w, digests::prices(PRICE, PRICE, PRICE, &floor::floors(&r), 8));
    one_ctx(h_dir, NOW_S, digests::ext(&vector[enc(1), enc(2), enc(3), enc(4)], encs_c, blobs), h1, clock)
}

/// `hDir` of the world's one market under the price digest `h_px`.
fun one_dir(w: &World, h_px: u256): u256 {
    let venue = digests::venue(object::id(&w.m), object::id(&w.pool_l), object::id(&w.pool_c));
    digests::dir(venue, h_px, action::market_cfg(&w.m, &w.cfg_l, &w.cfg_c), w.m.ltv_limit())
}

/// A one-market `hCtx`: 0 as hDirAB, the market's direction as hDirBA, slot 0, the empty fault root.
fun one_ctx(h_dir: u256, now_s: u64, ext: u256, h1: u256, clock: &Clock): u256 {
    let (kx, ky) = keeper_key::test_point();
    digests::ctx2(0, h_dir, now_s, action::grid_start_s(clock), ext, 0, kx, ky, h1, state_book::no_fault_root())
}

/// 2026-12-05-B §3.2 condition 2: the circuit ranges hb_gap_s to 32 bits, so Move never folds a wider one.
#[test]
fun hb_gap_fits_the_circuit_range() {
    floor::gaps_for_testing().do!(|g| assert_eq!(floor::gap_in_range_for_testing(g), g));
    let (sc, clock) = begin();
    let w = take(&sc);
    assert!(floor::hb_gap_s(&w.m) < 1 << 32);
    put(w);
    finish(sc, clock);
}

#[test, expected_failure(abort_code = 47_021, location = essey_v4::floor)]
fun hb_gap_of_two_to_the_32_aborts() {
    floor::gap_in_range_for_testing(1 << 32);
}

/// Also the pass's positive path: a pass over this call's `st_null` gets past `consume_pass` and the keeper point to
/// the proof check, which refuses a proof made for the test keeper point.
#[test, expected_failure(abort_code = 47_058, location = essey_v4::action)]
fun published_entry_reaches_the_proof_check() {
    published_with!(|st_null| pass_over(st_null, action::pass_room(st_null), membership::role_member(), 0));
}

#[test, expected_failure(abort_code = 41_105, location = essey_v4_membership::membership)]
fun pass_for_another_call_aborts() {
    published_with!(|st_null| pass_over(st_null + 1, action::pass_room(st_null + 1), membership::role_member(), 0));
}

#[test, expected_failure(abort_code = 47_057, location = essey_v4::action)]
fun pass_in_another_room_aborts() {
    published_with!(|st_null| pass_over(st_null, object::id_from_address(@0xB00C), membership::role_member(), 0));
}

#[test, expected_failure(abort_code = 41_108, location = essey_v4_membership::membership)]
fun keeper_pass_aborts() {
    published_with!(|st_null| pass_over(st_null, action::pass_room(st_null), membership::role_keeper(), 0));
}

/// A non-zero nonce would let one member show a fresh tag per proof of the same call.
#[test, expected_failure(abort_code = 41_107, location = essey_v4_membership::membership)]
fun pass_with_a_nonce_aborts() {
    published_with!(|st_null| pass_over(st_null, action::pass_room(st_null), membership::role_member(), 1));
}

#[test, expected_failure(abort_code = 41_105, location = essey_v4_membership::membership)]
fun sender_pass_aborts() {
    published_with!(|st_null| {
        let room = action::pass_room(st_null);
        membership::mint_for_testing(7, room, membership::domain_sender(), membership::role_member(), option::none(), 0)
    });
}

fun pass_over(n0: u256, room: ID, role: u8, nonce: u256): Membership {
    membership::mint_for_testing(7, room, membership::domain_spend(), role, option::some(n0), nonce)
}

macro fun published_with($pass: |u256| -> Membership) {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let a = args(&w, 1);
    let pass = $pass(a.st_null);
    run_published(&mut w, a, pass, &clock);
    put(w);
    finish(sc, clock);
}

fun run_published(w: &mut World, a: Args, pass: Membership, clock: &Clock) {
    let r = reading(clock);
    let encs = vector[enc(1), enc(2), enc(3), enc(4)];
    w.book.imt_hint_for_testing(a.st_null);
    action::act(
        &mut w.book, &mut w.pool_l, &mut w.pool_c, &w.m, &r, &w.cfg_l, &w.cfg_c, pass, b"proof", a.st_root,
        a.st_null, a.st_leaf, a.root_l, a.nulls_l, a.leaves_l, encs, a.root_c, a.nulls_c, a.leaves_c, encs,
        a.delivery, a.h1, a.p_down, a.p_up_spot, a.p_up_ema, a.now_s, a.blobs, clock,
    );
}

#[test]
fun an_action_inserts_its_nullifier_into_the_spent_imt() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let empty = w.book.imt_root();
    let first = args(&w, 1);
    run(&mut w, first, &clock);
    let after = w.book.imt_root();
    let (v0, n0, nv0) = w.book.imt_leaf(0);
    let (v1, n1, nv1) = w.book.imt_leaf(1);
    assert!(v0 == 0 && n0 == 1 && nv0 == 101 && v1 == 101 && n1 == 0 && nv1 == 0);
    assert!(after != empty && w.book.is_known_imt_root(after) && w.book.is_known_imt_root(empty));
    let second = args(&w, 2);
    run(&mut w, second, &clock);
    assert!(w.book.imt_size() == 3 && w.book.is_known_imt_root(after));
    put(w);
    finish(sc, clock);
}

#[test, expected_failure(abort_code = 47_017, location = essey_v4::state_book)]
fun an_action_without_an_imt_hint_aborts() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let a = args(&w, 1);
    run_unhinted(&mut w, a, &clock);
    put(w);
    finish(sc, clock);
}

#[test, expected_failure(abort_code = 47_016, location = essey_v4::spent_imt)]
fun an_imt_hint_whose_gap_misses_the_nullifier_aborts() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let first = args(&w, 1);
    run(&mut w, first, &clock);
    let a = args(&w, 2);
    w.book.imt_hint(0);
    run_unhinted(&mut w, a, &clock);
    put(w);
    finish(sc, clock);
}

fun run_unhinted(w: &mut World, a: Args, clock: &Clock) {
    let (r, encs) = (reading(clock), vector[enc(1), enc(2), enc(3), enc(4)]);
    action::act_unverified_for_testing(
        &mut w.book, &mut w.pool_l, &mut w.pool_c, &w.m, &r, &w.cfg_l, &w.cfg_c, b"proof", a.st_root, a.st_null,
        a.st_leaf, a.root_l, a.nulls_l, a.leaves_l, encs, a.root_c, a.nulls_c, a.leaves_c, encs, a.delivery, a.h1,
        a.p_down, a.p_up_spot, a.p_up_ema, a.now_s, a.blobs, clock,
    );
}

#[test, expected_failure(abort_code = 47_011, location = essey_v4::state_book)]
fun spent_state_nullifier_aborts() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let first = args(&w, 1);
    run(&mut w, first, &clock);
    let mut again = args(&w, 2);
    again.st_null = 101;
    run(&mut w, again, &clock);
    put(w);
    finish(sc, clock);
}

#[test, expected_failure(abort_code = 47_012, location = essey_v4::state_book)]
fun repeated_leaf_aborts() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let first = args(&w, 1);
    run(&mut w, first, &clock);
    let mut again = args(&w, 2);
    again.st_leaf = 102;
    again.blobs = blobs(2, 102);
    run(&mut w, again, &clock);
    put(w);
    finish(sc, clock);
}

#[test, expected_failure(abort_code = 47_010, location = essey_v4::state_book)]
fun unknown_state_root_aborts() {
    run_once!(|a| a.st_root = 77);
}

#[test, expected_failure(abort_code = 47_053, location = essey_v4::action)]
fun now_off_the_grid_aborts() {
    run_once!(|a| a.now_s = NOW_S - 1);
}

#[test, expected_failure(abort_code = 47_054, location = essey_v4::action)]
fun now_ahead_of_the_clock_aborts() {
    run_once!(|a| a.now_s = NOW_S + 15);
}

#[test, expected_failure(abort_code = 47_054, location = essey_v4::action)]
fun stale_now_aborts() {
    run_once!(|a| a.now_s = NOW_S - 135);
}

#[test]
fun now_at_the_window_edge_passes() {
    run_once!(|a| a.now_s = NOW_S - 120);
}

#[test, expected_failure(abort_code = 47_055, location = essey_v4::action)]
fun down_price_above_live_aborts() {
    run_once!(|a| a.p_down = PRICE + 1);
}

#[test, expected_failure(abort_code = 47_055, location = essey_v4::action)]
fun up_spot_below_live_aborts() {
    run_once!(|a| a.p_up_spot = PRICE - 1);
}

#[test, expected_failure(abort_code = 47_055, location = essey_v4::action)]
fun up_ema_over_the_slack_aborts() {
    run_once!(|a| a.p_up_ema = PRICE + PRICE / 200 + 1);
}

#[test, expected_failure(abort_code = 47_056, location = essey_v4::action)]
fun short_blob_aborts() {
    run_once!(|a| {
        a.blobs[2].pop_back();
    });
}

#[test, expected_failure(abort_code = 47_056, location = essey_v4::action)]
fun missing_blob_aborts() {
    run_once!(|a| {
        a.blobs.pop_back();
    });
}

#[test, expected_failure(abort_code = 47_052, location = essey_v4::action)]
fun state_leaf_outside_the_field_aborts() {
    run_once!(|a| a.st_leaf = R);
}

#[test, expected_failure(abort_code = 47_052, location = essey_v4::action)]
fun delivery_row_outside_the_field_aborts() {
    run_once!(|a| *&mut a.delivery[9] = R);
}

#[test, expected_failure(abort_code = 47_052, location = essey_v4::action)]
fun h1_outside_the_field_aborts() {
    run_once!(|a| a.h1 = R);
}

#[test, expected_failure(abort_code = 47_060, location = essey_v4::outer)]
fun outer_layer_for_another_leaf_aborts() {
    run_once!(|a| *&mut a.blobs[2] = outer::fixture_for_testing(a.st_leaf + 1));
}

#[test, expected_failure(abort_code = 47_061, location = essey_v4::outer)]
fun fault_with_one_key_aborts() {
    fault_once(vector[0]);
}

/// The real path: keys that are not the pinned servers' derivations for this leaf's key id do not verify.
#[test, expected_failure(abort_code = 5, location = seal::bf_hmac_encryption)]
fun fault_with_underived_keys_aborts() {
    fault_once(vector[0, 1]);
}

/// P3.2b: a v1 leaf keeps v1's three slots after `seal_set_v2`; slot 3 is v2's only.
#[test, expected_failure(abort_code = 47_061, location = essey_v4::outer)]
fun fault_on_a_v1_leaf_with_a_v2_slot_aborts() {
    fault_once(vector[0, 1, 3]);
}

/// P3.2b: a v2 leaf is held to v2's threshold of 3, where v1's 2 would have reached the key check.
#[test, expected_failure(abort_code = 47_061, location = essey_v4::outer)]
fun fault_on_a_v2_leaf_with_two_keys_aborts() {
    fault_v2_once(vector[0, 1]);
}

/// P3.2b: all five v2 slots pass the count and reach Seal's key check, the real path for a v2 leaf.
#[test, expected_failure(abort_code = 5, location = seal::bf_hmac_encryption)]
fun fault_on_a_v2_leaf_with_underived_keys_aborts() {
    fault_v2_once(vector[4, 0, 3, 1, 2]);
}

/// P3.2b: an action writes a v2 outer layer, 1680 bytes, and the book keeps it as the leaf's.
#[test]
fun a_v2_outer_layer_is_written_and_kept() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let mut a = args(&w, 1);
    *&mut a.blobs[2] = outer::fixture_v2_for_testing(a.st_leaf);
    assert_eq!(a.blobs[2].length(), 1680);
    let outer = bf::parse_encrypted_object(a.blobs[2]);
    run(&mut w, a, &clock);
    let (_, _, stored_outer, _) = w.book.record(102);
    assert!(stored_outer == outer);
    put(w);
    finish(sc, clock);
}

/// P3.2b: the v2 length is the outer slot's alone.
#[test, expected_failure(abort_code = 47_056, location = essey_v4::action)]
fun a_memo_of_the_v2_outer_length_aborts() {
    run_once!(|a| *&mut a.blobs[1] = vector::tabulate!(1680, |_| 7u8));
}

#[test, expected_failure(abort_code = 47_056, location = essey_v4::action)]
fun a_request_of_the_v2_outer_length_aborts() {
    run_once!(|a| *&mut a.blobs[0] = vector::tabulate!(1680, |_| 7u8));
}

fun fault_once(key_indices: vector<u64>) { fault_with(key_indices, false) }

fun fault_v2_once(key_indices: vector<u64>) { fault_with(key_indices, true) }

fun fault_with(key_indices: vector<u64>, v2: bool) {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let mut a = args(&w, 1);
    let leaf = a.st_leaf;
    if (v2) *&mut a.blobs[2] = outer::fixture_v2_for_testing(leaf);
    run(&mut w, a, &clock);
    let g1 = *sui::group_ops::bytes(&sui::bls12381::g1_generator());
    outer::prove_fault(&mut w.book, leaf, key_indices, key_indices.map_ref!(|_| g1));
    put(w);
    finish(sc, clock);
}

#[test, expected_failure(abort_code = 47_030, location = essey_v4::digests)]
fun short_delivery_aborts() {
    run_once!(|a| {
        a.delivery.pop_back();
    });
}

#[test, expected_failure(abort_code = 47_030, location = essey_v4::digests)]
fun three_pool_leaves_abort() {
    run_once!(|a| {
        a.leaves_c.pop_back();
    });
}

#[test, expected_failure(abort_code = 47_050, location = essey_v4::action)]
fun pool_of_another_market_aborts() {
    let (mut sc, clock) = begin();
    let pool_cap = sc.take_from_sender<PoolAdminCap>();
    let mut w = take(&sc);
    pool::new_for_testing<TLOAN>(&pool_cap, &w.cfg_l, 0, 6, sc.ctx());
    sc.return_to_sender(pool_cap);
    let (book, m) = (object::id(&w.book), object::id(&w.m));
    let pools = vector[object::id(&w.pool_l), object::id(&w.pool_c)];
    let known = vector[book, m, pools[0], pools[1], object::id(&w.cfg_l), object::id(&w.cfg_c)];
    let a = args(&w, 1);
    put(w);
    let fresh = sc.next_tx(ADMIN).shared().filter!(|id| !known.contains(id));
    assert_eq!(fresh.length(), 1);
    let other = fresh[0];
    let m = sc.take_shared_by_id<Market<TCOLL, TLOAN>>(m);
    let pool_c = sc.take_shared_by_id<Pool<TCOLL>>(m.pool_c());
    let pool_l = sc.take_shared_by_id<Pool<TLOAN>>(other);
    let cfg_l = sc.take_shared_by_id<FeeConfig<TLOAN>>(pool_l.fee_cfg_id());
    let cfg_c = sc.take_shared_by_id<FeeConfig<TCOLL>>(pool_c.fee_cfg_id());
    let mut w = World { book: sc.take_shared_by_id(book), pool_l, pool_c, m, cfg_l, cfg_c };
    run(&mut w, a, &clock);
    put(w);
    finish(sc, clock);
}

#[test, expected_failure(abort_code = 47_051, location = essey_v4::action)]
fun another_fee_config_aborts() {
    let (mut sc, clock) = begin();
    let fee_cap = sc.take_from_sender<FeeAdminCap>();
    let other = fee_config::create<TLOAN>(&fee_cap, 13, sc.ctx());
    sc.return_to_sender(fee_cap);
    sc.next_tx(ADMIN);
    let mut w = take(&sc);
    let a = args(&w, 1);
    let World { book, pool_l, pool_c, m, cfg_l, cfg_c } = w;
    ts::return_shared(cfg_l);
    w = World { book, pool_l, pool_c, m, cfg_l: sc.take_shared_by_id(other), cfg_c };
    run(&mut w, a, &clock);
    put(w);
    finish(sc, clock);
}

macro fun run_once($mutate: |&mut Args|) {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let mut a = args(&w, 1);
    $mutate(&mut a);
    run(&mut w, a, &clock);
    put(w);
    finish(sc, clock);
}

/// B4 (2026-12-06): every call, an OPEN among them, needs V3's new-business room in the collateral pool.
#[test, expected_failure(abort_code = 41_007, location = essey_v4_pool::pool)]
fun an_action_into_the_heartbeat_reserve_aborts() {
    run_with_free_leaves(pool::heartbeat_reserve());
}

#[test]
fun an_action_with_room_for_its_leaves_and_the_reserve_passes() {
    run_with_free_leaves(pool::heartbeat_reserve() + 4);
}

fun run_with_free_leaves(free: u64) {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    pool::set_next_index_for_testing(&mut w.pool_c, pool::cap_leaves() - free);
    let a = args(&w, 1);
    run(&mut w, a, &clock);
    put(w);
    finish(sc, clock);
}

// M1 (2026-12-06 §2): the unpriced lane. Move never sees the action; which actions a zero price carries is the
// circuit's (`loan_action.circom` `needsPrice`) and the model's (circuits/v4/test/loan-action-ref.test.mjs). A repay
// and a top-up reach Move as the same call, so each test below stands for both.

/// `poseidon(DOM_V4PX, 0, 0, 0, 0, 0, 0, 0)` from circuits/v4/loan_action/ref.mjs: the lane's price digest.
const ZERO_PX: u256 = 13746699849074428578986041130887160617753476980246371052554123481408514480053;
const WIDE_CONF: u64 = PRICE / 100 + 1;
const EDGE_CONF: u64 = PRICE / 100;

#[test]
fun the_lane_folds_the_models_zero_price() {
    assert_eq!(digests::prices(0, 0, 0, &vector[0, 0, 0], 0), ZERO_PX);
}

fun begin_standin(conf: u64, publish_s: u64): (Scenario, Clock) { begin_standin_at(conf, 8, publish_s) }

fun begin_standin_at(conf: u64, expo: u64, publish_s: u64): (Scenario, Clock) {
    begin_on!<StandinOracle>(|sc| {
        let cap = standin::create(b"essey-v4-test", PRICE, conf, expo, publish_s, sc.ctx());
        let feed = cap.feed();
        transfer::public_transfer(cap, ADMIN);
        feed
    })
}

fun pyth_quote(conf: u64, publish_s: u64): pyth_price::Price {
    pyth_price::new(i64::new(PRICE, false), conf, i64::new(8, true), publish_s)
}

macro fun begin_pyth<$W>($spot: pyth_price::Price, $ema: pyth_price::Price): (Scenario, Clock) {
    let (spot, ema) = ($spot, $ema);
    begin_on!<$W>(|sc| {
        let id = price_identifier::from_byte_vec(vector::tabulate!(32, |i| i as u8));
        let info = price_info::new_price_info(NOW_S, NOW_S, price_feed::new(id, spot, ema));
        let obj = price_info::new_price_info_object_for_test(info, sc.ctx());
        let feed = object::id(&obj);
        transfer::public_share_object(obj);
        feed
    })
}

fun unpriced_standin(w: &mut World, price: &StandinPrice, a: Args, clock: &Clock): vector<u8> {
    let encs = vector[enc(1), enc(2), enc(3), enc(4)];
    w.book.imt_hint_for_testing(a.st_null);
    action::act_unpriced_standin_unverified_for_testing(
        &mut w.book, &mut w.pool_l, &mut w.pool_c, &w.m, price, &w.cfg_l, &w.cfg_c, b"proof", a.st_root, a.st_null,
        a.st_leaf, a.root_l, a.nulls_l, a.leaves_l, encs, a.root_c, a.nulls_c, a.leaves_c,
        vector[enc(1), enc(2), enc(3), enc(4)], a.delivery, a.h1, a.now_s, a.blobs, clock,
    )
}

fun unpriced_pyth(w: &mut World, price: &PriceInfoObject, a: Args, clock: &Clock): vector<u8> {
    let encs = vector[enc(1), enc(2), enc(3), enc(4)];
    w.book.imt_hint_for_testing(a.st_null);
    action::act_unpriced_unverified_for_testing(
        &mut w.book, &mut w.pool_l, &mut w.pool_c, &w.m, price, &w.cfg_l, &w.cfg_c, b"proof", a.st_root, a.st_null,
        a.st_leaf, a.root_l, a.nulls_l, a.leaves_l, encs, a.root_c, a.nulls_c, a.leaves_c,
        vector[enc(1), enc(2), enc(3), enc(4)], a.delivery, a.h1, a.now_s, a.blobs, clock,
    )
}

/// The call lands with the uniform writes, and its `hCtx` is the priced one's with the zero price digest.
fun assert_landed(w: &World, a: &Args, publics: vector<u8>, clock: &Clock) {
    assert_eq!(w.book.next_index(), 1);
    assert_eq!(w.pool_l.next_index(), 4);
    let encs = vector[enc(1), enc(2), enc(3), enc(4)];
    let h_ctx = one_ctx(one_dir(w, ZERO_PX), a.now_s, digests::ext(&encs, &encs, &a.blobs), a.h1, clock);
    assert_eq!(publics, digests::public_inputs_bytes(vector[
        a.st_null,
        a.st_leaf,
        digests::pool_rows(domains::dom_v4l(), a.root_l, &a.nulls_l, &a.leaves_l),
        digests::pool_rows(domains::dom_v4c(), a.root_c, &a.nulls_c, &a.leaves_c),
        digests::delivery(&a.delivery),
        h_ctx,
        a.st_root,
        0,
    ]));
}

macro fun standin_case($conf: u64, $publish_s: u64, $free: u64) {
    let (sc, clock) = begin_standin($conf, $publish_s);
    let mut w = take(&sc);
    let price = sc.take_shared<StandinPrice>();
    pool::set_next_index_for_testing(&mut w.pool_c, pool::cap_leaves() - $free);
    let (a, want) = (args(&w, 1), args(&w, 1));
    let publics = unpriced_standin(&mut w, &price, a, &clock);
    assert_landed(&w, &want, publics, &clock);
    ts::return_shared(price);
    put(w);
    finish(sc, clock);
}

macro fun pyth_case<$W>($spot: pyth_price::Price, $ema: pyth_price::Price, $free: u64) {
    let (sc, clock) = begin_pyth!<$W>($spot, $ema);
    let mut w = take(&sc);
    let price = sc.take_shared<PriceInfoObject>();
    pool::set_next_index_for_testing(&mut w.pool_c, pool::cap_leaves() - $free);
    let (a, want) = (args(&w, 1), args(&w, 1));
    let publics = unpriced_pyth(&mut w, &price, a, &clock);
    assert_landed(&w, &want, publics, &clock);
    ts::return_shared(price);
    put(w);
    finish(sc, clock);
}

const ROOMY: u64 = 1 << 10;

#[test]
fun unpriced_repay_lands_when_the_standin_is_301_s_old() { standin_case!(0, NOW_S - 301, ROOMY) }

#[test]
fun unpriced_topup_lands_when_the_standin_is_301_s_ahead() { standin_case!(0, NOW_S + 301, ROOMY) }

#[test]
fun unpriced_repay_lands_when_the_standin_is_1_01_pct_wide() { standin_case!(WIDE_CONF, NOW_S, ROOMY) }

#[test]
fun unpriced_repay_lands_when_pyth_spot_is_301_s_old() {
    pyth_case!<PythOracle>(pyth_quote(0, NOW_S - 301), pyth_quote(0, NOW_S), ROOMY)
}

#[test]
fun unpriced_topup_lands_when_pyth_ema_is_301_s_old() {
    pyth_case!<PythOracle>(pyth_quote(0, NOW_S), pyth_quote(0, NOW_S - 301), ROOMY)
}

#[test]
fun unpriced_repay_lands_when_pyth_spot_is_1_01_pct_wide() {
    pyth_case!<PythOracle>(pyth_quote(WIDE_CONF, NOW_S), pyth_quote(0, NOW_S), ROOMY)
}

#[test]
fun unpriced_topup_lands_when_pyth_ema_is_1_01_pct_wide() {
    pyth_case!<PythOracle>(pyth_quote(0, NOW_S), pyth_quote(WIDE_CONF, NOW_S), ROOMY)
}

#[test]
fun unpriced_repay_lands_on_an_inverse_market_when_pyth_is_301_s_old() {
    pyth_case!<PythOracleInverse>(pyth_quote(0, NOW_S - 301), pyth_quote(0, NOW_S - 301), ROOMY)
}

/// (b), B4: a fresh feed, and fewer than 64 free leaves in the collateral pool. A priced call aborts here
/// (`an_action_into_the_heartbeat_reserve_aborts`); the lane inserts as an exit.
#[test]
fun an_unpriced_exit_lands_inside_the_reserve() { standin_case!(0, NOW_S, pool::heartbeat_reserve() - 1) }

#[test]
fun an_unpriced_exit_fills_the_last_leaves() { standin_case!(0, NOW_S, 4) }

#[test]
fun an_unpriced_exit_lands_on_pyth_inside_the_reserve() {
    pyth_case!<PythOracle>(pyth_quote(0, NOW_S), pyth_quote(0, NOW_S), pool::heartbeat_reserve() + 3)
}

/// The exit room still binds inside the lane: no leaves left, no call.
#[test, expected_failure(abort_code = 41_007, location = essey_v4_pool::pool)]
fun an_unpriced_call_into_a_full_pool_aborts() { standin_case!(0, NOW_S, 3) }

#[test, expected_failure(abort_code = 47_081, location = essey_v4::unpriced)]
fun the_lane_is_closed_while_the_standin_is_fresh_and_the_pool_roomy() { standin_case!(0, NOW_S, ROOMY) }

#[test, expected_failure(abort_code = 47_081, location = essey_v4::unpriced)]
fun the_lane_is_closed_at_exactly_300_s_and_1_pct() { standin_case!(EDGE_CONF, NOW_S - 300, ROOMY) }

#[test, expected_failure(abort_code = 47_081, location = essey_v4::unpriced)]
fun the_lane_is_closed_with_exactly_room_for_new_business() {
    standin_case!(0, NOW_S, pool::heartbeat_reserve() + 4)
}

#[test, expected_failure(abort_code = 47_081, location = essey_v4::unpriced)]
fun the_lane_is_closed_while_pyth_is_fresh_and_the_pool_roomy() {
    pyth_case!<PythOracle>(pyth_quote(EDGE_CONF, NOW_S - 300), pyth_quote(EDGE_CONF, NOW_S + 300), ROOMY)
}

#[test, expected_failure(abort_code = 47_081, location = essey_v4::unpriced)]
fun the_inverse_lane_is_closed_while_pyth_is_fresh() {
    pyth_case!<PythOracleInverse>(pyth_quote(0, NOW_S), pyth_quote(0, NOW_S), ROOMY)
}

/// A stale stand-in the market is not bound to opens nothing.
#[test, expected_failure(abort_code = 47_080, location = essey_v4::unpriced)]
fun a_stale_feed_of_another_market_aborts() {
    let (mut sc, clock) = begin_standin(0, NOW_S);
    let cap = standin::create(b"essey-v4-other", PRICE, 0, 8, NOW_S - 301, sc.ctx());
    sc.next_tx(ADMIN);
    let mut w = take(&sc);
    let other = sc.take_shared_by_id<StandinPrice>(cap.feed());
    let a = args(&w, 1);
    unpriced_standin(&mut w, &other, a, &clock);
    destroy(cap);
    ts::return_shared(other);
    put(w);
    finish(sc, clock);
}

/// The Pyth door on a stand-in market: the oracle type is checked, not only the object id.
#[test, expected_failure(abort_code = 47_080, location = essey_v4::unpriced)]
fun the_pyth_door_on_a_standin_market_aborts() {
    let (sc, clock) = begin_on!<StandinOracle>(|sc| {
        let id = price_identifier::from_byte_vec(vector::tabulate!(32, |i| i as u8));
        let quote = pyth_quote(0, NOW_S - 301);
        let info = price_info::new_price_info(NOW_S, NOW_S, price_feed::new(id, quote, quote));
        let obj = price_info::new_price_info_object_for_test(info, sc.ctx());
        let feed = object::id(&obj);
        transfer::public_share_object(obj);
        feed
    });
    let mut w = take(&sc);
    let price = sc.take_shared<PriceInfoObject>();
    let a = args(&w, 1);
    unpriced_pyth(&mut w, &price, a, &clock);
    ts::return_shared(price);
    put(w);
    finish(sc, clock);
}

/// The stand-in door on a market of another oracle bound to that very stand-in object: the oracle type is checked.
#[test, expected_failure(abort_code = 47_080, location = essey_v4::unpriced)]
fun the_standin_door_on_a_market_of_another_oracle_aborts() {
    let (sc, clock) = begin_on!<PythOracle>(|sc| {
        let cap = standin::create(b"essey-v4-test", PRICE, 0, 8, NOW_S - 301, sc.ctx());
        let feed = cap.feed();
        transfer::public_transfer(cap, ADMIN);
        feed
    });
    let mut w = take(&sc);
    let price = sc.take_shared<StandinPrice>();
    let a = args(&w, 1);
    unpriced_standin(&mut w, &price, a, &clock);
    ts::return_shared(price);
    put(w);
    finish(sc, clock);
}

// M1-cap: a full tree is rolled (`state_book::roll`, V3's DOS-01), and every leaf it holds stays spendable.
const TREE_CAP: u64 = 1 << 20;

/// Call 1 wrote leaf 102 into the last slot of tree 0.
fun filled(): (Scenario, Clock, World) {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    w.book.set_next_index_for_testing(TREE_CAP - 1);
    let a = args(&w, 1);
    run(&mut w, a, &clock);
    assert_eq!(w.book.next_index(), TREE_CAP);
    (sc, clock, w)
}

fun put_all(sc: Scenario, clock: Clock, w: World) {
    put(w);
    finish(sc, clock);
}

#[test, expected_failure(abort_code = 47_001, location = essey_v4::state_tree)]
fun a_full_tree_refuses_every_action_before_the_roll() {
    let (sc, clock, mut w) = filled();
    let a = args(&w, 2);
    run(&mut w, a, &clock);
    put_all(sc, clock, w);
}

#[test, expected_failure(abort_code = 47_014, location = essey_v4::state_book)]
fun roll_is_refused_while_one_leaf_is_free() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    w.book.set_next_index_for_testing(TREE_CAP - 1);
    w.book.roll();
    put_all(sc, clock, w);
}

#[test]
fun after_the_roll_an_action_lands_in_the_next_tree() {
    let (sc, clock, mut w) = filled();
    let final_root = w.book.root();
    w.book.roll();
    let rolled = event::events_by_type<state_book::TreeRolled>();
    assert_eq!(rolled.length(), 1);
    let (tree, root) = rolled[0].rolled_parts();
    assert!(tree == 0 && root == final_root);
    assert!(w.book.tree_no() == 1 && w.book.next_index() == 0 && w.book.root() != final_root);
    let a = args(&w, 2);
    run(&mut w, a, &clock);
    assert_eq!(w.book.next_index(), 1);
    let acted = event::events_by_type<Acted>();
    let (_, _, first, _, _, _, _, _) = acted[0].acted_parts();
    let (_, _, second, _, _, _, _, _) = acted[1].acted_parts();
    assert!(first == TREE_CAP - 1 && second == 1 << 32);
    put_all(sc, clock, w);
}

#[test]
fun a_leaf_of_the_rolled_tree_spends_against_its_final_root() {
    let (sc, clock, mut w) = filled();
    let final_root = w.book.root();
    w.book.roll();
    let mut a = args(&w, 2);
    a.st_root = final_root;
    run(&mut w, a, &clock);
    assert!(w.book.is_spent(201) && w.book.has_leaf(202));
    put_all(sc, clock, w);
}

#[test, expected_failure(abort_code = 47_010, location = essey_v4::state_book)]
fun a_root_never_kept_is_refused_after_the_roll() {
    let (sc, clock, mut w) = filled();
    w.book.roll();
    let mut a = args(&w, 2);
    a.st_root = 77;
    run(&mut w, a, &clock);
    put_all(sc, clock, w);
}

#[test, expected_failure(abort_code = 47_011, location = essey_v4::state_book)]
fun a_nullifier_spent_before_the_roll_stays_spent() {
    let (sc, clock, mut w) = filled();
    w.book.roll();
    let mut a = args(&w, 2);
    a.st_null = 101;
    run(&mut w, a, &clock);
    put_all(sc, clock, w);
}

/// One leaf, one record and one nullifier across every tree: the circuit's `stNull` folds the leaf, not its tree.
#[test, expected_failure(abort_code = 47_012, location = essey_v4::state_book)]
fun a_leaf_written_before_the_roll_is_not_written_again() {
    let (sc, clock, mut w) = filled();
    w.book.roll();
    let mut a = args(&w, 2);
    a.st_leaf = 102;
    a.blobs = blobs(2, 102);
    run(&mut w, a, &clock);
    put_all(sc, clock, w);
}

/// P2.1: FAULT is an ordinary `act_pair` action under the rolled tree's final root; it writes its own pad leaf.
#[test]
fun a_leaf_faulted_before_the_roll_faults_through_act_pair_after_it() {
    let (sc, clock, mut w) = filled();
    let m_ba = sc.take_shared<Market<TLOAN, TCOLL>>();
    let final_root = w.book.root();
    outer::fault_plain_for_testing(&mut w.book, 102, option::none());
    w.book.roll();
    let mut a = args(&w, 2);
    a.st_root = final_root;
    let (r, fault_root) = (reading(&clock), w.book.fault_root());
    run_pair(&mut w, &m_ba, a, &r, fault_root, &clock);
    assert!(w.book.is_spent(201) && w.book.has_leaf(202) && w.book.is_faulted(102));
    ts::return_shared(m_ba);
    put_all(sc, clock, w);
}

/// P2.1: the old entry keeps its signature and only aborts.
#[test, expected_failure(abort_code = 47_059, location = essey_v4::action)]
fun fault_liquidate_aborts_47059() {
    let (sc, clock, mut w) = filled();
    outer::fault_plain_for_testing(&mut w.book, 102, option::none());
    let a = args(&w, 2);
    fault_liquidate(&mut w, a, &clock);
    put_all(sc, clock, w);
}

fun fault_liquidate(w: &mut World, a: Args, clock: &Clock) {
    let (r, encs) = (reading(clock), vector[enc(1), enc(2), enc(3), enc(4)]);
    action::fault_liquidate(
        &mut w.book, &mut w.pool_l, &mut w.pool_c, &w.m, &r, &w.cfg_l, &w.cfg_c, b"proof", a.st_root, a.st_null, 102,
        a.root_l, a.nulls_l, a.leaves_l, encs, a.root_c, a.nulls_c, a.leaves_c, encs, a.delivery, a.h1, a.p_down,
        a.p_up_spot, a.p_up_ema, a.now_s, a.blobs, clock,
    );
}

/// P2.1: `mark_faulted` appends each marked leaf to the fault tree in marking order; the ring keeps older roots.
#[test]
fun mark_faulted_appends_to_the_fault_tree() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let a = args(&w, 1);
    run(&mut w, a, &clock);
    let a = args(&w, 2);
    run(&mut w, a, &clock);
    let empty = w.book.fault_root();
    let mut tree = state_tree::new();
    assert_eq!(empty, tree.root());
    outer::fault_plain_for_testing(&mut w.book, 202, option::none());
    tree.append(202);
    let first = tree.root();
    assert_eq!(w.book.fault_root(), first);
    outer::fault_plain_for_testing(&mut w.book, 102, option::none());
    tree.append(102);
    assert_eq!(w.book.fault_root(), tree.root());
    assert!(w.book.is_known_fault_root(empty) && w.book.is_known_fault_root(first));
    assert!(!w.book.is_known_fault_root(0) && !w.book.is_known_fault_root(w.book.root()));
    destroy(tree);
    put_all(sc, clock, w);
}

/// Review r1 F-1: a one-market call folds the empty fault root whatever was marked, so `prove_fault` stales none of
/// its proofs (and no FAULT lands there).
#[test]
fun a_one_market_hctx_ignores_every_mark() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let a = args(&w, 1);
    run(&mut w, a, &clock);
    let before = w.book.fault_root();
    outer::fault_plain_for_testing(&mut w.book, 102, option::none());
    assert!(w.book.fault_root() != before);
    let a = args(&w, 2);
    let encs = vector[enc(1), enc(2), enc(3), enc(4)];
    let h_dir = one_dir(&w, digests::prices(PRICE, PRICE, PRICE, &floor::floors(&reading(&clock)), 8));
    let (kx, ky) = keeper_key::test_point();
    let want = digests::ctx2(0, h_dir, NOW_S, NOW_S, digests::ext(&encs, &encs, &a.blobs), 0, kx, ky, a.h1, before);
    let publics = run(&mut w, a, &clock);
    assert_eq!(vector::tabulate!(32, |i| publics[5 * 32 + i]), bcs::to_bytes(&want));
    put_all(sc, clock, w);
}

fun pair_ctx(w: &World, m_ba: &Market<TLOAN, TCOLL>, a: &Args, fault_root: u256, clock: &Clock): u256 {
    let h_px = digests::prices(PRICE, PRICE, PRICE, &floor::floors(&reading(clock)), 8);
    pair_ctx_at(w, m_ba, a, h_px, h_px, fault_root)
}

fun pair_ctx_at(w: &World, m_ba: &Market<TLOAN, TCOLL>, a: &Args, h_ab: u256, h_ba: u256, fault_root: u256): u256 {
    let venue_ba = digests::venue(object::id(m_ba), object::id(&w.pool_c), object::id(&w.pool_l));
    let dir_ba = digests::dir(venue_ba, h_ba, action::market_cfg(m_ba, &w.cfg_c, &w.cfg_l), m_ba.ltv_limit());
    let encs = vector[enc(1), enc(2), enc(3), enc(4)];
    let ext = digests::ext(&encs, &encs, &a.blobs);
    let (kx, ky) = keeper_key::test_point();
    digests::ctx2(one_dir(w, h_ab), dir_ba, NOW_S, NOW_S, ext, 0, kx, ky, a.h1, fault_root)
}

/// Review r2 LOW-2: each direction is digested from its own reading and prices. Every price here is inside both
/// readings' windows and the readings sit on different floor rungs, so a swap passes the window and only the
/// digest catches it.
#[test]
fun act_pair_prices_each_direction_from_its_own_reading() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let m_ba = sc.take_shared<Market<TLOAN, TCOLL>>();
    let live_ba = 199_500_000;
    let r_ab = reading(&clock);
    let r_ba = price::new(
        TestOracle {}, object::id_from_address(@0xFEED), false, live_ba, 0, NOW_S, false, live_ba, 0, NOW_S, true, 8,
        &clock,
    );
    assert!(floor::floors(&r_ab) != floor::floors(&r_ba));
    let prices_ab = vector[199_400_000, 200_100_000, 200_200_000];
    let prices_ba = vector[199_200_000, 200_300_000, 200_400_000];
    let h_ab = digests::prices(prices_ab[0], prices_ab[1], prices_ab[2], &floor::floors(&r_ab), 8);
    let h_ba = digests::prices(prices_ba[0], prices_ba[1], prices_ba[2], &floor::floors(&r_ba), 8);
    let a = args(&w, 1);
    let want = pair_ctx_at(&w, &m_ba, &a, h_ab, h_ba, state_book::no_fault_root());
    let publics =
        run_pair_priced(&mut w, &m_ba, a, &r_ab, &r_ba, prices_ab, prices_ba, state_book::no_fault_root(), &clock);
    assert_eq!(vector::tabulate!(32, |i| publics[5 * 32 + i]), bcs::to_bytes(&want));
    ts::return_shared(m_ba);
    put_all(sc, clock, w);
}

/// Review r1 F-1: a proof made under fault root R still verifies through `act_pair` after a later mark, while R is
/// in the ring, and its hCtx folds R, not the live root.
#[test]
fun act_pair_takes_a_ring_fault_root_after_a_later_mark() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let m_ba = sc.take_shared<Market<TLOAN, TCOLL>>();
    let r = reading(&clock);
    let (a, empty) = (args(&w, 1), w.book.fault_root());
    run_pair(&mut w, &m_ba, a, &r, empty, &clock);
    outer::fault_plain_for_testing(&mut w.book, 102, option::none());
    let proved_under = w.book.fault_root();
    let a = args(&w, 2);
    run_pair(&mut w, &m_ba, a, &r, proved_under, &clock);
    outer::fault_plain_for_testing(&mut w.book, 202, option::none());
    assert!(w.book.fault_root() != proved_under);
    let a = args(&w, 3);
    let want = pair_ctx(&w, &m_ba, &a, proved_under, &clock);
    let publics = run_pair(&mut w, &m_ba, a, &r, proved_under, &clock);
    assert_eq!(vector::tabulate!(32, |i| publics[5 * 32 + i]), bcs::to_bytes(&want));
    ts::return_shared(m_ba);
    put_all(sc, clock, w);
}

/// Review r1 F-1: a fault root the ring never held is refused, as a stale `st_root` is.
#[test, expected_failure(abort_code = 47_091, location = essey_v4::action)]
fun act_pair_refuses_a_fault_root_outside_the_ring() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let m_ba = sc.take_shared<Market<TLOAN, TCOLL>>();
    let (r, a) = (reading(&clock), args(&w, 1));
    run_pair(&mut w, &m_ba, a, &r, 77, &clock);
    ts::return_shared(m_ba);
    put_all(sc, clock, w);
}

// LOW 2: the door opens on every feed the market's reader refuses. Each case pairs the open lane with that reader
// aborting on the same quotes; the well-formed feeds above keep it shut.
fun quote(mag: u64, negative: bool, conf: u64, expo: u64, expo_negative: bool): pyth_price::Price {
    pyth_price::new(i64::new(mag, negative), conf, i64::new(expo, expo_negative), NOW_S)
}

fun fresh(): pyth_price::Price { pyth_quote(0, NOW_S) }

fun read_quotes(spot: pyth_price::Price, ema: pyth_price::Price, inverse: bool) {
    let ctx = &mut tx_context::dummy();
    let mut clock = clock::create_for_testing(ctx);
    clock.set_for_testing(NOW_MS);
    let id = price_identifier::from_byte_vec(vector::tabulate!(32, |i| i as u8));
    let info = price_info::new_price_info(NOW_S, NOW_S, price_feed::new(id, spot, ema));
    let obj = price_info::new_price_info_object_for_test(info, ctx);
    let r = if (inverse) pyth_oracle::read_inverse(&obj, &clock) else pyth_oracle::read(&obj, &clock);
    destroy(r);
    destroy(obj);
    clock.destroy_for_testing();
}

#[test]
fun the_lane_opens_on_a_negative_spot() { pyth_case!<PythOracle>(quote(PRICE, true, 0, 8, true), fresh(), ROOMY) }

#[test, expected_failure(abort_code = 45_003, location = essey_v3_market::price)]
fun the_reader_refuses_a_negative_spot() { read_quotes(quote(PRICE, true, 0, 8, true), fresh(), false) }

#[test]
fun the_lane_opens_on_a_zero_spot() { pyth_case!<PythOracle>(quote(0, false, 0, 8, true), fresh(), ROOMY) }

#[test, expected_failure(abort_code = 45_003, location = essey_v3_market::price)]
fun the_reader_refuses_a_zero_spot() { read_quotes(quote(0, false, 0, 8, true), fresh(), false) }

#[test]
fun the_lane_opens_on_a_negative_ema() { pyth_case!<PythOracle>(fresh(), quote(PRICE, true, 0, 8, true), ROOMY) }

#[test, expected_failure(abort_code = 45_003, location = essey_v3_market::price)]
fun the_reader_refuses_a_negative_ema() { read_quotes(fresh(), quote(PRICE, true, 0, 8, true), false) }

#[test]
fun the_lane_opens_on_a_positive_exponent() {
    pyth_case!<PythOracle>(quote(PRICE, false, 0, 8, false), quote(PRICE, false, 0, 8, false), ROOMY)
}

#[test, expected_failure(abort_code = 45_004, location = essey_v3_market::price)]
fun the_reader_refuses_a_positive_exponent() {
    read_quotes(quote(PRICE, false, 0, 8, false), quote(PRICE, false, 0, 8, false), false)
}

#[test]
fun the_lane_opens_on_an_exponent_past_18() {
    pyth_case!<PythOracle>(quote(PRICE, false, 0, 19, true), quote(PRICE, false, 0, 19, true), ROOMY)
}

#[test, expected_failure(abort_code = 45_004, location = essey_v3_market::price)]
fun the_reader_refuses_an_exponent_past_18() {
    read_quotes(quote(PRICE, false, 0, 19, true), quote(PRICE, false, 0, 19, true), false)
}

#[test]
fun the_lane_opens_on_a_positive_ema_exponent() {
    pyth_case!<PythOracle>(fresh(), quote(PRICE, false, 0, 8, false), ROOMY)
}

#[test, expected_failure(abort_code = 45_502, location = essey_v3_oracle_pyth::pyth_oracle)]
fun the_reader_refuses_a_positive_ema_exponent() { read_quotes(fresh(), quote(PRICE, false, 0, 8, false), false) }

#[test]
fun the_lane_opens_on_an_ema_19_decimals_off() {
    pyth_case!<PythOracle>(fresh(), quote(PRICE, false, 0, 27, true), ROOMY)
}

#[test, expected_failure(abort_code = 45_502, location = essey_v3_oracle_pyth::pyth_oracle)]
fun the_reader_refuses_an_ema_19_decimals_off() { read_quotes(fresh(), quote(PRICE, false, 0, 27, true), false) }

#[test]
fun the_lane_opens_on_an_ema_300_decimals_off() {
    pyth_case!<PythOracle>(fresh(), quote(PRICE, false, 0, 308, true), ROOMY)
}

#[test, expected_failure(abort_code = 45_502, location = essey_v3_oracle_pyth::pyth_oracle)]
fun the_reader_refuses_an_ema_300_decimals_off() { read_quotes(fresh(), quote(PRICE, false, 0, 308, true), false) }

#[test]
fun the_lane_opens_on_an_ema_that_overflows_its_rescale() {
    pyth_case!<PythOracle>(fresh(), quote(1 << 62, false, 0, 1, true), ROOMY)
}

#[test, expected_failure(abort_code = 45_502, location = essey_v3_oracle_pyth::pyth_oracle)]
fun the_reader_refuses_an_ema_that_overflows_its_rescale() {
    read_quotes(fresh(), quote(1 << 62, false, 0, 1, true), false)
}

#[test]
fun the_lane_opens_on_an_ema_that_rescales_to_zero() {
    pyth_case!<PythOracle>(fresh(), quote(1, false, 0, 18, true), ROOMY)
}

#[test, expected_failure(abort_code = 45_003, location = essey_v3_market::price)]
fun the_reader_refuses_an_ema_that_rescales_to_zero() { read_quotes(fresh(), quote(1, false, 0, 18, true), false) }

/// 1.01% raw (101 / 19_999 is under 1%), 2 / 199 once rescaled: wide only in the `Reading`.
#[test]
fun the_lane_opens_on_an_ema_wide_only_after_its_rescale() {
    pyth_case!<PythOracle>(fresh(), quote(19_999, false, 101, 10, true), ROOMY)
}

#[test, expected_failure(abort_code = 45_002, location = essey_v3_market::price)]
fun the_reader_refuses_an_ema_wide_only_after_its_rescale() {
    read_quotes(fresh(), quote(19_999, false, 101, 10, true), false)
}

#[test]
fun the_inverse_lane_opens_on_a_negative_spot() {
    pyth_case!<PythOracleInverse>(quote(PRICE, true, 0, 8, true), fresh(), ROOMY)
}

#[test, expected_failure(abort_code = 45_003, location = essey_v3_market::price)]
fun the_inverse_reader_refuses_a_negative_spot() { read_quotes(quote(PRICE, true, 0, 8, true), fresh(), true) }

#[test]
fun the_inverse_lane_opens_on_a_quote_that_inverts_to_zero() {
    pyth_case!<PythOracleInverse>(quote(9_000_000_000_000_000, false, 0, 8, true), quote(1, false, 0, 1, true), ROOMY)
}

#[test, expected_failure(abort_code = 45_501, location = essey_v3_oracle_pyth::pyth_oracle)]
fun the_inverse_reader_refuses_a_quote_that_inverts_to_zero() {
    read_quotes(quote(9_000_000_000_000_000, false, 0, 8, true), quote(1, false, 0, 1, true), true)
}

/// 3 / 300 is exactly 1%; inverted, the confidence rounds up past it.
#[test]
fun the_inverse_lane_opens_on_a_spot_wide_only_after_inversion() {
    pyth_case!<PythOracleInverse>(quote(300, false, 3, 8, true), fresh(), ROOMY)
}

#[test, expected_failure(abort_code = 45_002, location = essey_v3_market::price)]
fun the_inverse_reader_refuses_a_spot_wide_only_after_inversion() {
    read_quotes(quote(300, false, 3, 8, true), fresh(), true)
}

#[test]
fun the_inverse_lane_opens_on_a_positive_exponent() {
    pyth_case!<PythOracleInverse>(quote(PRICE, false, 0, 8, false), fresh(), ROOMY)
}

#[test, expected_failure(abort_code = 45_004, location = essey_v3_market::price)]
fun the_inverse_reader_refuses_a_positive_exponent() {
    read_quotes(quote(PRICE, false, 0, 8, false), fresh(), true)
}

#[test]
fun the_inverse_lane_opens_on_a_positive_ema_exponent() {
    pyth_case!<PythOracleInverse>(fresh(), quote(PRICE, false, 0, 8, false), ROOMY)
}

#[test, expected_failure(abort_code = 45_502, location = essey_v3_oracle_pyth::pyth_oracle)]
fun the_inverse_reader_refuses_a_positive_ema_exponent() {
    read_quotes(fresh(), quote(PRICE, false, 0, 8, false), true)
}

#[test]
fun the_inverse_lane_opens_on_an_ema_exponent_past_18() {
    pyth_case!<PythOracleInverse>(fresh(), quote(PRICE, false, 0, 19, true), ROOMY)
}

#[test, expected_failure(abort_code = 45_502, location = essey_v3_oracle_pyth::pyth_oracle)]
fun the_inverse_reader_refuses_an_ema_exponent_past_18() {
    read_quotes(fresh(), quote(PRICE, false, 0, 19, true), true)
}

#[test]
fun the_lane_opens_on_a_standin_exponent_past_18() {
    let (sc, clock) = begin_standin_at(0, 19, NOW_S);
    let mut w = take(&sc);
    let price = sc.take_shared<StandinPrice>();
    let (a, want) = (args(&w, 1), args(&w, 1));
    let publics = unpriced_standin(&mut w, &price, a, &clock);
    assert_landed(&w, &want, publics, &clock);
    ts::return_shared(price);
    put_all(sc, clock, w);
}

#[test, expected_failure(abort_code = 45_004, location = essey_v3_market::price)]
fun the_standin_reader_refuses_an_exponent_past_18() {
    let (sc, clock) = begin_standin_at(0, 19, NOW_S);
    let price = sc.take_shared<StandinPrice>();
    destroy(standin_oracle::read(&price, &clock));
    ts::return_shared(price);
    finish(sc, clock);
}

// The V4 review's surviving mutants (audit-move__v4-g3 res1.jsonl): each test below fails when its line is mutated.

/// The real `noop` proof of `loan_action_proof_tests`: well-formed, and a proof of another statement than any call here.
const NOOP_PROOF: vector<u8> =
    x"edba6459d66179972c33b7725232d7001a180587d4d197fb19060830d9f4e803d3cf6b69e97c033510958c02b3bf235b326ca227492b94ca059f02aeb7bf5322686cbb6e775808b606dcb87f934ccc0f0137005271e80c2fc7352ac2028ce785f3faf584444e2988a938f34c2fa5ae64ece43a151a187837be627f60ecadda2c";

/// A23: the entry aborts on the verifier's refusal, it does not only call it.
#[test, expected_failure(abort_code = 47_058, location = essey_v4::action)]
fun a_proof_of_another_statement_aborts() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let a = args(&w, 1);
    run_verified(&mut w, a, &clock);
    put_all(sc, clock, w);
}

fun run_verified(w: &mut World, a: Args, clock: &Clock) {
    let (r, encs) = (reading(clock), vector[enc(1), enc(2), enc(3), enc(4)]);
    w.book.imt_hint_for_testing(a.st_null);
    action::act_verified_for_testing(
        &mut w.book, &mut w.pool_l, &mut w.pool_c, &w.m, &r, &w.cfg_l, &w.cfg_c, NOOP_PROOF, a.st_root, a.st_null,
        a.st_leaf, a.root_l, a.nulls_l, a.leaves_l, encs, a.root_c, a.nulls_c, a.leaves_c, encs, a.delivery, a.h1,
        a.p_down, a.p_up_spot, a.p_up_ema, a.now_s, a.blobs, clock,
    );
}

public struct OtherOracle has drop {}

fun run_reading(w: &mut World, a: Args, r: &Reading, clock: &Clock) {
    let encs = vector[enc(1), enc(2), enc(3), enc(4)];
    w.book.imt_hint_for_testing(a.st_null);
    action::act_unverified_for_testing(
        &mut w.book, &mut w.pool_l, &mut w.pool_c, &w.m, r, &w.cfg_l, &w.cfg_c, b"proof", a.st_root, a.st_null,
        a.st_leaf, a.root_l, a.nulls_l, a.leaves_l, encs, a.root_c, a.nulls_c, a.leaves_c, encs, a.delivery, a.h1,
        a.p_down, a.p_up_spot, a.p_up_ema, a.now_s, a.blobs, clock,
    );
}

/// A05: a reading of another feed under the market's oracle.
#[test, expected_failure(abort_code = 45_009, location = essey_v3_market::market)]
fun a_reading_of_another_feed_aborts() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let a = args(&w, 1);
    let r = price::new(
        TestOracle {}, object::id_from_address(@0xBEEF), false, PRICE, 0, NOW_S, false, PRICE, 0, NOW_S, true, 8,
        &clock,
    );
    run_reading(&mut w, a, &r, &clock);
    put_all(sc, clock, w);
}

/// A05: a reading of the market's feed id made by another oracle.
#[test, expected_failure(abort_code = 45_009, location = essey_v3_market::market)]
fun a_reading_of_another_oracle_aborts() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let a = args(&w, 1);
    let r = price::new(
        OtherOracle {}, object::id_from_address(@0xFEED), false, PRICE, 0, NOW_S, false, PRICE, 0, NOW_S, true, 8,
        &clock,
    );
    run_reading(&mut w, a, &r, &clock);
    put_all(sc, clock, w);
}

/// B06: a faulted leaf is liquidated once; the second FAULT publishes the nullifier the first spent.
#[test, expected_failure(abort_code = 47_011, location = essey_v4::state_book)]
fun a_faulted_leaf_is_liquidated_once() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let a = args(&w, 1);
    run(&mut w, a, &clock);
    outer::fault_plain_for_testing(&mut w.book, 102, option::none());
    let a = args(&w, 2);
    run(&mut w, a, &clock);
    let mut a = args(&w, 3);
    a.st_null = 201;
    run(&mut w, a, &clock);
    put_all(sc, clock, w);
}

/// `outer::fixture_for_testing` with each field `parse_for` checks as an argument.
fun outer_bytes(pkg: address, id: vector<u8>, aad: vector<u8>, servers: vector<address>, blob_len: u64): vector<u8> {
    let mut b = vector[0u8];
    b.append(bcs::to_bytes(&pkg));
    b.append(bcs::to_bytes(&id));
    b.push_back(servers.length() as u8);
    servers.length().do!(|i| {
        b.append(bcs::to_bytes(&servers[i]));
        b.push_back((i + 1) as u8);
    });
    b.push_back(seal_servers::threshold());
    b.push_back(0);
    b.append(*sui::group_ops::bytes(&sui::bls12381::g2_generator()));
    b.push_back(servers.length() as u8);
    servers.length().do!(|i| b.append(vector::tabulate!(32, |_| (0x61 + i) as u8)));
    b.append(vector::tabulate!(32, |_| 0x64));
    b.push_back(1);
    b.append(bcs::to_bytes(&vector::tabulate!(blob_len, |_| 0x65u8)));
    b.push_back(1);
    b.append(bcs::to_bytes(&aad));
    b.append(vector::tabulate!(32, |_| 0x66));
    b
}

const LEAF: u256 = 102;

fun leaf_id(): vector<u8> { outer::keeper_key_id(LEAF) }

#[test]
fun outer_bytes_is_the_fixture_and_parses() {
    let b = outer_bytes(outer::package_id(), leaf_id(), leaf_id(), seal_servers::key_servers(), 1088);
    assert_eq!(b, outer::fixture_for_testing(LEAF));
    outer::parse_for(LEAF, b);
}

/// O01: an outer layer for another package.
#[test, expected_failure(abort_code = 47_060, location = essey_v4::outer)]
fun an_outer_layer_of_another_package_aborts() {
    outer::parse_for(LEAF, outer_bytes(@0xBAD, leaf_id(), leaf_id(), seal_servers::key_servers(), 1088));
}

/// O02: another leaf's key id under this leaf's aad.
#[test, expected_failure(abort_code = 47_060, location = essey_v4::outer)]
fun an_outer_layer_under_another_key_id_aborts() {
    let other = outer::keeper_key_id(LEAF + 1);
    outer::parse_for(LEAF, outer_bytes(outer::package_id(), other, leaf_id(), seal_servers::key_servers(), 1088));
}

/// O03: this leaf's key id under another leaf's aad.
#[test, expected_failure(abort_code = 47_060, location = essey_v4::outer)]
fun an_outer_layer_with_another_aad_aborts() {
    let other = outer::keeper_key_id(LEAF + 1);
    outer::parse_for(LEAF, outer_bytes(outer::package_id(), leaf_id(), other, seal_servers::key_servers(), 1088));
}

/// O04: one server not of the pinned set, the count and threshold unchanged.
#[test, expected_failure(abort_code = 47_060, location = essey_v4::outer)]
fun an_outer_layer_to_another_server_aborts() {
    let mut servers = seal_servers::key_servers();
    *&mut servers[0] = @0xBAD;
    outer::parse_for(LEAF, outer_bytes(outer::package_id(), leaf_id(), leaf_id(), servers, 1088));
}

/// O05: a blob one byte short of `c1`. Unreachable through an entry, whose `BLOB_LENS` pins the whole layer's length.
#[test, expected_failure(abort_code = 47_060, location = essey_v4::outer)]
fun an_outer_layer_of_another_blob_length_aborts() {
    outer::parse_for(LEAF, outer_bytes(outer::package_id(), leaf_id(), leaf_id(), seal_servers::key_servers(), 1087));
}

/// P3.2b: `parse_for` takes either pinned set, its servers in any order.
#[test]
fun an_outer_layer_to_either_set_parses() {
    let e1 = outer::parse_for(LEAF, outer::fixture_for_testing(LEAF));
    assert_eq!(*e1.services(), seal_servers::key_servers());
    let e2 = outer::parse_for(LEAF, outer::fixture_v2_for_testing(LEAF));
    assert_eq!(*e2.services(), seal_set_v2::key_servers());
    assert_eq!(e2.threshold(), 3);
    let mut servers = seal_set_v2::key_servers();
    servers.reverse();
    outer::parse_for(LEAF, outer::fixture_with(LEAF, servers, 3));
}

/// P3.2b: v1's committee in v2's fourth slot, five servers at threshold 3.
#[test, expected_failure(abort_code = 47_060, location = essey_v4::outer)]
fun an_outer_layer_to_a_mixed_set_aborts() {
    let mut servers = seal_set_v2::key_servers();
    *&mut servers[3] = seal_servers::key_servers()[0];
    outer::parse_for(LEAF, outer::fixture_with(LEAF, servers, 3));
}

/// P3.2b: v2's servers at v1's threshold.
#[test, expected_failure(abort_code = 47_060, location = essey_v4::outer)]
fun v2_servers_at_threshold_2_abort() {
    outer::parse_for(LEAF, outer::fixture_with(LEAF, seal_set_v2::key_servers(), 2));
}

/// P3.2b: v1's servers at v2's threshold.
#[test, expected_failure(abort_code = 47_060, location = essey_v4::outer)]
fun v1_servers_at_threshold_3_abort() {
    outer::parse_for(LEAF, outer::fixture_with(LEAF, seal_servers::key_servers(), 3));
}

/// P3.2b: all of v2 and v1's committee, six servers at threshold 3.
#[test, expected_failure(abort_code = 47_060, location = essey_v4::outer)]
fun v2_and_one_more_server_abort() {
    let mut servers = seal_set_v2::key_servers();
    servers.push_back(seal_servers::key_servers()[0]);
    outer::parse_for(LEAF, outer::fixture_with(LEAF, servers, 3));
}

/// P3.2b: Ruby named twice in place of H2O Nodes, five servers at threshold 3, every one of them in v2.
#[test, expected_failure(abort_code = 47_060, location = essey_v4::outer)]
fun a_v2_server_named_twice_aborts() {
    let mut servers = seal_set_v2::key_servers();
    *&mut servers[4] = servers[0];
    outer::parse_for(LEAF, outer::fixture_with(LEAF, servers, 3));
}

/// P3.2b: three of v2's five servers, v1's count, at v2's threshold.
#[test, expected_failure(abort_code = 47_060, location = essey_v4::outer)]
fun three_v2_servers_abort() {
    let servers = seal_set_v2::key_servers();
    outer::parse_for(LEAF, outer::fixture_with(LEAF, vector[servers[0], servers[1], servers[2]], 3));
}

/// U05: the Pyth door on another Pyth object than the market's feed.
#[test, expected_failure(abort_code = 47_080, location = essey_v4::unpriced)]
fun the_pyth_door_on_another_feed_aborts() {
    let (mut sc, clock) = begin_pyth!<PythOracle>(fresh(), fresh());
    let id = price_identifier::from_byte_vec(vector::tabulate!(32, |i| i as u8));
    let stale = pyth_quote(0, NOW_S - 301);
    let info = price_info::new_price_info(NOW_S, NOW_S, price_feed::new(id, stale, stale));
    let other = price_info::new_price_info_object_for_test(info, sc.ctx());
    let mut w = take(&sc);
    let a = args(&w, 1);
    unpriced_pyth(&mut w, &other, a, &clock);
    destroy(other);
    put_all(sc, clock, w);
}

/// F04: the floors are of the lower of spot and EMA, whichever it is.
#[test]
fun floors_follow_the_lower_of_spot_and_ema() {
    let (sc, clock) = begin();
    let want = vector[190_000_000, 160_000_000, 120_000_000];
    assert_eq!(floor::floors(&two_sided(300_000_000, PRICE, &clock)), want);
    assert_eq!(floor::floors(&two_sided(PRICE, 300_000_000, &clock)), want);
    finish(sc, clock);
}

fun two_sided(spot: u64, ema: u64, clock: &Clock): Reading {
    price::new(TestOracle {}, object::id_from_address(@0xFEED), false, spot, 0, NOW_S, false, ema, 0, NOW_S, true, 8, clock)
}

fun retire(sc: &Scenario, w: &mut World, retired: bool) {
    let cap = sc.take_from_sender<BookAdminCap>();
    state_book::set_retired(&cap, &mut w.book, retired);
    sc.return_to_sender(cap);
}

#[test, expected_failure(abort_code = 47_015, location = essey_v4::state_book)]
fun a_retired_book_refuses_an_action() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let first = args(&w, 1);
    run(&mut w, first, &clock);
    retire(&sc, &mut w, true);
    assert!(w.book.retired());
    let next = args(&w, 2);
    run(&mut w, next, &clock);
    put_all(sc, clock, w);
}

#[test]
fun an_unretired_book_takes_actions_again() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let cap = sc.take_from_sender<BookAdminCap>();
    state_book::set_retired(&cap, &mut w.book, true);
    state_book::set_retired(&cap, &mut w.book, false);
    sc.return_to_sender(cap);
    assert!(!w.book.retired());
    let a = args(&w, 1);
    run(&mut w, a, &clock);
    assert_eq!(w.book.next_index(), 1);
    put_all(sc, clock, w);
}

#[test, expected_failure(abort_code = 47_015, location = essey_v4::state_book)]
fun a_retired_book_refuses_a_fault() {
    let (sc, clock, mut w) = filled();
    retire(&sc, &mut w, true);
    outer::fault_plain_for_testing(&mut w.book, 102, option::none());
    put_all(sc, clock, w);
}

#[test, expected_failure(abort_code = 47_015, location = essey_v4::state_book)]
fun a_retired_book_refuses_a_fault_liquidation() {
    let (sc, clock, mut w) = filled();
    let final_root = w.book.root();
    outer::fault_plain_for_testing(&mut w.book, 102, option::none());
    w.book.roll();
    retire(&sc, &mut w, true);
    let mut a = args(&w, 2);
    a.st_root = final_root;
    run(&mut w, a, &clock);
    put_all(sc, clock, w);
}

#[test]
fun the_retired_code_is_47015() {
    assert_eq!(state_book::code_retired_for_testing(), 47_015);
}

fun set_modes(sc: &Scenario, w: &mut World, mode_l: u8, mode_c: u8) {
    let cap = sc.take_from_sender<PoolAdminCap>();
    pool::set_mode(&cap, &mut w.pool_l, mode_l);
    pool::set_mode(&cap, &mut w.pool_c, mode_c);
    sc.return_to_sender(cap);
}

/// A priced action names no kind, so an exit-only pool must still take it: V4's loan wind-down is market ltv 0.
#[test]
fun exit_only_pools_still_take_every_loan_action() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    set_modes(&sc, &mut w, 1, 1);
    let a = args(&w, 1);
    run(&mut w, a, &clock);
    assert_eq!(w.book.next_index(), 1);
    put_all(sc, clock, w);
}

#[test, expected_failure(abort_code = 41_001, location = essey_v4_pool::pool)]
fun a_closed_loan_pool_refuses_every_loan_action() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    set_modes(&sc, &mut w, 2, 0);
    let a = args(&w, 1);
    run(&mut w, a, &clock);
    put_all(sc, clock, w);
}

#[test, expected_failure(abort_code = 41_001, location = essey_v4_pool::pool)]
fun a_closed_collateral_pool_refuses_every_loan_action() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    set_modes(&sc, &mut w, 0, 2);
    let a = args(&w, 1);
    run(&mut w, a, &clock);
    put_all(sc, clock, w);
}

/// `act_pair<TCOLL, TLOAN>`: the world's market lends TLOAN against TCOLL, so it is m_ab and pool A is pool C.
fun run_pair(
    w: &mut World,
    m_ba: &Market<TLOAN, TCOLL>,
    a: Args,
    r_ba: &Reading,
    fault_root: u256,
    clock: &Clock,
): vector<u8> {
    let prices = vector[a.p_down, a.p_up_spot, a.p_up_ema];
    run_pair_priced(w, m_ba, a, &reading(clock), r_ba, prices, prices, fault_root, clock)
}

fun run_pair_priced(
    w: &mut World,
    m_ba: &Market<TLOAN, TCOLL>,
    a: Args,
    r_ab: &Reading,
    r_ba: &Reading,
    prices_ab: vector<u64>,
    prices_ba: vector<u64>,
    fault_root: u256,
    clock: &Clock,
): vector<u8> {
    let encs = vector[enc(1), enc(2), enc(3), enc(4)];
    w.book.imt_hint_for_testing(a.st_null);
    action::act_pair_unverified_for_testing(
        &mut w.book, &mut w.pool_c, &mut w.pool_l, &w.m, m_ba, r_ab, r_ba, &w.cfg_c, &w.cfg_l, b"proof", a.st_root,
        fault_root, a.st_null, a.st_leaf, a.root_c, a.nulls_c, a.leaves_c, encs, a.root_l, a.nulls_l, a.leaves_l, encs,
        a.delivery, a.h1, prices_ab, prices_ba, a.now_s, a.blobs, clock,
    )
}

/// P2.2: whichever direction a proof takes, the call is this one: both markets, both readings, pool A rows in slot
/// 2, both direction digests in hCtx, and an `Acted2` naming the pools in type order.
#[test]
fun act_pair_takes_one_shape_for_both_directions() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let m_ba = sc.take_shared<Market<TLOAN, TCOLL>>();
    let r = reading(&clock);
    let h_px = digests::prices(PRICE, PRICE, PRICE, &floor::floors(&r), 8);
    let dir_ab = one_dir(&w, h_px);
    let venue_ba = digests::venue(object::id(&m_ba), object::id(&w.pool_c), object::id(&w.pool_l));
    let dir_ba = digests::dir(venue_ba, h_px, action::market_cfg(&m_ba, &w.cfg_c, &w.cfg_l), m_ba.ltv_limit());
    assert!(dir_ab != dir_ba);
    let encs = vector[enc(1), enc(2), enc(3), enc(4)];
    let (kx, ky) = keeper_key::test_point();
    let empty = w.book.fault_root();
    2u256.do!(|i| {
        let a = args(&w, i + 1);
        let ext = digests::ext(&encs, &encs, &a.blobs);
        let want = digests::public_inputs_bytes(vector[
            a.st_null,
            a.st_leaf,
            digests::pool_rows(domains::dom_v4l(), a.root_c, &a.nulls_c, &a.leaves_c),
            digests::pool_rows(domains::dom_v4c(), a.root_l, &a.nulls_l, &a.leaves_l),
            digests::delivery(&a.delivery),
            digests::ctx2(dir_ab, dir_ba, NOW_S, NOW_S, ext, 0, kx, ky, a.h1, empty),
            a.st_root,
            0,
        ]);
        assert_eq!(run_pair(&mut w, &m_ba, a, &r, empty, &clock), want);
    });
    let events = event::events_by_type<Acted2>();
    assert_eq!(events.length(), 2);
    events.do_ref!(|e| {
        let (_, _, _, pool_a, pool_b, _, _, b) = e.acted2_parts();
        assert!(pool_a == object::id(&w.pool_c) && pool_b == object::id(&w.pool_l));
        assert_eq!(b.map!(|x| x.length()), action::blob_lens());
    });
    assert_eq!(event::events_by_type<Acted>().length(), 0);
    assert_eq!(w.book.next_index(), 2);
    ts::return_shared(m_ba);
    put_all(sc, clock, w);
}

/// P2.2: one call shape per pair, so the reverse type order is refused.
#[test, expected_failure(abort_code = 47_090, location = essey_v4::action)]
fun act_pair_refuses_the_reverse_type_order() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let m_ba = sc.take_shared<Market<TLOAN, TCOLL>>();
    let a = args(&w, 1);
    run_pair_reversed(&mut w, &m_ba, a, &clock);
    ts::return_shared(m_ba);
    put_all(sc, clock, w);
}

fun run_pair_reversed(w: &mut World, m_ba: &Market<TLOAN, TCOLL>, a: Args, clock: &Clock) {
    let (r, encs) = (reading(clock), vector[enc(1), enc(2), enc(3), enc(4)]);
    let prices = vector[a.p_down, a.p_up_spot, a.p_up_ema];
    w.book.imt_hint_for_testing(a.st_null);
    action::act_pair_unverified_for_testing(
        &mut w.book, &mut w.pool_l, &mut w.pool_c, m_ba, &w.m, &r, &r, &w.cfg_l, &w.cfg_c, b"proof", a.st_root,
        state_book::no_fault_root(), a.st_null, a.st_leaf, a.root_l, a.nulls_l, a.leaves_l, encs, a.root_c, a.nulls_c,
        a.leaves_c, encs, a.delivery, a.h1, prices, prices, a.now_s, a.blobs, clock,
    );
}

/// P2.2: Move cannot name the collateral pool of a pair call, so both pools are held to the new-business room. The
/// one-market lane checks pool C only (`an_action_with_room_for_its_leaves_and_the_reserve_passes`).
#[test, expected_failure(abort_code = 41_007, location = essey_v4_pool::pool)]
fun act_pair_holds_the_loan_pool_to_new_business_too() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let m_ba = sc.take_shared<Market<TLOAN, TCOLL>>();
    pool::set_next_index_for_testing(&mut w.pool_l, pool::cap_leaves() - pool::heartbeat_reserve());
    let (r, a) = (reading(&clock), args(&w, 1));
    run_pair(&mut w, &m_ba, a, &r, state_book::no_fault_root(), &clock);
    ts::return_shared(m_ba);
    put_all(sc, clock, w);
}

/// Review r2 LOW-1: pool A is held to the room too, one leaf short of room for both new pairs plus the reserve.
#[test, expected_failure(abort_code = 41_007, location = essey_v4_pool::pool)]
fun act_pair_holds_the_collateral_pool_to_new_business() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let m_ba = sc.take_shared<Market<TLOAN, TCOLL>>();
    pool::set_next_index_for_testing(&mut w.pool_c, pool::cap_leaves() - pool::heartbeat_reserve() - 3);
    let (r, a) = (reading(&clock), args(&w, 1));
    run_pair(&mut w, &m_ba, a, &r, state_book::no_fault_root(), &clock);
    ts::return_shared(m_ba);
    put_all(sc, clock, w);
}

#[test]
fun a_one_market_action_leaves_the_loan_pool_room_unchecked() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    pool::set_next_index_for_testing(&mut w.pool_l, pool::cap_leaves() - pool::heartbeat_reserve());
    let a = args(&w, 1);
    run(&mut w, a, &clock);
    put_all(sc, clock, w);
}

/// P2.2: the other direction's reading is checked on every pair call, whichever direction the proof takes.
#[test, expected_failure(abort_code = 45_009, location = essey_v3_market::market)]
fun act_pair_checks_the_other_directions_reading() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let m_ba = sc.take_shared<Market<TLOAN, TCOLL>>();
    let other = price::new(
        TestOracle {}, object::id_from_address(@0xBEEF), false, PRICE, 0, NOW_S, false, PRICE, 0, NOW_S, true, 8,
        &clock,
    );
    let a = args(&w, 1);
    run_pair(&mut w, &m_ba, a, &other, state_book::no_fault_root(), &clock);
    ts::return_shared(m_ba);
    put_all(sc, clock, w);
}

fun migrated_past(sc: &Scenario): World {
    let mut w = take(sc);
    state_book::set_version_for_testing(&mut w.book, 2);
    w
}

#[test]
fun a_new_book_is_at_this_code_version_and_takes_an_action() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    assert_eq!(w.book.version(), 1);
    let a = args(&w, 1);
    run(&mut w, a, &clock);
    assert_eq!(w.book.next_index(), 1);
    put_all(sc, clock, w);
}

#[test, expected_failure(abort_code = 47_016, location = essey_v4::state_book)]
fun a_book_migrated_past_this_code_refuses_an_action() {
    let (sc, clock) = begin();
    let mut w = migrated_past(&sc);
    let a = args(&w, 1);
    run(&mut w, a, &clock);
    put_all(sc, clock, w);
}

#[test, expected_failure(abort_code = 47_016, location = essey_v4::state_book)]
fun a_book_migrated_past_this_code_refuses_a_pair_action() {
    let (sc, clock) = begin();
    let mut w = migrated_past(&sc);
    let m_ba = sc.take_shared<Market<TLOAN, TCOLL>>();
    let r = reading(&clock);
    let a = args(&w, 1);
    run_pair(&mut w, &m_ba, a, &r, state_book::no_fault_root(), &clock);
    ts::return_shared(m_ba);
    put_all(sc, clock, w);
}

#[test, expected_failure(abort_code = 47_016, location = essey_v4::state_book)]
fun a_book_migrated_past_this_code_refuses_a_fault() {
    let (sc, clock, mut w) = filled();
    state_book::set_version_for_testing(&mut w.book, 2);
    outer::fault_plain_for_testing(&mut w.book, 102, option::none());
    put_all(sc, clock, w);
}

#[test, expected_failure(abort_code = 47_016, location = essey_v4::state_book)]
fun a_book_migrated_past_this_code_refuses_a_roll() {
    let (sc, clock, mut w) = filled();
    state_book::set_version_for_testing(&mut w.book, 2);
    w.book.roll();
    put_all(sc, clock, w);
}

#[test, expected_failure(abort_code = 47_016, location = essey_v4::state_book)]
fun a_book_migrated_past_this_code_refuses_set_retired() {
    let (sc, clock) = begin();
    let mut w = migrated_past(&sc);
    retire(&sc, &mut w, true);
    put_all(sc, clock, w);
}

#[test]
fun migrate_moves_an_older_book_to_this_code_version() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    state_book::set_version_for_testing(&mut w.book, 0);
    let cap = sc.take_from_sender<BookAdminCap>();
    state_book::migrate(&cap, &mut w.book);
    sc.return_to_sender(cap);
    assert_eq!(w.book.version(), 1);
    let a = args(&w, 1);
    run(&mut w, a, &clock);
    put_all(sc, clock, w);
}

#[test, expected_failure(abort_code = 47_016, location = essey_v4::state_book)]
fun migrate_on_a_book_at_this_code_version_aborts() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let cap = sc.take_from_sender<BookAdminCap>();
    state_book::migrate(&cap, &mut w.book);
    sc.return_to_sender(cap);
    put_all(sc, clock, w);
}

#[test, expected_failure(abort_code = 47_016, location = essey_v4::state_book)]
fun a_book_at_an_older_code_version_refuses_an_action_until_migrated() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    state_book::set_version_for_testing(&mut w.book, 0);
    let a = args(&w, 1);
    run(&mut w, a, &clock);
    put_all(sc, clock, w);
}

#[test, expected_failure(abort_code = 47_016, location = essey_v4::state_book)]
fun a_book_migrated_past_this_code_refuses_an_imt_hint() {
    let (sc, clock) = begin();
    let mut w = migrated_past(&sc);
    w.book.imt_hint(0);
    put_all(sc, clock, w);
}

/// The hint lands before the bump, so the abort comes from `apply`'s own check.
#[test, expected_failure(abort_code = 47_016, location = essey_v4::state_book)]
fun a_book_migrated_past_this_code_after_its_hint_refuses_the_action() {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    let a = args(&w, 1);
    w.book.imt_hint_for_testing(a.st_null);
    state_book::set_version_for_testing(&mut w.book, 2);
    run_unhinted(&mut w, a, &clock);
    put_all(sc, clock, w);
}
