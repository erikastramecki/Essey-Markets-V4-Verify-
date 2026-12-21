#[test_only]
module essey_v4::seal_policy_tests;

use essey_v3_config::fee_config::{Self, FeeAdminCap, FeeConfig};
use essey_v3_market::market::{Self, Market, MarketAdminCap, Registry};
use essey_v3_market::price::{Self, Reading};
use essey_v4::action::{Self, LoanW4};
use essey_v4::digests;
use essey_v4::domains;
use essey_v4::floor;
use essey_v4::keeper_key;
use essey_v4::outer;
use essey_v4::seal_policy;
use essey_v4::state_book::{Self, StateBook};
use essey_v4::tcoll::TCOLL;
use essey_v4::tloan::TLOAN;
use essey_v4_membership::membership::{Self, Membership};
use essey_v4_pool::pool::{Self, Pool, PoolAdminCap};
use std::unit_test::{assert_eq, destroy};
use sui::bcs;
use sui::clock::{Self, Clock};
use sui::coin_registry;
use sui::test_scenario::{Self as ts, Scenario};
use sui::test_utils::create_one_time_witness;

public struct TestOracle has drop {}

const ADMIN: address = @0xA11CE;
const NOW_MS: u64 = 1_794_000_000_000;
const NOW_S: u64 = 1_794_000_000;
const PRICE: u64 = 200_000_000;
const LEAF: u256 = 102;
const NONCE: u256 = 77;
const READ_NULL: u256 = 9_001;

public struct World {
    book: StateBook,
    pool_l: Pool<TLOAN>,
    pool_c: Pool<TCOLL>,
    m: Market<TCOLL, TLOAN>,
    cfg_l: FeeConfig<TLOAN>,
    cfg_c: FeeConfig<TCOLL>,
}

#[allow(deprecated_usage)]
fun begin(): (Scenario, Clock) {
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
    new_market(&mut sc, object::id(&pool_c), object::id(&pool_l), false);
    ts::return_shared(pool_l);
    ts::return_shared(pool_c);
    sc.return_to_sender(fee_cap);
    sc.return_to_sender(pool_cap);
    sc.next_tx(ADMIN);
    (sc, clock)
}

/// `swapped`: a Market<TLOAN, TCOLL>, the second market a registry of one coin pair allows.
fun new_market(sc: &mut Scenario, pool_c: ID, pool_l: ID, swapped: bool) {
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
    let feed = object::id_from_address(@0xFEED);
    if (swapped) market::create<TLOAN, TCOLL, TestOracle>(
        &cap, &mut registry, &tloan, &tcoll, feed, pool_c, pool_l, 7_000, 9_000, 500, 100, 50, sc.ctx(),
    ) else market::create<TCOLL, TLOAN, TestOracle>(
        &cap, &mut registry, &tcoll, &tloan, feed, pool_c, pool_l, 7_000, 9_000, 500, 100, 50, sc.ctx(),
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

#[allow(deprecated_usage)]
fun put(w: World, sc: Scenario, clock: Clock) {
    let World { book, pool_l, pool_c, m, cfg_l, cfg_c } = w;
    ts::return_shared(book);
    ts::return_shared(pool_l);
    ts::return_shared(pool_c);
    ts::return_shared(m);
    ts::return_shared(cfg_l);
    ts::return_shared(cfg_c);
    clock.destroy_for_testing();
    sc.end();
}

fun reading(clock: &Clock): Reading {
    price::new(TestOracle {}, object::id_from_address(@0xFEED), false, PRICE, 0, NOW_S, false, PRICE, 0, NOW_S, true, 8, clock)
}

fun encs(fill: u8): vector<vector<u8>> { vector::tabulate!(4, |i| vector::tabulate!(128, |_| fill + (i as u8))) }

fun blobs(leaf: u256): vector<vector<u8>> {
    vector[vector::tabulate!(1024, |_| 1), vector::tabulate!(384, |_| 2), outer::fixture_for_testing(leaf)]
}

fun delivery(): vector<u256> { vector::tabulate!(15, |i| 20 + (i as u256)) }

/// The world after one action wrote LEAF.
fun with_leaf(): (Scenario, Clock, World) {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    write_leaf(&mut w, &clock);
    (sc, clock, w)
}

fun write_leaf(w: &mut World, clock: &Clock) {
    let r = reading(clock);
    let (st_root, root_l, root_c) = (w.book.root(), w.pool_l.root(), w.pool_c.root());
    w.book.imt_hint_for_testing(101);
    action::act_unverified_for_testing(
        &mut w.book, &mut w.pool_l, &mut w.pool_c, &w.m, &r, &w.cfg_l, &w.cfg_c, b"proof", st_root, 101, LEAF, root_l,
        vector[103, 104], vector[105, 106, 107, 108], encs(1), root_c, vector[109, 110], vector[111, 112, 113, 114],
        encs(5), delivery(), 150, PRICE, PRICE, PRICE, NOW_S, blobs(LEAF), clock,
    );
}

fun seal_pass(id: vector<u8>, viewer: address, role: u8): Membership {
    membership::mint_seal_for_testing(9, membership::seal_listing(object::id_from_bytes(id), viewer), role, NONCE)
}

fun member_pass(id: vector<u8>): Membership { seal_pass(id, ADMIN, membership::role_member()) }

fun words(xs: vector<u256>): vector<u8> {
    let mut out = vector[];
    xs.do!(|x| out.append(bcs::to_bytes(&x)));
    out
}

// ---- request read ----

fun read_request(w: &World, sc: &mut Scenario, id: vector<u8>, leaf: u256, nonce: u256, pass: Membership, root: u256, funds_ok: bool): vector<u8> {
    seal_policy::seal_approve_request_with_pass_for_testing(
        id, &w.book, leaf, &w.m, &w.pool_l, &w.cfg_l, nonce, pass, root, funds_ok, sc.ctx(),
    )
}

#[test]
fun a_member_with_funds_reads_the_request_of_a_written_leaf() {
    let (mut sc, clock, w) = with_leaf();
    let id = seal_policy::request_key_id(LEAF, object::id(&w.m));
    let root = w.pool_l.root();
    let publics = read_request(&w, &mut sc, id, LEAF, NONCE, member_pass(id), root, true);
    let seal = membership::seal_listing(object::id_from_bytes(id), ADMIN);
    let (lo, hi) = membership::funds_bind(&seal, NONCE);
    assert_eq!(publics, words(vector[root, w.cfg_l.commit(), lo, hi]));
    put(w, sc, clock);
}

#[test]
fun the_pass_binds_the_sender_of_the_read() {
    let (mut sc, clock, w) = with_leaf();
    sc.next_tx(@0xBEEF);
    let id = seal_policy::request_key_id(LEAF, object::id(&w.m));
    let root = w.pool_l.root();
    read_request(&w, &mut sc, id, LEAF, NONCE, seal_pass(id, @0xBEEF, membership::role_member()), root, true);
    put(w, sc, clock);
}

#[test]
fun request_key_id_is_the_tagged_hash_of_the_market_and_the_leaf() {
    let (market, other) = (object::id_from_address(@0xA), object::id_from_address(@0xB));
    let mut pre = b"ess4/req";
    let leaf = LEAF;
    pre.append(bcs::to_bytes(&market));
    pre.append(bcs::to_bytes(&leaf));
    assert_eq!(seal_policy::request_key_id(LEAF, market), sui::hash::blake2b256(&pre));
    assert!(seal_policy::request_key_id(LEAF, market) != seal_policy::request_key_id(LEAF, other));
    assert!(seal_policy::request_key_id(LEAF, market) != outer::keeper_key_id(LEAF));
}

#[test, expected_failure(abort_code = 47_070, location = essey_v4::seal_policy)]
fun request_id_of_another_leaf_aborts() {
    let (mut sc, clock, w) = with_leaf();
    let id = seal_policy::request_key_id(LEAF + 1, object::id(&w.m));
    let root = w.pool_l.root();
    read_request(&w, &mut sc, id, LEAF, NONCE, member_pass(id), root, true);
    put(w, sc, clock);
}

#[test, expected_failure(abort_code = 47_072, location = essey_v4::seal_policy)]
fun request_of_an_unwritten_leaf_aborts() {
    let (mut sc, clock, w) = with_leaf();
    let id = seal_policy::request_key_id(LEAF + 1, object::id(&w.m));
    let root = w.pool_l.root();
    read_request(&w, &mut sc, id, LEAF + 1, NONCE, member_pass(id), root, true);
    put(w, sc, clock);
}

#[test, expected_failure(abort_code = 47_071, location = essey_v4::seal_policy)]
fun request_read_at_nonce_zero_aborts() {
    let (mut sc, clock, w) = with_leaf();
    let id = seal_policy::request_key_id(LEAF, object::id(&w.m));
    let root = w.pool_l.root();
    read_request(&w, &mut sc, id, LEAF, 0, member_pass(id), root, true);
    put(w, sc, clock);
}

#[test, expected_failure(abort_code = 41_105, location = essey_v4_membership::membership)]
fun request_pass_of_another_viewer_aborts() {
    let (mut sc, clock, w) = with_leaf();
    let id = seal_policy::request_key_id(LEAF, object::id(&w.m));
    let root = w.pool_l.root();
    read_request(&w, &mut sc, id, LEAF, NONCE, seal_pass(id, @0xBAD, membership::role_member()), root, true);
    put(w, sc, clock);
}

#[test, expected_failure(abort_code = 41_105, location = essey_v4_membership::membership)]
fun request_pass_for_another_id_aborts() {
    let (mut sc, clock, w) = with_leaf();
    let id = seal_policy::request_key_id(LEAF, object::id(&w.m));
    let root = w.pool_l.root();
    read_request(&w, &mut sc, id, LEAF, NONCE, member_pass(outer::keeper_key_id(LEAF)), root, true);
    put(w, sc, clock);
}

#[test, expected_failure(abort_code = 41_108, location = essey_v4_membership::membership)]
fun request_keeper_pass_aborts() {
    let (mut sc, clock, w) = with_leaf();
    let id = seal_policy::request_key_id(LEAF, object::id(&w.m));
    let root = w.pool_l.root();
    read_request(&w, &mut sc, id, LEAF, NONCE, seal_pass(id, ADMIN, membership::role_keeper()), root, true);
    put(w, sc, clock);
}

#[test, expected_failure(abort_code = 47_074, location = essey_v4::seal_policy)]
fun request_funds_at_an_unknown_root_abort() {
    let (mut sc, clock, w) = with_leaf();
    let id = seal_policy::request_key_id(LEAF, object::id(&w.m));
    read_request(&w, &mut sc, id, LEAF, NONCE, member_pass(id), 12_345, true);
    put(w, sc, clock);
}

#[test, expected_failure(abort_code = 47_075, location = essey_v4::seal_policy)]
fun request_without_funds_aborts() {
    let (mut sc, clock, w) = with_leaf();
    let id = seal_policy::request_key_id(LEAF, object::id(&w.m));
    let root = w.pool_l.root();
    read_request(&w, &mut sc, id, LEAF, NONCE, member_pass(id), root, false);
    put(w, sc, clock);
}

#[test, expected_failure(abort_code = 47_073, location = essey_v4::seal_policy)]
fun request_funds_under_another_fee_config_abort() {
    let (mut sc, clock, w) = with_leaf();
    let World { book, pool_l, pool_c, m, cfg_l, cfg_c } = w;
    let fee_cap = sc.take_from_sender<FeeAdminCap>();
    let other = fee_config::create<TLOAN>(&fee_cap, 13, sc.ctx());
    sc.return_to_sender(fee_cap);
    ts::return_shared(cfg_l);
    sc.next_tx(ADMIN);
    let w = World { book, pool_l, pool_c, m, cfg_l: sc.take_shared_by_id(other), cfg_c };
    let id = seal_policy::request_key_id(LEAF, object::id(&w.m));
    let root = w.pool_l.root();
    read_request(&w, &mut sc, id, LEAF, NONCE, member_pass(id), root, true);
    put(w, sc, clock);
}

#[test, expected_failure(abort_code = 47_073, location = essey_v4::seal_policy)]
fun request_funds_in_a_pool_of_no_market_abort() {
    let (mut sc, clock, w) = with_leaf();
    let pool_cap = sc.take_from_sender<PoolAdminCap>();
    pool::new_for_testing<TLOAN>(&pool_cap, &w.cfg_l, 0, 6, sc.ctx());
    sc.return_to_sender(pool_cap);
    let World { book, pool_l, pool_c, m, cfg_l, cfg_c } = w;
    let mine = object::id(&pool_l);
    ts::return_shared(pool_l);
    let fresh = sc.next_tx(ADMIN).shared().filter!(|id| *id != mine);
    let other = sc.take_shared_by_id<Pool<TLOAN>>(fresh[0]);
    let w = World { book, pool_l: other, pool_c, m, cfg_l, cfg_c };
    let id = seal_policy::request_key_id(LEAF, object::id(&w.m));
    let root = w.pool_l.root();
    read_request(&w, &mut sc, id, LEAF, NONCE, member_pass(id), root, true);
    put(w, sc, clock);
}

/// B2 (2026-12-06): a funds proof in another market's loan pool, for the request this market's loan sealed.
#[test, expected_failure(abort_code = 47_070, location = essey_v4::seal_policy)]
fun request_funds_from_another_market_abort() {
    let (mut sc, _clock, w) = with_leaf();
    let id = seal_policy::request_key_id(LEAF, object::id(&w.m));
    let (m2, pool_l2) = other_market(&mut sc, &w);
    let root = pool_l2.root();
    seal_policy::seal_approve_request_with_pass_for_testing(
        id, &w.book, LEAF, &m2, &pool_l2, &w.cfg_c, NONCE, member_pass(id), root, true, sc.ctx(),
    );
    abort
}

/// A Market<TLOAN, TCOLL> on two fresh pools and its loan pool, a Pool<TCOLL> under `w.cfg_c`.
fun other_market(sc: &mut Scenario, w: &World): (Market<TLOAN, TCOLL>, Pool<TCOLL>) {
    let pool_cap = sc.take_from_sender<PoolAdminCap>();
    pool::new_for_testing<TCOLL>(&pool_cap, &w.cfg_c, 0, 9, sc.ctx());
    let pool_l2 = sc.next_tx(ADMIN).shared()[0];
    pool::new_for_testing<TLOAN>(&pool_cap, &w.cfg_l, 0, 6, sc.ctx());
    let pool_c2 = sc.next_tx(ADMIN).shared()[0];
    sc.return_to_sender(pool_cap);
    new_market(sc, pool_c2, pool_l2, true);
    sc.next_tx(ADMIN);
    (sc.take_shared<Market<TLOAN, TCOLL>>(), sc.take_shared_by_id<Pool<TCOLL>>(pool_l2))
}

// ---- keeper read ----

fun read_keeper(w: &World, sc: &mut Scenario, id: vector<u8>, st_root: u256, now_s: u64, nonce: u256, pass: Membership, proof_ok: bool, clock: &Clock): vector<u8> {
    read_keeper_at(w, sc, id, st_root, w.book.imt_root(), now_s, nonce, pass, proof_ok, clock)
}

fun read_keeper_at(w: &World, sc: &mut Scenario, id: vector<u8>, st_root: u256, imt_root: u256, now_s: u64, nonce: u256, pass: Membership, proof_ok: bool, clock: &Clock): vector<u8> {
    let r = reading(clock);
    seal_policy::seal_approve_keeper_read_with_pass_for_testing(
        id, &w.book, &w.pool_l, &w.pool_c, &w.m, &r, &w.cfg_l, &w.cfg_c, nonce, pass, proof_ok, st_root, READ_NULL,
        LEAF, w.pool_l.root(), vector[203, 204], vector[205, 206, 207, 208], encs(1), w.pool_c.root(),
        vector[209, 210], vector[211, 212, 213, 214], encs(5), delivery(), 250, PRICE, PRICE, PRICE, now_s,
        blobs(LEAF), imt_root, clock, sc.ctx(),
    )
}

fun want_ctx(w: &World, slot: u256, clock: &Clock): u256 {
    let r = reading(clock);
    let (kx, ky) = keeper_key::test_point();
    let h_dir = digests::dir(
        digests::venue(object::id(&w.m), object::id(&w.pool_l), object::id(&w.pool_c)),
        digests::prices(PRICE, PRICE, PRICE, &floor::floors(&r), 8),
        action::market_cfg(&w.m, &w.cfg_l, &w.cfg_c),
        w.m.ltv_limit(),
    );
    let ext = digests::ext(&encs(1), &encs(5), &blobs(LEAF));
    digests::ctx2(0, h_dir, NOW_S, action::grid_start_s(clock), ext, slot, kx, ky, 250, state_book::no_fault_root())
}

/// The publics are the entry's digests over the same inputs with `DOM_V4KREAD` in the slot, so a proof `act` would
/// take is no read and the reverse (`digest_kat_tests::keeper_read` pins that slot against the model). Nothing is
/// spent or written.
#[test]
fun a_member_proving_the_leaf_uncovered_reads_its_keeper_layer() {
    let (mut sc, clock, w) = with_leaf();
    let id = outer::keeper_key_id(LEAF);
    let st_root = w.book.root();
    let publics = read_keeper(&w, &mut sc, id, st_root, NOW_S, NONCE, member_pass(id), true, &clock);
    let want = digests::public_inputs_bytes(vector[
        READ_NULL,
        LEAF,
        digests::pool_rows(domains::dom_v4l(), w.pool_l.root(), &vector[203, 204], &vector[205, 206, 207, 208]),
        digests::pool_rows(domains::dom_v4c(), w.pool_c.root(), &vector[209, 210], &vector[211, 212, 213, 214]),
        digests::delivery(&delivery()),
        want_ctx(&w, domains::dom_v4kread(), &clock),
        st_root,
        w.book.imt_root(),
    ]);
    assert_eq!(publics, want);
    assert!(want_ctx(&w, domains::dom_v4kread(), &clock) != want_ctx(&w, 0, &clock));
    assert!(!w.book.is_spent(READ_NULL) && w.book.next_index() == 1);
    put(w, sc, clock);
}

/// Review r1 F-1: the read folds the empty fault root, so a `prove_fault` landing after the read's proof stales nothing.
#[test]
fun a_keeper_read_ignores_a_later_mark() {
    let (mut sc, clock, mut w) = with_leaf();
    let id = outer::keeper_key_id(LEAF);
    let st_root = w.book.root();
    let before = w.book.fault_root();
    outer::fault_plain_for_testing(&mut w.book, LEAF, option::none());
    assert!(w.book.fault_root() != before);
    let publics = read_keeper(&w, &mut sc, id, st_root, NOW_S, NONCE, member_pass(id), true, &clock);
    let got = vector::tabulate!(32, |i| publics[5 * 32 + i]);
    assert_eq!(got, bcs::to_bytes(&want_ctx(&w, domains::dom_v4kread(), &clock)));
    put(w, sc, clock);
}

#[test, expected_failure(abort_code = 47_070, location = essey_v4::seal_policy)]
fun keeper_id_of_another_leaf_aborts() {
    let (mut sc, clock, w) = with_leaf();
    let id = outer::keeper_key_id(LEAF + 1);
    let st_root = w.book.root();
    read_keeper(&w, &mut sc, id, st_root, NOW_S, NONCE, member_pass(id), true, &clock);
    put(w, sc, clock);
}

#[test, expected_failure(abort_code = 47_071, location = essey_v4::seal_policy)]
fun keeper_read_at_nonce_zero_aborts() {
    let (mut sc, clock, w) = with_leaf();
    let id = outer::keeper_key_id(LEAF);
    let st_root = w.book.root();
    read_keeper(&w, &mut sc, id, st_root, NOW_S, 0, member_pass(id), true, &clock);
    put(w, sc, clock);
}

#[test, expected_failure(abort_code = 41_105, location = essey_v4_membership::membership)]
fun keeper_pass_of_another_viewer_aborts() {
    let (mut sc, clock, w) = with_leaf();
    let id = outer::keeper_key_id(LEAF);
    let st_root = w.book.root();
    let pass = seal_pass(id, @0xBAD, membership::role_member());
    read_keeper(&w, &mut sc, id, st_root, NOW_S, NONCE, pass, true, &clock);
    put(w, sc, clock);
}

#[test, expected_failure(abort_code = 41_105, location = essey_v4_membership::membership)]
fun keeper_pass_for_another_id_aborts() {
    let (mut sc, clock, w) = with_leaf();
    let id = outer::keeper_key_id(LEAF);
    let st_root = w.book.root();
    let pass = member_pass(seal_policy::request_key_id(LEAF, object::id(&w.m)));
    read_keeper(&w, &mut sc, id, st_root, NOW_S, NONCE, pass, true, &clock);
    put(w, sc, clock);
}

#[test, expected_failure(abort_code = 41_108, location = essey_v4_membership::membership)]
fun keeper_role_pass_aborts() {
    let (mut sc, clock, w) = with_leaf();
    let id = outer::keeper_key_id(LEAF);
    let st_root = w.book.root();
    let pass = seal_pass(id, ADMIN, membership::role_keeper());
    read_keeper(&w, &mut sc, id, st_root, NOW_S, NONCE, pass, true, &clock);
    put(w, sc, clock);
}

#[test, expected_failure(abort_code = 47_074, location = essey_v4::seal_policy)]
fun keeper_read_under_an_unknown_root_aborts() {
    let (mut sc, clock, w) = with_leaf();
    let id = outer::keeper_key_id(LEAF);
    read_keeper(&w, &mut sc, id, 12_345, NOW_S, NONCE, member_pass(id), true, &clock);
    put(w, sc, clock);
}

#[test, expected_failure(abort_code = 47_076, location = essey_v4::seal_policy)]
fun keeper_read_with_a_failing_proof_aborts() {
    let (mut sc, clock, w) = with_leaf();
    let id = outer::keeper_key_id(LEAF);
    let st_root = w.book.root();
    read_keeper(&w, &mut sc, id, st_root, NOW_S, NONCE, member_pass(id), false, &clock);
    put(w, sc, clock);
}

/// The read runs the entry's input checks (`action::checked_publics`), the time window among them.
#[test, expected_failure(abort_code = 47_054, location = essey_v4::action)]
fun keeper_read_with_a_stale_now_aborts() {
    let (mut sc, clock, w) = with_leaf();
    let id = outer::keeper_key_id(LEAF);
    let st_root = w.book.root();
    read_keeper(&w, &mut sc, id, st_root, NOW_S - 135, NONCE, member_pass(id), true, &clock);
    put(w, sc, clock);
}

#[test, expected_failure(abort_code = 47_016, location = essey_v4::state_book)]
fun a_book_migrated_past_this_code_refuses_a_request_read() {
    let (mut sc, clock, mut w) = with_leaf();
    state_book::set_version_for_testing(&mut w.book, 2);
    let id = seal_policy::request_key_id(LEAF, object::id(&w.m));
    let root = w.pool_l.root();
    read_request(&w, &mut sc, id, LEAF, NONCE, member_pass(id), root, true);
    put(w, sc, clock);
}

#[test, expected_failure(abort_code = 47_016, location = essey_v4::state_book)]
fun a_book_migrated_past_this_code_refuses_a_keeper_read() {
    let (mut sc, clock, mut w) = with_leaf();
    state_book::set_version_for_testing(&mut w.book, 2);
    let id = outer::keeper_key_id(LEAF);
    let st_root = w.book.root();
    read_keeper(&w, &mut sc, id, st_root, NOW_S, NONCE, member_pass(id), true, &clock);
    put(w, sc, clock);
}

/// The proof's imtRoot is the publics' eighth word, and any root still in the book's ring of 8 opens: a read proved
/// before later actions lands, and one proved 8 inserts back does not (the next test).
#[test]
fun a_keeper_read_takes_an_imt_root_seven_inserts_old() {
    let (mut sc, clock, mut w) = with_leaf();
    let id = outer::keeper_key_id(LEAF);
    let (st_root, old) = (w.book.root(), w.book.imt_root());
    7u256.do!(|i| w.book.imt_insert_for_testing(1_000 + i));
    assert!(w.book.imt_root() != old);
    let publics = read_keeper_at(&w, &mut sc, id, st_root, old, NOW_S, NONCE, member_pass(id), true, &clock);
    let got = vector::tabulate!(32, |i| publics[7 * 32 + i]);
    assert_eq!(got, bcs::to_bytes(&old));
    put(w, sc, clock);
}

#[test, expected_failure(abort_code = 47_077, location = essey_v4::seal_policy)]
fun a_keeper_read_under_an_imt_root_eight_inserts_old_aborts() {
    let (mut sc, clock, mut w) = with_leaf();
    let id = outer::keeper_key_id(LEAF);
    let (st_root, old) = (w.book.root(), w.book.imt_root());
    8u256.do!(|i| w.book.imt_insert_for_testing(1_000 + i));
    read_keeper_at(&w, &mut sc, id, st_root, old, NOW_S, NONCE, member_pass(id), true, &clock);
    put(w, sc, clock);
}

#[test, expected_failure(abort_code = 47_077, location = essey_v4::seal_policy)]
fun keeper_read_under_an_unknown_imt_root_aborts() {
    let (mut sc, clock, w) = with_leaf();
    let id = outer::keeper_key_id(LEAF);
    let st_root = w.book.root();
    read_keeper_at(&w, &mut sc, id, st_root, 12_345, NOW_S, NONCE, member_pass(id), true, &clock);
    put(w, sc, clock);
}

/// The value every action folds: the ring's unused slots hold 0, and no read verifies there.
#[test, expected_failure(abort_code = 47_077, location = essey_v4::seal_policy)]
fun keeper_read_under_imt_root_zero_aborts() {
    let (mut sc, clock, w) = with_leaf();
    let id = outer::keeper_key_id(LEAF);
    let st_root = w.book.root();
    read_keeper_at(&w, &mut sc, id, st_root, 0, NOW_S, NONCE, member_pass(id), true, &clock);
    put(w, sc, clock);
}
