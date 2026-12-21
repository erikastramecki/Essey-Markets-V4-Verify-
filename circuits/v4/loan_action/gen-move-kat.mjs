// node circuits/v4/loan_action/gen-move-kat.mjs [--want-from <dir of la.public.<action>.json>] > <file>.move
// Every gen-inputs.mjs input goes through the Move entry (`act_unverified_for_testing`) in the world it was made for,
// and the eight publics Move builds must be the model's. With --want-from they must be the circuit's instead: the
// server's proved publics, so one `sui move test` run is the three-way check circuit = Move, beside crosscheck's
// circuit = model (2026-12-05-B §3.5 (b)).

import { readFileSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import {
  BLOB_LENS,
  CLOCK_S,
  DECIMALS,
  ENC_FILL,
  EXPO,
  FEE_COMMITS,
  MARKET,
  OTHER_SPENT,
  PAIR_ACTIONS,
  WORLD_IDS,
  buildAll,
} from "./gen-inputs.mjs";
import { ACTIONS, PUBLICS, R, extOf, innerBytes, publicsOf, stateTreeRoot, venueOf } from "./ref.mjs";

const FAULT_CASE = "settle";

export const VENUE_IDS = [
  "0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
  "0x30644e72e131a029b85045b68181585d2833e84879b9709143e1f593f0000001",
  "0x0000000000000000000000000000000000000000000000000000000000001234",
];
const EXT_FIXTURE = { encsL: [0x11, 0x22, 0x33, 0x44], encsC: [0x55, 0x66, 0x77, 0x88], blobs: [1, 2, 3] };

const vec = (xs, indent = "        ") =>
  xs.length ? `vector[\n${xs.map((x) => `${indent}    ${x},`).join("\n")}\n${indent}]` : "vector[]";
const fills = (bytes, lens) => bytes.map((b, i) => `vector::tabulate!(${lens[i]}, |_| ${b}u8)`);

function extFixture() {
  const fill = (len) => (b) => new Uint8Array(len).fill(b);
  return extOf(
    EXT_FIXTURE.encsL.map(fill(128)),
    EXT_FIXTURE.encsC.map(fill(128)),
    EXT_FIXTURE.blobs.map((b, i) => fill(BLOB_LENS[i])(b)),
  );
}

/** The eight publics a KAT must match: the model's, or with `wantFrom` the circuit's proved ones. */
function wantOf(action, publics, wantFrom) {
  if (!wantFrom) return PUBLICS.map((k) => publics[k]);
  const proved = JSON.parse(readFileSync(join(wantFrom, `la.public.${action}.json`), "utf8"));
  if (proved.length !== PUBLICS.length) throw new Error(`${action}: ${proved.length} publics`);
  return proved.map(BigInt);
}

async function katArgs(action, { input, scene }, wantFrom) {
  const { publics, call } = await publicsOf(input);
  const want = wantOf(action, publics, wantFrom);
  const head = [input.stRoot, publics.stNull, publics.stLeaf, input.rootL, input.rootC];
  const prices = [input.pDown, input.pUpSpot, input.pUpEma, input.now_s, call.h1, input.faultRoot];
  return [
    `${scene.reading.spot}`,
    `${scene.reading.ema}`,
    vec(scene.pairL),
    vec(scene.pairC),
    `${scene.oldLeaf}`,
    vec([...head, ...prices]),
    vec([...call.nullsL, ...call.leavesL]),
    vec([...call.nullsC, ...call.leavesC]),
    vec(call.delivery),
    vec(want),
  ];
}

async function actionTest(action, made, wantFrom) {
  const args = await katArgs(action, made, wantFrom);
  const call_ = (run) => `${run}(\n        ${args.join(",\n        ")},\n    )`;
  if (action === "keeper_read") {
    const spent = `${vec(OTHER_SPENT.map(String))}`;
    const read = `kat_keeper_read(\n        ${[...args.slice(0, -1), spent, args.at(-1)].join(",\n        ")},\n    )`;
    return `#[test]\nfun ${action}() {\n    ${read};\n}`;
  }
  if (action !== FAULT_CASE)
    return `#[test]\nfun ${action}() {\n    let (sc, clock, w) = ${call_("kat")};\n    put(w, sc, clock);\n}`;
  return `fun ${action}_acted(): (Scenario, Clock, World) {\n    ${call_("kat")}\n}

#[test]\nfun ${action}() {\n    let (sc, clock, w) = ${action}_acted();\n    put(w, sc, clock);\n}`;
}

/** The same case through `act_pair` at dir 0; FAULT's is in faultTests, after a one-market settle. */
async function pairTest(action, made, wantFrom) {
  const args = await katArgs(`pair_${action}`, made, wantFrom);
  return `#[test]\nfun pair_${action}() {\n    kat_pair(\n        ${args.join(",\n        ")},\n    );\n}`;
}

/** Condition (f) of the 2026-12-05 design decision §2.2 on FAULT_CASE's stored outer layer, judged on the plaintext a release gives. */
async function faultTests({ input }, fault, pairFault, wantFrom) {
  const { publics, call } = await publicsOf(input);
  const [spot, ema, , , , faultCall, l, c, d, want] = await katArgs("fault", fault, wantFrom);
  const [, , , , , pairCall, pl, pc, pd, pairWant] = await katArgs("pair_fault", pairFault, wantFrom);
  const faultRoot = await stateTreeRoot([publics.stLeaf]);
  const honest = innerBytes(call.c1);
  const nonCanonical = innerBytes([call.c1[0] + R, ...call.c1.slice(1)]);
  return `const C1: vector<u8> = x"${hex([...honest])}";
/// c1 with its first word plus r: the same field element, not the canonical bytes.
const C1_NON_CANONICAL: vector<u8> = x"${hex([...nonCanonical])}";
const LEAF: u256 = ${publics.stLeaf};

fun faulted_after(plain: Option<vector<u8>>): bool {
    let (sc, clock, mut w) = ${FAULT_CASE}_acted();
    outer::fault_plain_for_testing(&mut w.book, LEAF, plain);
    let faulted = w.book.is_faulted(LEAF);
    assert_eq!(event::events_by_type<OuterFaulted>().length(), if (faulted) 1 else 0);
    put(w, sc, clock);
    faulted
}

#[test, expected_failure(abort_code = 47_062, location = essey_v4::outer)]
fun honest_outer_layer_is_no_fault() {
    faulted_after(option::some(C1));
}

#[test]
fun planted_outer_layer_is_a_fault() {
    let mut planted = C1;
    *&mut planted[1087] = planted[1087] ^ 1;
    assert!(faulted_after(option::some(planted)));
}

#[test]
fun non_canonical_word_is_a_fault() {
    assert!(faulted_after(option::some(C1_NON_CANONICAL)));
}

#[test]
fun short_plaintext_is_a_fault() {
    let mut short = C1;
    short.pop_back();
    assert!(faulted_after(option::some(short)));
}

#[test]
fun undecryptable_outer_layer_is_a_fault() {
    assert!(faulted_after(option::none()));
}

#[test, expected_failure(abort_code = 47_063, location = essey_v4::outer)]
fun second_fault_on_a_leaf_aborts() {
    let (sc, clock, mut w) = ${FAULT_CASE}_acted();
    outer::fault_plain_for_testing(&mut w.book, LEAF, option::none());
    outer::fault_plain_for_testing(&mut w.book, LEAF, option::none());
    put(w, sc, clock);
}

/// FAULT (2026-12-05-B §2 item 11) on LEAF proved for the one-market \`act\` (dir 1): call, rows, publics.
fun fault_case(): (vector<u256>, vector<u256>, vector<u256>, vector<u256>, vector<u256>) {
    (
        ${[faultCall, l, c, d, want].join(",\n        ")},
    )
}

/// The same FAULT proved for \`act_pair\` (dir 0), under the fault root of LEAF alone.
fun pair_fault_case(): (vector<u256>, vector<u256>, vector<u256>, vector<u256>, vector<u256>) {
    (
        ${[pairCall, pl, pc, pd, pairWant].join(",\n        ")},
    )
}

fun liquidate_fault(w: &mut World, clock: &Clock): u256 {
    let (call, l, c, d, want) = pair_fault_case();
    let r = reading(${spot}, ${ema}, clock);
    assert_eq!(enter_pair(w, &r, &call, &l, &c, d, clock), digests::public_inputs_bytes(want));
    want[0]
}

fun planted(): Option<vector<u8>> {
    let mut p = C1;
    *&mut p[1087] = p[1087] ^ 1;
    option::some(p)
}

/// P2.1: \`mark_faulted\` appends LEAF to the fault tree; \`act_pair\` takes any root of its ring.
#[test]
fun a_marked_leaf_joins_the_fault_tree() {
    let (sc, clock, mut w) = ${FAULT_CASE}_acted();
    let empty = state_book::no_fault_root();
    assert_eq!(w.book.fault_root(), empty);
    let tree = state_tree::new();
    assert_eq!(empty, tree.root());
    destroy(tree);
    outer::fault_plain_for_testing(&mut w.book, LEAF, planted());
    assert_eq!(w.book.fault_root(), ${faultRoot});
    assert!(w.book.is_known_fault_root(${faultRoot}) && w.book.is_known_fault_root(empty));
    assert!(!w.book.is_known_fault_root(LEAF));
    put(w, sc, clock);
}

/// P2.1, P2.2: a loan settled through \`act\` faults through \`act_pair\` across the switch, writes a fresh pad leaf
/// and emits an \`Acted2\`.
#[test]
fun planted_fault_is_liquidated() {
    let (sc, clock, mut w) = ${FAULT_CASE}_acted();
    outer::fault_plain_for_testing(&mut w.book, LEAF, planted());
    let (pool_l, pool_c, next) = (w.pool_l.next_index(), w.pool_c.next_index(), w.book.next_index());
    let null = liquidate_fault(&mut w, &clock);
    assert!(w.book.is_spent(null));
    assert_eq!(w.pool_l.next_index(), pool_l + 4);
    assert_eq!(w.pool_c.next_index(), pool_c + 4);
    assert_eq!(w.book.next_index(), next + 1);
    let events = event::events_by_type<Acted2>();
    assert_eq!(events.length(), 1);
    let (st_null, st_leaf, _, _, _, _, _, _) = events[0].acted2_parts();
    assert_eq!(st_null, null);
    assert!(st_leaf != LEAF && w.book.has_leaf(st_leaf));
    put(w, sc, clock);
}

/// Review r1 F-1: \`act\` folds the empty fault root, so even on a marked leaf a FAULT proof never verifies there.
#[test]
fun a_fault_proof_never_verifies_through_act() {
    let (sc, clock, mut w) = ${FAULT_CASE}_acted();
    outer::fault_plain_for_testing(&mut w.book, LEAF, planted());
    let (call, l, c, d, want) = fault_case();
    let r = reading(${spot}, ${ema}, &clock);
    let mut entry = want;
    *&mut entry[5] = ctx_in_slot(&w, &r, &call, 0, &clock);
    assert!(entry[5] != want[5]);
    assert_eq!(enter(&mut w, &r, &call, &l, &c, d, &clock), digests::public_inputs_bytes(entry));
    put(w, sc, clock);
}

/// An honest outer layer was never marked, so the FAULT proof's fault root was never in the ring.
#[test, expected_failure(abort_code = 47_091, location = essey_v4::action)]
fun honest_outer_layer_leaves_the_fault_root_unknown() {
    let (sc, clock, mut w) = ${FAULT_CASE}_acted();
    liquidate_fault(&mut w, &clock);
    put(w, sc, clock);
}

/// The fault nullifier is the one any spend of LEAF publishes: the borrower cannot move the loan on afterwards.
#[test, expected_failure(abort_code = 47_011, location = essey_v4::state_book)]
fun a_liquidated_leaf_is_never_spent_again() {
    let (sc, clock, mut w) = ${FAULT_CASE}_acted();
    outer::fault_plain_for_testing(&mut w.book, LEAF, planted());
    liquidate_fault(&mut w, &clock);
    let (mut call, l, c, d, _) = pair_fault_case();
    *&mut call[2] = 1;
    let r = reading(${spot}, ${ema}, &clock);
    enter_pair(&mut w, &r, &call, &l, &c, d, &clock);
    put(w, sc, clock);
}`;
}

export async function moveKat({ wantFrom } = {}) {
  const all = await buildAll();
  const tests = [];
  for (const action of ACTIONS.filter((a) => a !== "fault"))
    tests.push(await actionTest(action, all.cases[action], wantFrom));
  for (const action of PAIR_ACTIONS.filter((a) => a !== "fault"))
    tests.push(await pairTest(action, all.pair[action], wantFrom));
  const leaves = ["settle", "repay", "release"].map((a) => all.cases[a].scene.oldLeaf);
  return `// Generated by circuits/v4/loan_action/gen-move-kat.mjs: gen-inputs.mjs inputs, the model's publics (ref.mjs).
#[test_only]
module essey_v4::digest_kat_tests;

use essey_v3_config::fee_config::{Self, FeeAdminCap, FeeConfig};
use essey_v3_market::market::{Self, Market, MarketAdminCap, Registry};
use essey_v3_market::price::{Self, Reading};
use essey_v4::action::{Self, Acted, Acted2, LoanW4};
use essey_v4::digests;
use essey_v4::floor;
use essey_v4::keeper_key;
use essey_v4::outer::{Self, OuterFaulted};
use essey_v4::seal_policy;
use essey_v4::state_book::{Self, StateBook};
use essey_v4::state_tree;
use essey_v4::tcoll::TCOLL;
use essey_v4::tloan::TLOAN;
use essey_v4_membership::membership;
use essey_v4_pool::pool::{Self, Pool, PoolAdminCap};
use std::unit_test::{assert_eq, destroy};
use sui::clock::{Self, Clock};
use sui::coin_registry;
use sui::event;
use sui::test_scenario::{Self as ts, Scenario};
use sui::test_utils::create_one_time_witness;

public struct TestOracle has drop {}

public struct World {
    book: StateBook,
    pool_l: Pool<TLOAN>,
    pool_c: Pool<TCOLL>,
    m: Market<TCOLL, TLOAN>,
    m_ba: Market<TLOAN, TCOLL>,
    cfg_l: FeeConfig<TLOAN>,
    cfg_c: FeeConfig<TCOLL>,
}

const ADMIN: address = @0xA11CE;
const CLOCK_S: u64 = ${CLOCK_S};
const FEE_COMMIT_L: u256 = ${FEE_COMMITS.l};
const FEE_COMMIT_C: u256 = ${FEE_COMMITS.c};

#[allow(deprecated_usage)]
fun begin(): (Scenario, Clock) {
    let mut sc = ts::begin(ADMIN);
    let mut clock = clock::create_for_testing(sc.ctx());
    clock.set_for_testing(CLOCK_S * 1000);
    fee_config::init_for_testing(sc.ctx());
    pool::init_for_testing(sc.ctx());
    market::init_for_testing(sc.ctx());
    state_book::init_for_testing(sc.ctx());
    sc.next_tx(ADMIN);
    let fee_cap = sc.take_from_sender<FeeAdminCap>();
    let pool_cap = sc.take_from_sender<PoolAdminCap>();
    let cfg_l_id = fee_config::create<TLOAN>(&fee_cap, FEE_COMMIT_L, sc.ctx());
    let cfg_c_id = fee_config::create<TCOLL>(&fee_cap, FEE_COMMIT_C, sc.ctx());
    sc.next_tx(ADMIN);
    let cfg_l = sc.take_shared_by_id<FeeConfig<TLOAN>>(cfg_l_id);
    let cfg_c = sc.take_shared_by_id<FeeConfig<TCOLL>>(cfg_c_id);
    pool::new_for_testing<TLOAN>(&pool_cap, &cfg_l, 0, ${DECIMALS.l_dec}, sc.ctx());
    pool::new_for_testing<TCOLL>(&pool_cap, &cfg_c, 0, ${DECIMALS.c_dec}, sc.ctx());
    ts::return_shared(cfg_l);
    ts::return_shared(cfg_c);
    sc.next_tx(ADMIN);
    let mut pool_l = sc.take_shared<Pool<TLOAN>>();
    let mut pool_c = sc.take_shared<Pool<TCOLL>>();
    pool::allow_room<TLOAN, LoanW4>(&pool_cap, &mut pool_l);
    pool::allow_room<TCOLL, LoanW4>(&pool_cap, &mut pool_c);
    new_market(&mut sc, object::id(&pool_c), object::id(&pool_l));
    ts::return_shared(pool_l);
    ts::return_shared(pool_c);
    sc.return_to_sender(fee_cap);
    sc.return_to_sender(pool_cap);
    sc.next_tx(ADMIN);
    (sc, clock)
}

fun new_market(sc: &mut Scenario, pool_c: ID, pool_l: ID) {
    let cap = sc.take_from_sender<MarketAdminCap>();
    let mut registry = sc.take_shared<Registry>();
    let (i1, c1) = coin_registry::new_currency_with_otw(
        create_one_time_witness<TCOLL>(), ${DECIMALS.c_dec}, b"TCOLL".to_string(), b"c".to_string(), b"".to_string(),
        b"".to_string(), sc.ctx(),
    );
    let (tcoll, m1) = coin_registry::finalize_unwrap_for_testing(i1, sc.ctx());
    let (i2, c2) = coin_registry::new_currency_with_otw(
        create_one_time_witness<TLOAN>(), ${DECIMALS.l_dec}, b"TLOAN".to_string(), b"l".to_string(), b"".to_string(),
        b"".to_string(), sc.ctx(),
    );
    let (tloan, m2) = coin_registry::finalize_unwrap_for_testing(i2, sc.ctx());
    market::create<TCOLL, TLOAN, TestOracle>(
        &cap, &mut registry, &tcoll, &tloan, object::id_from_address(@0xFEED), pool_c, pool_l, ${MARKET.ltv_bps},
        ${MARKET.liq_bps}, ${MARKET.bonus_bps}, ${MARKET.keeper_liq_bps}, ${MARKET.keeper_default_bps}, sc.ctx(),
    );
    market::create<TLOAN, TCOLL, TestOracle>(
        &cap, &mut registry, &tloan, &tcoll, object::id_from_address(@0xFEED), pool_l, pool_c, ${MARKET.ltv_bps},
        ${MARKET.liq_bps}, ${MARKET.bonus_bps}, ${MARKET.keeper_liq_bps}, ${MARKET.keeper_default_bps}, sc.ctx(),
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
    World { book: sc.take_shared(), pool_l, pool_c, m, m_ba: sc.take_shared(), cfg_l, cfg_c }
}

#[allow(deprecated_usage)]
fun put(w: World, sc: Scenario, clock: Clock) {
    let World { book, pool_l, pool_c, m, m_ba, cfg_l, cfg_c } = w;
    ts::return_shared(book);
    ts::return_shared(pool_l);
    ts::return_shared(pool_c);
    ts::return_shared(m);
    ts::return_shared(m_ba);
    ts::return_shared(cfg_l);
    ts::return_shared(cfg_c);
    clock.destroy_for_testing();
    sc.end();
}

fun reading(spot: u64, ema: u64, clock: &Clock): Reading {
    let feed = object::id_from_address(@0xFEED);
    price::new(TestOracle {}, feed, false, spot, 0, CLOCK_S, false, ema, 0, CLOCK_S, true, ${EXPO}, clock)
}

fun encs(fill: vector<u8>): vector<vector<u8>> { fill.map!(|b| vector::tabulate!(128, |_| b)) }

fun blobs(leaf: u256): vector<vector<u8>> {
    vector[${fills(ENC_FILL.blobs, BLOB_LENS).join(", ")}, outer::fixture_for_testing(leaf)]
}

/// The world with the old leaf in the state book and each pool's pair at indices 0 and 1, as the input's paths say.
fun stand_up(pair_l: vector<u256>, pair_c: vector<u256>, old_leaf: u256): (Scenario, Clock, World) {
    let (sc, clock) = begin();
    let mut w = take(&sc);
    if (!pair_l.is_empty()) pool::insert_into_tree_0_for_testing(&mut w.pool_l, pair_l[0], pair_l[1]);
    if (!pair_c.is_empty()) pool::insert_into_tree_0_for_testing(&mut w.pool_c, pair_c[0], pair_c[1]);
    w.book.append_for_testing(old_leaf);
    (sc, clock, w)
}

/// call: [st_root, st_null, st_leaf, root_l, root_c, p_down, p_up_spot, p_up_ema, now_s, h1, fault_root]; l, c: [n0,
/// n1, leaf0..3]. The one-market entry takes no fault root: it folds the empty one.
fun enter(
    w: &mut World,
    r: &Reading,
    call: &vector<u256>,
    l: &vector<u256>,
    c: &vector<u256>,
    d: vector<u256>,
    clock: &Clock,
): vector<u8> {
    w.book.imt_hint_for_testing(call[1]);
    action::act_unverified_for_testing(
        &mut w.book, &mut w.pool_l, &mut w.pool_c, &w.m, r, &w.cfg_l, &w.cfg_c, b"proof", call[0], call[1], call[2],
        call[3], rows(l, 0, 2), rows(l, 2, 4), encs(x"${hex(ENC_FILL.l)}"), call[4], rows(c, 0, 2), rows(c, 2, 4),
        encs(x"${hex(ENC_FILL.c)}"), d, call[9], call[5] as u64, call[6] as u64, call[7] as u64, call[8] as u64,
        blobs(call[2]), clock,
    )
}

fun rows(v: &vector<u256>, from: u64, n: u64): vector<u256> { vector::tabulate!(n, |i| v[from + i]) }

fun kat(
    spot: u64,
    ema: u64,
    pair_l: vector<u256>,
    pair_c: vector<u256>,
    old_leaf: u256,
    call: vector<u256>,
    l: vector<u256>,
    c: vector<u256>,
    d: vector<u256>,
    want: vector<u256>,
): (Scenario, Clock, World) {
    let (sc, clock, mut w) = stand_up(pair_l, pair_c, old_leaf);
    let r = reading(spot, ema, &clock);
    let publics = enter(&mut w, &r, &call, &l, &c, d, &clock);
    assert_eq!(publics, digests::public_inputs_bytes(want));
    (sc, clock, w)
}

/// KEEPER_READ: the Seal policy over the book whose spent IMT holds \`spent\` gives the model's eight publics; the
/// entry builds hCtx with slot 0 and imtRoot 0, and so refuses the proof.
fun kat_keeper_read(
    spot: u64,
    ema: u64,
    pair_l: vector<u256>,
    pair_c: vector<u256>,
    old_leaf: u256,
    call: vector<u256>,
    l: vector<u256>,
    c: vector<u256>,
    d: vector<u256>,
    spent: vector<u256>,
    want: vector<u256>,
) {
    let (mut sc, clock, mut w) = stand_up(pair_l, pair_c, old_leaf);
    spent.do!(|x| w.book.imt_insert_for_testing(x));
    assert_eq!(w.book.imt_root(), want[7]);
    let r = reading(spot, ema, &clock);
    let id = outer::keeper_key_id(call[2]);
    let pass = membership::mint_seal_for_testing(
        9, membership::seal_listing(object::id_from_bytes(id), ADMIN), membership::role_member(), 77,
    );
    let read = seal_policy::seal_approve_keeper_read_with_pass_for_testing(
        id, &w.book, &w.pool_l, &w.pool_c, &w.m, &r, &w.cfg_l, &w.cfg_c, 77, pass, true, call[0], call[1], call[2],
        call[3], rows(&l, 0, 2), rows(&l, 2, 4), encs(x"${hex(ENC_FILL.l)}"), call[4], rows(&c, 0, 2), rows(&c, 2, 4),
        encs(x"${hex(ENC_FILL.c)}"), d, call[9], call[5] as u64, call[6] as u64, call[7] as u64, call[8] as u64,
        blobs(call[2]), want[7], &clock, sc.ctx(),
    );
    assert_eq!(read, digests::public_inputs_bytes(want));
    let mut entry = want;
    *&mut entry[5] = ctx_in_slot(&w, &r, &call, 0, &clock);
    *&mut entry[7] = 0;
    assert!(entry[5] != want[5] && want[7] != 0);
    let publics = enter(&mut w, &r, &call, &l, &c, d, &clock);
    assert_eq!(publics, digests::public_inputs_bytes(entry));
    put(w, sc, clock);
}

fun ctx_in_slot(w: &World, r: &Reading, call: &vector<u256>, slot: u256, clock: &Clock): u256 {
    let (kx, ky) = keeper_key::test_point();
    let h_dir = digests::dir(
        digests::venue(object::id(&w.m), object::id(&w.pool_l), object::id(&w.pool_c)),
        digests::prices(call[5] as u64, call[6] as u64, call[7] as u64, &floor::floors(r), r.expo()),
        action::market_cfg(&w.m, &w.cfg_l, &w.cfg_c),
        w.m.ltv_limit(),
    );
    digests::ctx2(
        0,
        h_dir,
        call[8] as u64,
        action::grid_start_s(clock),
        digests::ext(&encs(x"${hex(ENC_FILL.l)}"), &encs(x"${hex(ENC_FILL.c)}"), &blobs(call[2])),
        slot,
        kx,
        ky,
        call[9],
        state_book::no_fault_root(),
    )
}

/// \`act_pair<TCOLL, TLOAN>\`: the world's market is m_ab, so pool A is pool C and slot 2 holds the C rows.
fun enter_pair(
    w: &mut World,
    r: &Reading,
    call: &vector<u256>,
    l: &vector<u256>,
    c: &vector<u256>,
    d: vector<u256>,
    clock: &Clock,
): vector<u8> {
    let prices = vector[call[5] as u64, call[6] as u64, call[7] as u64];
    w.book.imt_hint_for_testing(call[1]);
    action::act_pair_unverified_for_testing(
        &mut w.book, &mut w.pool_c, &mut w.pool_l, &w.m, &w.m_ba, r, r, &w.cfg_c, &w.cfg_l, b"proof", call[0],
        call[10], call[1], call[2], call[4], rows(c, 0, 2), rows(c, 2, 4), encs(x"${hex(ENC_FILL.c)}"), call[3],
        rows(l, 0, 2), rows(l, 2, 4), encs(x"${hex(ENC_FILL.l)}"), d, call[9], prices, prices, call[8] as u64,
        blobs(call[2]), clock,
    )
}

fun kat_pair(
    spot: u64,
    ema: u64,
    pair_l: vector<u256>,
    pair_c: vector<u256>,
    old_leaf: u256,
    call: vector<u256>,
    l: vector<u256>,
    c: vector<u256>,
    d: vector<u256>,
    want: vector<u256>,
) {
    let (sc, clock, mut w) = stand_up(pair_l, pair_c, old_leaf);
    let r = reading(spot, ema, &clock);
    let publics = enter_pair(&mut w, &r, &call, &l, &c, d, &clock);
    assert_eq!(publics, digests::public_inputs_bytes(want));
    let events = event::events_by_type<Acted2>();
    assert_eq!(events.length(), 1);
    let (st_null, st_leaf, _, pool_a, pool_b, _, _, _) = events[0].acted2_parts();
    assert_eq!(st_null, call[1]);
    assert_eq!(st_leaf, call[2]);
    assert_eq!(pool_a, object::id(&w.pool_c));
    assert_eq!(pool_b, object::id(&w.pool_l));
    assert_eq!(event::events_by_type<Acted>().length(), 0);
    put(w, sc, clock);
}

#[test]
fun world_ids() {
    let (sc, clock, w) = stand_up(vector[], vector[], 1);
    assert_eq!(object::id(&w.m), object::id_from_address(@${WORLD_IDS.market}));
    assert_eq!(object::id(&w.m_ba), object::id_from_address(@${WORLD_IDS.marketBA}));
    assert_eq!(object::id(&w.pool_l), object::id_from_address(@${WORLD_IDS.poolL}));
    assert_eq!(object::id(&w.pool_c), object::id_from_address(@${WORLD_IDS.poolC}));
    assert_eq!(
        digests::venue(object::id(&w.m), object::id(&w.pool_l), object::id(&w.pool_c)),
        ${await venueOf(WORLD_IDS.market, WORLD_IDS.poolL, WORLD_IDS.poolC)},
    );
    put(w, sc, clock);
}

${tests.join("\n\n")}

${await faultTests(all.cases[FAULT_CASE], all.cases.fault, all.pair.fault, wantFrom)}

#[test]
fun venue_reduces_each_id() {
    let market = object::id_from_address(@${VENUE_IDS[0]});
    let pool_l = object::id_from_address(@${VENUE_IDS[1]});
    let pool_c = object::id_from_address(@${VENUE_IDS[2]});
    assert_eq!(digests::venue(market, pool_l, pool_c), ${await venueOf(...VENUE_IDS)});
}

#[test]
fun ext_reads_the_bcs_of_both_pools_and_the_blobs() {
    let encs_l = vector[${fills(EXT_FIXTURE.encsL, [128, 128, 128, 128]).join(", ")}];
    let encs_c = vector[${fills(EXT_FIXTURE.encsC, [128, 128, 128, 128]).join(", ")}];
    let blobs = vector[${fills(EXT_FIXTURE.blobs, BLOB_LENS).join(", ")}];
    assert_eq!(digests::ext(&encs_l, &encs_c, &blobs), ${extFixture()});
}

#[test]
fun state_tree_root_is_the_circuits_path_root() {
    let mut tree = state_tree::new();
    ${vec(leaves, "    ")}.do!(|leaf| { tree.append(leaf); });
    assert_eq!(tree.root(), ${await stateTreeRoot(leaves)});
    destroy(tree);
}
`;
}

function hex(bytes) {
  return bytes.map((b) => b.toString(16).padStart(2, "0")).join("");
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  const at = process.argv.indexOf("--want-from");
  process.stdout.write(await moveKat({ wantFrom: at > 0 ? process.argv[at + 1] : undefined }));
}
