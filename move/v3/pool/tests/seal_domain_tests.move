#[test_only]
module privacy_v3::seal_domain_tests;

use essey_v3_config::keys;
use privacy_v3::membership::{Self, Membership, PassAdminCap, PassKey, SealContext};
use privacy_v3::membership_fixtures as fx;
use std::unit_test::assert_eq;
use sui::address;
use sui::bcs;
use sui::hash::blake2b256;
use sui::clock::{Self, Clock};
use sui::test_scenario as ts;

/// Stand-in for the sale stack's `SaleRoom`: a Seal policy only ever gets it by `&`.
public struct SaleRoomLike has key { id: UID, sale_key: u256 }

const NOW: u64 = 1793000000000;
const SELLER_A: address = @0x5E11E7A;
const SELLER_B: address = @0x5E11E7B;
const MEMBER: address = @0xBEEF;

fun scope(room: &SaleRoomLike): ID { keys::id_of_key(room.sale_key) }

/// The shape of a `seal_approve_*` on the sale stack, where `viewer` is `ctx.sender()`, the read's
/// session address (design decision 0075, I1).
fun approve_listing_as(
    room: &SaleRoomLike,
    viewer: address,
    key: &PassKey,
    tag: u256,
    expires_ms: u64,
    proof: vector<u8>,
    clock: &Clock,
): u256 {
    let seal = membership::seal_listing(scope(room), viewer);
    let pass = membership::from_proof_seal(key, tag, expires_ms, proof, seal, 0, clock);
    membership::consume_for_seal(pass, seal);
    membership::seal_lane_for_testing(&seal)
}

fun approve_bid_as(
    room: &SaleRoomLike,
    seq: u64,
    viewer: address,
    key: &PassKey,
    tag: u256,
    expires_ms: u64,
    proof: vector<u8>,
    clock: &Clock,
): u256 {
    let seal = membership::seal_bid(scope(room), seq, viewer);
    let pass = membership::from_proof_seal(key, tag, expires_ms, proof, seal, 0, clock);
    membership::consume_for_seal(pass, seal);
    membership::seal_lane_for_testing(&seal)
}

fun approve_listing(
    room: &SaleRoomLike,
    key: &PassKey,
    tag: u256,
    expires_ms: u64,
    proof: vector<u8>,
    clock: &Clock,
): u256 {
    approve_listing_as(room, fx::seal_viewer(), key, tag, expires_ms, proof, clock)
}

fun approve_bid(
    room: &SaleRoomLike,
    seq: u64,
    key: &PassKey,
    tag: u256,
    expires_ms: u64,
    proof: vector<u8>,
    clock: &Clock,
): u256 {
    approve_bid_as(room, seq, fx::seal_viewer(), key, tag, expires_ms, proof, clock)
}

macro fun in_tx($sender: address, $body: |&SaleRoomLike, &mut PassKey, &mut PassAdminCap, &Clock|) {
    let mut sc = ts::begin($sender);
    membership::init_for_testing(sc.ctx());
    sc.next_tx($sender);
    let mut key = sc.take_shared<PassKey>();
    let mut cap = ts::take_from_address<PassAdminCap>(&sc, $sender);
    membership::rotate(&mut cap, &mut key, fx::ax(), fx::ay());
    let mut c = clock::create_for_testing(sc.ctx());
    // A test's second in_tx! starts where its first left the one test clock (sui e6f43880).
    if (c.timestamp_ms() < NOW) c.set_for_testing(NOW);
    let room = SaleRoomLike { id: object::new(sc.ctx()), sale_key: fx::loan_key() };
    $body(&room, &mut key, &mut cap, &c);
    let SaleRoomLike { id, sale_key: _ } = room;
    id.delete();
    c.destroy_for_testing();
    ts::return_to_address($sender, cap);
    ts::return_shared(key);
    sc.end();
}

fun listing_pass(key: &PassKey, room: &SaleRoomLike, c: &Clock): Membership {
    membership::from_proof_seal(
        key, fx::seal_list_tag(), fx::seal_list_expiry(), fx::seal_list_proof(),
        membership::seal_listing(scope(room), fx::seal_viewer()), fx::seal_list_nonce(), c,
    )
}

fun sender_ctx(room: ID, sender: address): u256 {
    membership::context_for_testing(1, room, sender.to_bytes())
}

#[test]
fun seal_is_domain_4_and_its_contexts_match_the_prover() {
    assert!(membership::domain_seal() == 4);
    let room = keys::id_of_key(fx::loan_key());
    let list = membership::seal_listing(room, fx::seal_viewer());
    assert!(membership::seal_lane_for_testing(&list) == fx::seal_list_ctx());
    let bid = membership::seal_bid(room, fx::seal_bid_seq(), fx::seal_viewer());
    assert!(membership::seal_lane_for_testing(&bid) == fx::seal_bid_ctx());
}

#[test]
fun a_seal_style_caller_with_a_read_only_room_approves_a_listing_and_a_bid() {
    in_tx!(SELLER_A, |room, key, _cap, c| {
        let list = approve_listing(
            room, key, fx::seal_list_tag(), fx::seal_list_expiry(), fx::seal_list_proof(), c,
        );
        let bid = approve_bid(
            room, fx::seal_bid_seq(), key, fx::seal_bid_tag(), fx::seal_bid_expiry(), fx::seal_bid_proof(), c,
        );
        assert!(list == fx::seal_list_ctx() && bid == fx::seal_bid_ctx());
    });
}

#[test]
fun consume_for_seal_returns_the_proven_tag_and_the_room_scope() {
    in_tx!(SELLER_A, |room, key, _cap, c| {
        let seal = membership::seal_listing(scope(room), fx::seal_viewer());
        let (tag, scope_id) = membership::consume_for_seal(listing_pass(key, room, c), seal);
        assert!(tag == fx::seal_list_tag());
        assert!(scope_id == scope(room));
    });
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_listing_proof_bound_to_one_viewer_is_refused_for_another_41101() {
    in_tx!(MEMBER, |room, key, _cap, c| {
        approve_listing_as(
            room, MEMBER, key, fx::seal_list_tag(), fx::seal_list_expiry(), fx::seal_list_proof(), c,
        );
    });
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_bid_proof_bound_to_one_viewer_is_refused_for_another_41101() {
    in_tx!(MEMBER, |room, key, _cap, c| {
        approve_bid_as(
            room, fx::seal_bid_seq(), MEMBER, key, fx::seal_bid_tag(), fx::seal_bid_expiry(), fx::seal_bid_proof(), c,
        );
    });
}

/// Negative linkage test (design decision 0069 §2, 0075). A SEAL context is never the sender-domain
/// context of its viewer, and each fresh session address gives each read a context of its own.
#[test]
fun seal_contexts_differ_per_viewer_and_from_the_viewer_s_sender_context() {
    let room = keys::id_of_key(fx::loan_key());
    let seq = fx::seal_bid_seq();
    let a_list = membership::seal_lane_for_testing(&membership::seal_listing(room, SELLER_A));
    let b_list = membership::seal_lane_for_testing(&membership::seal_listing(room, SELLER_B));
    let a_bid = membership::seal_lane_for_testing(&membership::seal_bid(room, seq, SELLER_A));
    let b_bid = membership::seal_lane_for_testing(&membership::seal_bid(room, seq, SELLER_B));
    assert!(a_list != b_list && a_bid != b_bid && a_list != a_bid);
    assert!(a_list != sender_ctx(room, SELLER_A) && a_bid != sender_ctx(room, SELLER_A));
    assert!(b_list != sender_ctx(room, SELLER_B) && b_bid != sender_ctx(room, SELLER_B));
}

/// Lanes from prove-fixtures.mjs `sealList`/`sealBid` over this viewer (AUD-SSB-R1 F1, F2). A viewer
/// of 32 distinct bytes pins that all of them enter the bind, in order; `@0x0` is hashed like any address.
const ASYM_VIEWER: address = @0x0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f20;

#[test]
fun seal_lanes_for_a_viewer_of_32_distinct_bytes_match_the_prover() {
    let room = keys::id_of_key(fx::loan_key());
    let list = membership::seal_listing(room, ASYM_VIEWER);
    let bid = membership::seal_bid(room, fx::seal_bid_seq(), ASYM_VIEWER);
    assert_eq!(
        membership::seal_lane_for_testing(&list),
        17734840108826562538520376257260395570496562754914595545577586051129737126158,
    );
    assert_eq!(
        membership::seal_lane_for_testing(&bid),
        3386268425224145174633132222048413435245219717849277126762066090266230771382,
    );
}

#[test]
fun seal_lanes_for_viewer_0x0_match_the_prover() {
    let room = keys::id_of_key(fx::loan_key());
    let list = membership::seal_listing(room, @0x0);
    let bid = membership::seal_bid(room, fx::seal_bid_seq(), @0x0);
    assert_eq!(
        membership::seal_lane_for_testing(&list),
        6965250057161324158284163795929165302246900734046295708522787535228852664761,
    );
    assert_eq!(
        membership::seal_lane_for_testing(&bid),
        13837660799939834517265742001508332805405483792482439416950240507470457497383,
    );
}

/// The fixture viewer with byte `i` changed: a session address one byte away from the proven one.
fun viewer_off_at(i: u64): address {
    let mut b = fx::seal_viewer().to_bytes();
    *&mut b[i] = 0x5f;
    address::from_bytes(b)
}

fun present_listing_proof_as(viewer: address) {
    in_tx!(viewer, |room, key, _cap, c| {
        approve_listing_as(
            room, viewer, key, fx::seal_list_tag(), fx::seal_list_expiry(), fx::seal_list_proof(), c,
        );
    });
}

fun present_bid_proof_as(viewer: address) {
    in_tx!(viewer, |room, key, _cap, c| {
        approve_bid_as(
            room, fx::seal_bid_seq(), viewer, key, fx::seal_bid_tag(), fx::seal_bid_expiry(), fx::seal_bid_proof(), c,
        );
    });
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_listing_proof_is_refused_for_a_viewer_off_in_byte_0() { present_listing_proof_as(viewer_off_at(0)) }

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_listing_proof_is_refused_for_a_viewer_off_in_byte_15() { present_listing_proof_as(viewer_off_at(15)) }

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_listing_proof_is_refused_for_a_viewer_off_in_byte_31() { present_listing_proof_as(viewer_off_at(31)) }

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_bid_proof_is_refused_for_a_viewer_off_in_byte_0() { present_bid_proof_as(viewer_off_at(0)) }

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_bid_proof_is_refused_for_a_viewer_off_in_byte_15() { present_bid_proof_as(viewer_off_at(15)) }

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_bid_proof_is_refused_for_a_viewer_off_in_byte_31() { present_bid_proof_as(viewer_off_at(31)) }

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_listing_proof_is_refused_for_a_bid_context() {
    in_tx!(SELLER_A, |room, key, _cap, c| {
        approve_bid(
            room, fx::seal_bid_seq(), key, fx::seal_list_tag(), fx::seal_list_expiry(), fx::seal_list_proof(), c,
        );
        abort 0
    });
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_bid_proof_is_refused_for_another_seq() {
    in_tx!(SELLER_A, |room, key, _cap, c| {
        approve_bid(
            room, fx::seal_bid_seq() + 1, key, fx::seal_bid_tag(), fx::seal_bid_expiry(), fx::seal_bid_proof(), c,
        );
        abort 0
    });
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_bid_proof_is_refused_for_a_seq_that_shares_its_low_byte() {
    in_tx!(SELLER_A, |room, key, _cap, c| {
        let seq = fx::seal_bid_seq();
        let viewer = fx::seal_viewer();
        assert!(membership::seal_bid(scope(room), seq, viewer) != membership::seal_bid(scope(room), seq + 256, viewer));
        approve_bid(
            room, seq + 256, key, fx::seal_bid_tag(), fx::seal_bid_expiry(), fx::seal_bid_proof(), c,
        );
        abort 0
    });
}

/// Presents the seq-3 fixture proof for bid `seq`. Only the proof step can refuse it.
fun present_seq_3_bid_proof_at(seq: u64) {
    in_tx!(SELLER_A, |room, key, _cap, c| {
        approve_bid(room, seq, key, fx::seal_bid_tag(), fx::seal_bid_expiry(), fx::seal_bid_proof(), c);
        abort 0
    });
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_bid_proof_is_refused_for_a_seq_that_differs_in_byte_2() {
    present_seq_3_bid_proof_at(fx::seal_bid_seq() + (1u64 << 16))
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_bid_proof_is_refused_for_a_seq_that_differs_in_byte_3() {
    present_seq_3_bid_proof_at(fx::seal_bid_seq() + (1u64 << 24))
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_bid_proof_is_refused_for_a_seq_that_differs_in_byte_4() {
    present_seq_3_bid_proof_at(fx::seal_bid_seq() + (1u64 << 32))
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_bid_proof_is_refused_for_a_seq_that_differs_in_byte_5() {
    present_seq_3_bid_proof_at(fx::seal_bid_seq() + (1u64 << 40))
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_bid_proof_is_refused_for_a_seq_that_differs_in_byte_6() {
    present_seq_3_bid_proof_at(fx::seal_bid_seq() + (1u64 << 48))
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_bid_proof_is_refused_for_a_seq_that_differs_in_byte_7() {
    present_seq_3_bid_proof_at(fx::seal_bid_seq() + (1u64 << 56))
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_sender_proof_is_refused_as_a_seal_proof() {
    in_tx!(fx::sender_address(), |room, key, _cap, c| {
        approve_listing(room, key, fx::sender_tag(), fx::sender_expiry(), fx::sender_proof(), c);
        abort 0
    });
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_seal_proof_is_refused_as_a_sender_proof() {
    let mut sc = ts::begin(SELLER_A);
    membership::init_for_testing(sc.ctx());
    sc.next_tx(SELLER_A);
    let mut key = sc.take_shared<PassKey>();
    let mut cap = ts::take_from_address<PassAdminCap>(&sc, SELLER_A);
    membership::rotate(&mut cap, &mut key, fx::ax(), fx::ay());
    let mut c = clock::create_for_testing(sc.ctx());
    c.set_for_testing(NOW);
    membership::drop_for_testing(membership::from_proof(
        &key, fx::seal_list_tag(), fx::seal_list_expiry(), fx::seal_list_proof(),
        keys::id_of_key(fx::loan_key()), option::none(), 0, membership::domain_sender(), &c, sc.ctx(),
    ));
    abort 0
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_seal_proof_is_refused_after_an_epoch_bump() {
    in_tx!(SELLER_A, |room, key, cap, c| {
        membership::bump_epoch(cap, key);
        approve_listing(room, key, fx::seal_list_tag(), fx::seal_list_expiry(), fx::seal_list_proof(), c);
        abort 0
    });
}

#[test, expected_failure(abort_code = 41_102, location = privacy_v3::membership)]
fun an_expired_seal_pass_is_refused() {
    in_tx!(SELLER_A, |room, key, _cap, c| {
        approve_listing(room, key, fx::seal_list_tag(), NOW, fx::seal_list_proof(), c);
        abort 0
    });
}

#[test, expected_failure(abort_code = 41_104, location = privacy_v3::membership)]
fun a_non_canonical_seal_tag_is_refused() {
    in_tx!(SELLER_A, |room, key, _cap, c| {
        let tag = fx::seal_list_tag() + essey_v3_config::domains::r();
        approve_listing(room, key, tag, fx::seal_list_expiry(), fx::seal_list_proof(), c);
        abort 0
    });
}

#[test, expected_failure(abort_code = 41_104, location = privacy_v3::membership)]
fun a_seal_tag_equal_to_r_is_refused() {
    in_tx!(SELLER_A, |room, key, _cap, c| {
        let tag = essey_v3_config::domains::r();
        approve_listing(room, key, tag, fx::seal_list_expiry(), fx::seal_list_proof(), c);
        abort 0
    });
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun consume_refuses_a_seal_credential() {
    in_tx!(SELLER_A, |room, key, _cap, c| {
        membership::consume(listing_pass(key, room, c));
        abort 0
    });
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun consume_for_deposit_refuses_a_seal_credential() {
    in_tx!(SELLER_A, |room, key, _cap, c| {
        membership::consume_for_deposit(listing_pass(key, room, c));
        abort 0
    });
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun consume_for_spend_refuses_a_seal_credential() {
    in_tx!(SELLER_A, |room, key, _cap, c| {
        membership::consume_for_spend(listing_pass(key, room, c), 0);
        abort 0
    });
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun consume_for_seal_refuses_another_context() {
    in_tx!(SELLER_A, |room, key, _cap, c| {
        let other: SealContext = membership::seal_bid(scope(room), fx::seal_bid_seq(), fx::seal_viewer());
        membership::consume_for_seal(listing_pass(key, room, c), other);
        abort 0
    });
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun consume_for_seal_refuses_a_sender_credential() {
    let mut sc = ts::begin(fx::sender_address());
    membership::init_for_testing(sc.ctx());
    sc.next_tx(fx::sender_address());
    let mut key = sc.take_shared<PassKey>();
    let mut cap = ts::take_from_address<PassAdminCap>(&sc, fx::sender_address());
    membership::rotate(&mut cap, &mut key, fx::ax(), fx::ay());
    let mut c = clock::create_for_testing(sc.ctx());
    c.set_for_testing(NOW);
    let room = keys::id_of_key(fx::loan_key());
    let m = membership::from_proof(
        &key, fx::sender_tag(), fx::sender_expiry(), fx::sender_proof(), room,
        option::none(), 0, membership::domain_sender(), &c, sc.ctx(),
    );
    membership::consume_for_seal(m, membership::seal_listing(room, fx::seal_viewer()));
    abort 0
}

#[test, expected_failure(abort_code = 41_108, location = privacy_v3::membership)]
fun consume_for_seal_refuses_a_keeper_pass() {
    let mut sc = ts::begin(SELLER_A);
    membership::init_for_testing(sc.ctx());
    sc.next_tx(SELLER_A);
    let mut cap = ts::take_from_address<PassAdminCap>(&sc, SELLER_A);
    let keeper_id = membership::new_pass_key(&cap, membership::role_keeper(), sc.ctx());
    sc.next_tx(SELLER_A);
    let mut keeper = ts::take_shared_by_id<PassKey>(&sc, keeper_id);
    membership::rotate(&mut cap, &mut keeper, fx::ax(), fx::ay());
    let mut c = clock::create_for_testing(sc.ctx());
    c.set_for_testing(NOW);
    let seal = membership::seal_listing(keys::id_of_key(fx::loan_key()), fx::seal_viewer());
    let m = membership::from_proof_seal(
        &keeper, fx::seal_list_tag(), fx::seal_list_expiry(), fx::seal_list_proof(), seal, fx::seal_list_nonce(), &c,
    );
    membership::consume_for_seal(m, seal);
    abort 0
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun consume_for_keeper_refuses_a_seal_pass_made_with_a_keeper_key() {
    let mut sc = ts::begin(SELLER_A);
    membership::init_for_testing(sc.ctx());
    sc.next_tx(SELLER_A);
    let mut cap = ts::take_from_address<PassAdminCap>(&sc, SELLER_A);
    let keeper_id = membership::new_pass_key(&cap, membership::role_keeper(), sc.ctx());
    sc.next_tx(SELLER_A);
    let mut keeper = ts::take_shared_by_id<PassKey>(&sc, keeper_id);
    membership::rotate(&mut cap, &mut keeper, fx::ax(), fx::ay());
    let mut c = clock::create_for_testing(sc.ctx());
    c.set_for_testing(NOW);
    let room = keys::id_of_key(fx::loan_key());
    let m = membership::from_proof_seal(
        &keeper, fx::seal_list_tag(), fx::seal_list_expiry(), fx::seal_list_proof(),
        membership::seal_listing(room, fx::seal_viewer()), fx::seal_list_nonce(), &c,
    );
    membership::consume_for_keeper(m, room);
    abort 0
}

// ---- seal_offer (design decision 0172 § 0217 G5) ----

fun offer_lane(room: ID, round: u64, seq: u64, viewer: address): u256 {
    membership::seal_lane_for_testing(&membership::seal_offer(room, round, seq, viewer))
}

/// The bind is `blake2b256("essey-v3/seal/offer" ‖ room ‖ bcs(round) ‖ bcs(seq) ‖ viewer)`, on lane 1.
#[test]
fun the_offer_context_binds_its_prefix_room_round_seq_and_viewer() {
    let room = keys::id_of_key(fx::loan_key());
    let viewer = fx::seal_viewer();
    let mut pre = b"essey-v3/seal/offer";
    pre.append(room.to_bytes());
    pre.append(bcs::to_bytes(&2u64));
    pre.append(bcs::to_bytes(&fx::seal_bid_seq()));
    pre.append(viewer.to_bytes());
    let want = membership::context_for_testing(1, room, blake2b256(&pre));
    assert_eq!(offer_lane(room, 2, fx::seal_bid_seq(), viewer), want);
}

/// One room, seq and viewer: the offer context is neither the bid's nor the listing's.
#[test]
fun the_offer_context_is_not_the_bid_or_the_listing_context() {
    let room = keys::id_of_key(fx::loan_key());
    let (seq, viewer) = (fx::seal_bid_seq(), fx::seal_viewer());
    let offer = membership::seal_offer(room, 0, seq, viewer);
    assert!(offer != membership::seal_bid(room, seq, viewer));
    assert!(offer != membership::seal_listing(room, viewer));
    assert!(membership::seal_lane_for_testing(&offer) != fx::seal_bid_ctx());
    assert!(membership::seal_lane_for_testing(&offer) != fx::seal_list_ctx());
}

/// Each argument moves the lane, and round and seq are not interchangeable.
#[test]
fun the_offer_context_changes_with_each_argument() {
    let room = keys::id_of_key(fx::loan_key());
    let other = keys::id_of_key(fx::loan_key() + 1);
    let v = fx::seal_viewer();
    let base = offer_lane(room, 1, 3, v);
    assert!(base != offer_lane(other, 1, 3, v));
    assert!(base != offer_lane(room, 2, 3, v));
    assert!(base != offer_lane(room, 1, 4, v));
    assert!(base != offer_lane(room, 1, 3, MEMBER));
    assert!(base != offer_lane(room, 3, 1, v));
    assert!(membership::seal_offer(room, 1, 3, v) != membership::seal_offer(other, 1, 3, v));
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_bid_proof_is_refused_for_an_offer_context() {
    in_tx!(SELLER_A, |room, key, _cap, c| {
        let seal = membership::seal_offer(scope(room), 0, fx::seal_bid_seq(), fx::seal_viewer());
        let pass = membership::from_proof_seal(
            key, fx::seal_bid_tag(), fx::seal_bid_expiry(), fx::seal_bid_proof(), seal, 0, c,
        );
        membership::drop_for_testing(pass);
        abort 0
    });
}

#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_listing_proof_is_refused_for_an_offer_context() {
    in_tx!(SELLER_A, |room, key, _cap, c| {
        let seal = membership::seal_offer(scope(room), 0, fx::seal_bid_seq(), fx::seal_viewer());
        let (tag, exp, proof) = (fx::seal_list_tag(), fx::seal_list_expiry(), fx::seal_list_proof());
        membership::drop_for_testing(membership::from_proof_seal(key, tag, exp, proof, seal, fx::seal_list_nonce(), c));
        abort 0
    });
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun consume_for_seal_refuses_an_offer_context_for_a_bid_pass() {
    in_tx!(SELLER_A, |room, key, _cap, c| {
        let bid = membership::seal_bid(scope(room), fx::seal_bid_seq(), fx::seal_viewer());
        let pass = membership::from_proof_seal(
            key, fx::seal_bid_tag(), fx::seal_bid_expiry(), fx::seal_bid_proof(), bid, 0, c,
        );
        membership::consume_for_seal(pass, membership::seal_offer(scope(room), 0, fx::seal_bid_seq(), fx::seal_viewer()));
        abort 0
    });
}
