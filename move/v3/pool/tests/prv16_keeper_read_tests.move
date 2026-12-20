#[test_only]
/// PRV-16 pool half: a keeper read pass carries a non-zero nonce, the badge mint keeps nonce 0.
module privacy_v3::prv16_keeper_read_tests;

use essey_v3_config::domains;
use privacy_v3::b09_fixtures as b9;
use privacy_v3::membership::{Self, Membership, PassAdminCap, PassKey};
use privacy_v3::membership_fixtures as fx;
use sui::clock;
use sui::test_scenario as ts;

const NOW: u64 = 1793000000000;

fun registry(): ID { object::id_from_address(fx::keeper_room()) }

fun other_registry(): ID { object::id_from_address(@0x2222) }

fun read_pass(nonce: u256): Membership {
    membership::mint_for_testing(1, registry(), membership::domain_keeper(), membership::role_keeper(), option::none(), nonce)
}

/// The keeper2 fixture, proved at nonce 0, presented through `from_proof` at `nonce`.
fun present_keeper2(nonce: u256): Membership {
    let sender = fx::sender_address();
    let mut sc = ts::begin(sender);
    membership::init_for_testing(sc.ctx());
    sc.next_tx(sender);
    let mut cap = ts::take_from_address<PassAdminCap>(&sc, sender);
    let keeper_id = membership::new_pass_key(&cap, membership::role_keeper(), sc.ctx());
    sc.next_tx(sender);
    let mut keeper = ts::take_shared_by_id<PassKey>(&sc, keeper_id);
    membership::rotate(&mut cap, &mut keeper, b9::keeper_ax(), b9::keeper_ay());
    let mut c = clock::create_for_testing(sc.ctx());
    c.set_for_testing(NOW);
    let m = membership::from_proof(
        &keeper, b9::keeper2_tag(), b9::keeper2_expiry(), b9::keeper2_proof(), registry(),
        option::none(), nonce, membership::domain_keeper(), &c, sc.ctx(),
    );
    c.destroy_for_testing();
    ts::return_shared(keeper);
    ts::return_to_address(sender, cap);
    sc.end();
    m
}

#[test]
fun a_keeper_read_pass_at_a_nonzero_nonce_is_consumed() {
    membership::consume_for_keeper_read(read_pass(7), registry());
    membership::consume_for_keeper_read(read_pass(domains::r() - 1), registry());
}

#[test, expected_failure(abort_code = 41_107, location = privacy_v3::membership)]
fun a_keeper_read_pass_at_nonce_0_is_refused() {
    membership::consume_for_keeper_read(read_pass(0), registry());
}

#[test, expected_failure(abort_code = 41_107, location = privacy_v3::membership)]
fun a_read_nonce_cannot_mint_a_badge() {
    membership::consume_for_keeper(read_pass(7), registry());
    abort 0
}

#[test, expected_failure(abort_code = 41_108, location = privacy_v3::membership)]
fun a_member_pass_is_refused_as_a_keeper_read() {
    let m = membership::mint_for_testing(1, registry(), 3, membership::role_member(), option::none(), 7);
    membership::consume_for_keeper_read(m, registry());
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun a_sender_domain_pass_is_refused_as_a_keeper_read() {
    let m = membership::mint_for_testing(1, registry(), 1, membership::role_keeper(), option::none(), 7);
    membership::consume_for_keeper_read(m, registry());
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun a_keeper_read_for_another_registry_is_refused() {
    membership::consume_for_keeper_read(read_pass(7), other_registry());
}

#[test, expected_failure(abort_code = 41_105, location = privacy_v3::membership)]
fun a_keeper_read_pass_with_an_n0_is_refused() {
    let m = membership::mint_for_testing(1, registry(), 3, membership::role_keeper(), option::some(1), 7);
    membership::consume_for_keeper_read(m, registry());
}

/// `from_proof` no longer refuses a keeper nonce: the nonce reaches the verifier, which refuses a proof made at 0.
#[test, expected_failure(abort_code = 41_101, location = privacy_v3::membership)]
fun a_keeper_proof_at_a_nonzero_nonce_reaches_the_verifier() {
    membership::drop_for_testing(present_keeper2(7));
}

#[test, expected_failure(abort_code = 41_107, location = privacy_v3::membership)]
fun a_real_nonce_0_keeper_proof_is_refused_as_a_read() {
    membership::consume_for_keeper_read(present_keeper2(0), registry());
}
