/// A4 and A6. A returning `assert_new_business_room` found room: the leaves in the active tree, two per reserved pair,
/// two per new pair and the 64-leaf heartbeat reserve are within 2^20. `in_reserve` is the negation of that test. A
/// returning `assert_open` had the feed down or the pool in its reserve. The exact abort sets, which depend on the
/// active tree being readable, are theorems of `lean/Proofs/Capacity.lean`.
module essey_v4_loan_math_specs::capacity;

use essey_v4::unpriced;
use essey_v4_pool::pool::{Self, Pool};

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_pool::pool::assert_new_business_room))]
fun assert_new_business_room_spec<T>(p: &Pool<T>, pairs: u64) {
    let after = (p.next_index() as u128) + 2 * (p.reserved_pairs() as u128) + 2 * (pairs as u128);
    pool::assert_new_business_room(p, pairs);
    ensures(after + 64 <= 1_048_576);
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::unpriced::in_reserve))]
fun in_reserve_spec<C>(p: &Pool<C>, pairs: u64): bool {
    let after = (p.next_index() as u128) + 2 * (p.reserved_pairs() as u128) + 2 * (pairs as u128);
    let out = unpriced::in_reserve(p, pairs);
    ensures(out == (after + 64 > 1_048_576));
    out
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::unpriced::assert_open))]
fun assert_open_spec<C>(feed_down: bool, pool_c: &Pool<C>, pairs: u64) {
    unpriced::assert_open(feed_down, pool_c, pairs);
    ensures(feed_down || unpriced::in_reserve(pool_c, pairs));
}
