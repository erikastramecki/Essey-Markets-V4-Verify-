/// Room gate of `pool.move` (R1 to R3, R6, X1). Each `ensures` holds whenever the entry returns, so a clause over
/// the old state reads "the entry aborts unless it holds". The abort code of a refused witness, the frame over every
/// room's reservation and the sum of the reservation table are Lean theorems over the generated model, in
/// `lean/Proofs/RoomGate.lean` and the proof files: a spec cannot quantify over rooms or name an abort code here.
/// A capacity clause reads `next_index` before the call: read after it, a rolled tree's position comes from the
/// world the call left behind.
module essey_v4_pool_specs::room;

use essey_v3_config::domains;
use essey_v4_pool::pool::{Self, Pool, PoolAdminCap};
use specs::transfer_spec::{SpecTransferAddress, SpecTransferAddressExists};

#[mode(spec), ext(spec_only)]
use prover::prover::{clone, ensures};
#[mode(spec), ext(spec_only)]
use prover::ghost;

const VERSION: u16 = 2;
const MODE_LIVE: u8 = 0;
const MODE_CLOSED: u8 = 2;
const ENC_LEN: u64 = 128;

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_pool::pool::room_apply))]
fun room_apply_spec<T, W: drop>(
    p: &mut Pool<T>,
    w: W,
    root: u256,
    nulls: vector<u256>,
    leaves: vector<u256>,
    encs: vector<vector<u8>>,
) {
    let old = clone!(p);
    let next = p.next_index();
    let known = p.is_known_root(root);
    pool::room_apply(p, w, root, nulls, leaves, encs);
    ensures(nulls.length() == 2 && leaves.length() == 4 && encs.length() == 4);
    ensures(nulls[0] != nulls[1]);
    ensures(!old.is_spent(nulls[0]) && !old.is_spent(nulls[1]));
    ensures(p.is_spent(nulls[0]) && p.is_spent(nulls[1]));
    ensures(old.mode() != MODE_CLOSED);
    ensures(old.version() == VERSION);
    ensures(p.balance() == old.balance());
    ensures(p.faucet_balance() == old.faucet_balance());
    ensures(p.mode() == old.mode());
    ensures(p.reserved_pairs() == old.reserved_pairs());
    let used = next.to_int().add(2u64.to_int().mul(old.reserved_pairs().to_int()));
    ensures(used.add(4u64.to_int()).lte(pool::cap_leaves().to_int()));
    ensures(known);
    ensures(nulls[0] < domains::r() && nulls[1] < domains::r());
    let r = domains::r();
    ensures(leaves[0] < r && leaves[1] < r && leaves[2] < r && leaves[3] < r);
    ensures(encs[0].length() == ENC_LEN && encs[1].length() == ENC_LEN);
    ensures(encs[2].length() == ENC_LEN && encs[3].length() == ENC_LEN);
    ensures(pool::room_allowed<T, W>(old));
    ensures(pool::room_allowed<T, W>(p));
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_pool::pool::room_spend))]
fun room_spend_spec<T, W: drop>(
    p: &mut Pool<T>,
    w: W,
    root: u256,
    n0: u256,
    n1: u256,
    leaves: vector<u256>,
    encs: vector<vector<u8>>,
) {
    let old = clone!(p);
    let next = p.next_index();
    pool::room_spend(p, w, root, n0, n1, leaves, encs);
    ensures(p.is_spent(n0) && p.is_spent(n1));
    ensures(!old.is_spent(n0) && !old.is_spent(n1));
    ensures(n0 != n1);
    ensures(old.mode() != MODE_CLOSED);
    ensures(old.version() == VERSION);
    ensures(p.balance() == old.balance());
    ensures(p.faucet_balance() == old.faucet_balance());
    ensures(p.mode() == old.mode());
    ensures(p.reserved_pairs() == old.reserved_pairs());
    let used = next.to_int().add(2u64.to_int().mul(old.reserved_pairs().to_int()));
    ensures(used.add((leaves.length() / 2).to_int().mul(2u64.to_int())).lte(pool::cap_leaves().to_int()));
    ensures(pool::room_allowed<T, W>(old));
    ensures(pool::room_allowed<T, W>(p));
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_pool::pool::room_lock_spend))]
fun room_lock_spend_spec<T, W: drop>(
    p: &mut Pool<T>,
    w: W,
    room: ID,
    root: u256,
    n0: u256,
    n1: u256,
    change: u256,
    fee_note: u256,
    enc_change: vector<u8>,
    enc_fee: vector<u8>,
) {
    let old = clone!(p);
    let next = p.next_index();
    pool::room_lock_spend(p, w, room, root, n0, n1, change, fee_note, enc_change, enc_fee);
    ensures(p.is_spent(n0) && p.is_spent(n1));
    ensures(!old.is_spent(n0) && !old.is_spent(n1));
    ensures(n0 != n1);
    ensures(old.mode() == MODE_LIVE);
    ensures(old.version() == VERSION);
    ensures(p.balance() == old.balance());
    ensures(p.faucet_balance() == old.faucet_balance());
    ensures(p.mode() == old.mode());
    ensures(p.reserved_pairs().to_int() == old.reserved_pairs().to_int().add(1u64.to_int()));
    ensures(p.room_reserved(room).to_int() == old.room_reserved(room).to_int().add(1u64.to_int()));
    let after = old.reserved_pairs().to_int().add(1u64.to_int());
    let used = next.to_int().add(2u64.to_int().mul(after));
    ensures(used.add(2u64.to_int()).add(pool::heartbeat_reserve().to_int()).lte(pool::cap_leaves().to_int()));
    ensures(pool::room_allowed<T, W>(old));
    ensures(pool::room_allowed<T, W>(p));
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_pool::pool::room_insert))]
fun room_insert_spec<T, W: drop>(
    p: &mut Pool<T>,
    w: W,
    room: ID,
    leaves: vector<u256>,
    encs: vector<vector<u8>>,
    from_reserved: u64,
) {
    let old = clone!(p);
    let next = p.next_index();
    pool::room_insert(p, w, room, leaves, encs, from_reserved);
    ensures(from_reserved <= old.room_reserved(room) && from_reserved <= leaves.length() / 2);
    ensures(old.mode() != MODE_CLOSED);
    ensures(old.version() == VERSION);
    ensures(p.balance() == old.balance());
    ensures(p.faucet_balance() == old.faucet_balance());
    ensures(p.mode() == old.mode());
    ensures(p.reserved_pairs().to_int() == old.reserved_pairs().to_int().sub(from_reserved.to_int()));
    ensures(p.room_reserved(room).to_int() == old.room_reserved(room).to_int().sub(from_reserved.to_int()));
    let kept = old.reserved_pairs().to_int().sub(from_reserved.to_int());
    let used = next.to_int().add(2u64.to_int().mul(kept));
    ensures(used.add((leaves.length() / 2).to_int().mul(2u64.to_int())).lte(pool::cap_leaves().to_int()));
    ensures(pool::room_allowed<T, W>(old));
    ensures(pool::room_allowed<T, W>(p));
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_pool::pool::room_heartbeat))]
fun room_heartbeat_spec<T, W: drop>(
    p: &mut Pool<T>,
    w: W,
    room: ID,
    leaves: vector<u256>,
    encs: vector<vector<u8>>,
) {
    let old = clone!(p);
    let next = p.next_index();
    pool::room_heartbeat(p, w, room, leaves, encs);
    ensures(leaves.length() == 2);
    ensures(old.room_reserved(room) >= 1);
    ensures(old.mode() != MODE_CLOSED);
    ensures(old.version() == VERSION);
    ensures(p.balance() == old.balance());
    ensures(p.faucet_balance() == old.faucet_balance());
    ensures(p.mode() == old.mode());
    ensures(p.reserved_pairs() == old.reserved_pairs());
    ensures(p.room_reserved(room) == old.room_reserved(room));
    let used = next.to_int().add(2u64.to_int().mul(old.reserved_pairs().to_int()));
    ensures(used.add(2u64.to_int()).lte(pool::cap_leaves().to_int()));
    ensures(pool::room_allowed<T, W>(old));
    ensures(pool::room_allowed<T, W>(p));
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_pool::pool::room_reserve))]
fun room_reserve_spec<T, W: drop>(p: &mut Pool<T>, w: W, room: ID, pairs: u64) {
    let old = clone!(p);
    pool::room_reserve(p, w, room, pairs);
    ensures(old.mode() == MODE_LIVE);
    ensures(p.balance() == old.balance());
    ensures(p.faucet_balance() == old.faucet_balance());
    ensures(p.mode() == old.mode());
    ensures(p.reserved_pairs().to_int() == old.reserved_pairs().to_int().add(pairs.to_int()));
    ensures(p.room_reserved(room).to_int() == old.room_reserved(room).to_int().add(pairs.to_int()));
    let used = p.next_index().to_int().add(2u64.to_int().mul(p.reserved_pairs().to_int()));
    ensures(used.add(pool::heartbeat_reserve().to_int()).lte(pool::cap_leaves().to_int()));
    ensures(pool::room_allowed<T, W>(old));
    ensures(pool::room_allowed<T, W>(p));
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_pool::pool::room_release))]
fun room_release_spec<T, W: drop>(p: &mut Pool<T>, w: W, room: ID, pairs: u64) {
    let old = clone!(p);
    pool::room_release(p, w, room, pairs);
    ensures(old.room_reserved(room) >= pairs);
    ensures(old.mode() != MODE_CLOSED);
    ensures(p.balance() == old.balance());
    ensures(p.faucet_balance() == old.faucet_balance());
    ensures(p.mode() == old.mode());
    ensures(p.reserved_pairs().to_int() == old.reserved_pairs().to_int().sub(pairs.to_int()));
    ensures(p.room_reserved(room).to_int() == old.room_reserved(room).to_int().sub(pairs.to_int()));
    ensures(pool::room_allowed<T, W>(old));
    ensures(pool::room_allowed<T, W>(p));
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_pool::pool::room_pay_relayer))]
fun room_pay_relayer_spec<T, W: drop>(p: &mut Pool<T>, w: W, fee: u64, ctx: &mut TxContext) {
    ghost::declare_global_mut<SpecTransferAddressExists, bool>();
    ghost::declare_global_mut<SpecTransferAddress, address>();
    let old = clone!(p);
    pool::room_pay_relayer(p, w, fee, ctx);
    ensures(fee == old.relayer_fee());
    ensures(p.balance().to_int() == old.balance().to_int().sub(fee.to_int()));
    ensures(old.mode() != MODE_CLOSED);
    ensures(p.faucet_balance() == old.faucet_balance());
    ensures(p.mode() == old.mode());
    ensures(p.reserved_pairs() == old.reserved_pairs());
    ensures(pool::room_allowed<T, W>(old));
    ensures(pool::room_allowed<T, W>(p));
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_pool::pool::allow_room))]
fun allow_room_spec<T, W: drop>(cap: &PoolAdminCap, p: &mut Pool<T>) {
    let old = clone!(p);
    pool::allow_room<T, W>(cap, p);
    ensures(p.balance() == old.balance());
    ensures(p.faucet_balance() == old.faucet_balance());
    ensures(p.mode() == old.mode());
    ensures(p.reserved_pairs() == old.reserved_pairs());
    ensures(pool::room_allowed<T, W>(p));
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_pool::pool::deny_room))]
fun deny_room_spec<T, W: drop>(cap: &PoolAdminCap, p: &mut Pool<T>) {
    let old = clone!(p);
    pool::deny_room<T, W>(cap, p);
    ensures(p.balance() == old.balance());
    ensures(p.faucet_balance() == old.faucet_balance());
    ensures(p.mode() == old.mode());
    ensures(p.reserved_pairs() == old.reserved_pairs());
    ensures(!pool::room_allowed<T, W>(p));
}

/// New-business room for `pairs` pairs: the leaves in the active tree, two per reserved pair, two per new pair and
/// the heartbeat reserve fit the tree. The function takes `&Pool`, so it writes nothing.
#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_pool::pool::assert_new_business_room))]
fun assert_new_business_room_spec<T>(p: &Pool<T>, pairs: u64) {
    pool::assert_new_business_room(p, pairs);
    let two = 2u64.to_int();
    let held = p.next_index().to_int().add(two.mul(p.reserved_pairs().to_int()));
    let wanted = two.mul(pairs.to_int()).add(pool::heartbeat_reserve().to_int());
    ensures(held.add(wanted).lte(pool::cap_leaves().to_int()));
}
