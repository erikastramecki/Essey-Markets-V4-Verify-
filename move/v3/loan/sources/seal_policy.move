/// A §7.4 Seal policy for a request's `req_sealed` (A-D7), with the proof of funds of Z1 PRV-22 (a) (freeze D24).
/// Offers carry no Seal object since PRV-28 B+C, so no offer policy is left. `ctx.sender()` is read only as the
/// read's session address, which the SEAL pass binds (0075 I1).
module essey_v3::seal_policy;

use essey_v3::loan::{Self, ShieldedLoan};
use essey_v3::rows;
use privacy_v3::funds_read_vk;
use privacy_v3::membership::{Self, Membership, PassKey, SealContext};
use privacy_v3::pool::{Self, Pool};
use sui::clock::Clock;

const E_SEAL_NO_ACCESS: u64 = 42_019;

/// Any member reads `req_sealed` while the loan is BIDDING or REFI_BIDDING, with a SEAL-domain pass over
/// `seal_listing` of the loan's scope (the `sale_room::seal_approve_listing` pattern). `nonce` is the caller's,
/// fresh and never 0, so the key servers see no stable tag for a member's reads. The reader also proves it holds a
/// note of the loan pool at `root` worth at least `10 * F` of the fee config the loan stored at open (PRV22
/// row: floor A, "held a note of at least the floor"), bound to this pass's Seal bind and nonce, so one funds proof
/// serves one read (`membership::funds_bind`).
entry fun seal_approve_request<C, L>(
    id: vector<u8>,
    l: &ShieldedLoan<C, L>,
    pool_l: &Pool<L>,
    key: &PassKey,
    tag: u256,
    nonce: u256,
    expires_ms: u64,
    proof: vector<u8>,
    root: u256,
    funds_proof: vector<u8>,
    clock: &Clock,
    ctx: &TxContext,
) {
    let seal = request_seal(id, l, nonce, ctx);
    let pass = membership::from_proof_seal(key, tag, expires_ms, proof, seal, nonce, clock);
    approve_request!(l, pool_l, pass, seal, nonce, root, |publics| funds_read_vk::verify(publics, funds_proof));
}

macro fun approve_request<$C, $L>(
    $l: &ShieldedLoan<$C, $L>,
    $pool_l: &Pool<$L>,
    $pass: Membership,
    $seal: SealContext,
    $nonce: u256,
    $root: u256,
    $funds: |vector<u8>| -> bool,
) {
    let (l, pool_l, seal, nonce, root) = ($l, $pool_l, $seal, $nonce, $root);
    let (_, _) = membership::consume_for_seal($pass, seal);
    assert!(object::id(pool_l) == l.pool_l(), E_SEAL_NO_ACCESS);
    assert!(pool::is_known_root(pool_l, root), E_SEAL_NO_ACCESS);
    let (lo, hi) = membership::funds_bind(&seal, nonce);
    assert!($funds(rows::public_inputs_bytes(vector[root, l.fee_commit(), lo, hi])), E_SEAL_NO_ACCESS);
}

fun request_seal<C, L>(id: vector<u8>, l: &ShieldedLoan<C, L>, nonce: u256, ctx: &TxContext): SealContext {
    let bidding = l.state() == loan::state_bidding() || l.state() == loan::state_refi_bidding();
    assert!(bidding, E_SEAL_NO_ACCESS);
    assert!(id == loan::request_key_id(l.loan_key()), E_SEAL_NO_ACCESS);
    assert!(nonce != 0, E_SEAL_NO_ACCESS);
    membership::seal_listing(loan::id_of_key(l.loan_key()), ctx.sender())
}

/// `seal_approve_request` after the proof steps: `pass` stands in for what `from_proof_seal` returns, and the funds
/// check answers `funds_ok` and records the publics it was asked about. No pass proof over a `seal_listing` context
/// with a fresh nonce, and no kind-31 key, exist yet.
#[test_only]
public fun seal_approve_request_with_pass_for_testing<C, L>(
    id: vector<u8>,
    l: &ShieldedLoan<C, L>,
    pool_l: &Pool<L>,
    nonce: u256,
    pass: Membership,
    root: u256,
    funds_ok: bool,
    ctx: &TxContext,
): vector<u8> {
    let seal = request_seal(id, l, nonce, ctx);
    let mut seen = vector[];
    approve_request!(l, pool_l, pass, seal, nonce, root, |publics| {
        seen = publics;
        funds_ok
    });
    seen
}

/// `seal_approve_request` with `pass` in place of `from_proof_seal` and the real kind-31 funds check.
#[test_only]
public fun seal_approve_request_with_pass_and_funds_for_testing<C, L>(
    id: vector<u8>,
    l: &ShieldedLoan<C, L>,
    pool_l: &Pool<L>,
    nonce: u256,
    pass: Membership,
    root: u256,
    funds_proof: vector<u8>,
    ctx: &TxContext,
) {
    let seal = request_seal(id, l, nonce, ctx);
    approve_request!(l, pool_l, pass, seal, nonce, root, |publics| funds_read_vk::verify(publics, funds_proof));
}

#[test_only]
public fun abort_codes_for_testing(): vector<u64> { vector[E_SEAL_NO_ACCESS] }
