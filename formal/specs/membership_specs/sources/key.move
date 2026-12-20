/// M5, M6, M8: the three functions that create or write a `PassKey`. `PassKey` has private fields and the package
/// has no spec accessor, so these specs state only what the arguments show. The field-level results (version up
/// by one, epoch up by one, the rest unchanged) are Lean theorems over the same rendered functions, in
/// `lean/Proofs/MembershipKey.lean`.
module essey_v4_membership_specs::key;

use essey_v4_membership::membership::{Self, PassAdminCap, PassKey};

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

const R: u256 = 21888242871839275222246405745257275088548364400416034343698204186575808495617;

#[mode(spec), ext(spec(prove, ignore_abort))]
fun rotate_canonical_point(cap: &mut PassAdminCap, key: &mut PassKey, ax: u256, ay: u256) {
    membership::rotate(cap, key, ax, ay);
    ensures(ax < R);
    ensures(ay < R);
    ensures(!(ax == 0 && ay == 1));
}

/// A rotation followed by an epoch bump returns only for a canonical point. No argument of `bump_epoch` shows the
/// epoch, so this spec says nothing about it; it makes the prover render `bump_epoch`, which `Step` and the epoch
/// theorems in `lean/Proofs/MembershipKey.lean` are about.
#[mode(spec), ext(spec(prove, ignore_abort))]
fun rotate_then_bump_epoch(cap: &mut PassAdminCap, key: &mut PassKey, ax: u256, ay: u256) {
    membership::rotate(cap, key, ax, ay);
    membership::bump_epoch(cap, key);
    ensures(ax < R);
    ensures(ay < R);
    ensures(!(ax == 0 && ay == 1));
}

#[mode(spec), ext(spec(prove, ignore_abort))]
fun new_pass_key_role(cap: &PassAdminCap, role: u8, ctx: &mut TxContext): ID {
    let id = membership::new_pass_key(cap, role, ctx);
    ensures(role == 0 || role == 1);
    id
}
