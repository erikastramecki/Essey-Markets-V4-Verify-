/// M9: the two horizons `assert_proved` offers the verifier are the end of the clock's hour and the end of the next.
module essey_v4_membership_specs::horizon;

use essey_v4_membership::membership;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

#[mode(spec), ext(spec(prove, ignore_abort))]
fun horizons_bounds(now_ms: u64): (u64, u64) {
    let (near, far) = membership::horizons_for_testing(now_ms);
    ensures(near > now_ms);
    ensures(near.to_int().sub(now_ms.to_int()).lte(3_600_000u64.to_int()));
    ensures(near % 3_600_000 == 0);
    ensures(far.to_int() == near.to_int().add(3_600_000u64.to_int()));
    (near, far)
}
