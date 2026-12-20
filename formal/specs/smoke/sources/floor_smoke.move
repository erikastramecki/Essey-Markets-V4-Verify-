/// U-1 and U-6 (heartbeat loops): `heartbeat_floor` aborts exactly when `k` is not one of the steps 1, 4, 8.
module essey_v4_formal_smoke::floor_smoke;

use essey_v4::floor;

#[mode(spec), ext(spec_only)]
use prover::prover::asserts;

/// First loop (`while (low / scale >= 1000) scale = scale * 10`): the divisor stays positive.
#[mode(spec), ext(spec_only(loop_inv(target = essey_v4::floor::heartbeat_floor, label = 0)), no_abort)]
fun scale_inv(scale: u64): bool {
    scale >= 1
}

/// Second loop (the rung search): the index stays inside `FLOOR_RUNGS`.
#[mode(spec), ext(spec_only(loop_inv(target = essey_v4::floor::heartbeat_floor, label = 1)), no_abort)]
fun rung_inv(i: u64, rungs: vector<u64>): bool {
    i <= rungs.length()
}

#[mode(spec), ext(spec(prove, target = essey_v4::floor::heartbeat_floor))]
fun heartbeat_floor_spec(low: u64, k: u64): u64 {
    asserts(k == 1 || k == 4 || k == 8);
    floor::heartbeat_floor(low, k)
}
