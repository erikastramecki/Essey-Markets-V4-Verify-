/// A1 and L2.8. `floors` is the three heartbeat floors of the lower live price, in the order of the steps 1, 4, 8,
/// and never aborts. `hb_gap_s` is 120 s on a market bound to the stand-in oracle and 3,000 s on every other one.
/// The value, band and monotonicity theorems of `heartbeat_floor` (L2.11 to L2.13) are in `lean/Proofs/FloorSpec.lean`
/// and, against this package's generated model, `lean/Proofs/FloorMath.lean`.
module essey_v4_loan_math_specs::floor_math;

use essey_v3_market::market::Market;
use essey_v3_market::price::Reading;
use essey_v3_oracle_local::standin_oracle::StandinOracle;
use essey_v4::floor;
use std::type_name;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

#[mode(spec), ext(spec(prove, target = essey_v4::floor::floors))]
fun floors_spec(r: &Reading): vector<u64> {
    let low = r.spot().min(r.ema());
    let out = floor::floors(r);
    ensures(out.length() == 3);
    ensures(out[0] == floor::heartbeat_floor(low, 1));
    ensures(out[1] == floor::heartbeat_floor(low, 4));
    ensures(out[2] == floor::heartbeat_floor(low, 8));
    out
}

#[mode(spec), ext(spec(prove, target = essey_v4::floor::hb_gap_s))]
fun hb_gap_s_spec<C, L>(m: &Market<C, L>): u64 {
    let (oracle, _) = m.oracle_of();
    let gap = floor::hb_gap_s(m);
    ensures(gap == if (oracle == type_name::with_original_ids<StandinOracle>()) 120 else 3_000);
    gap
}
