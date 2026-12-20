/// F8 (keeper point): `keeper_key::point` never aborts and returns the testnet keeper point recorded in
/// `deployments/essey-v4.testnet.json` (`keys.keeperPoint`).
module essey_v4_seal_specs::keeper;

use essey_v4::keeper_key;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

#[mode(spec), ext(spec(prove, target = essey_v4::keeper_key::point))]
fun point_spec(): (u256, u256) {
    let (x, y) = keeper_key::point();
    ensures(x == 3115195194581566608546051051654435620638611577651266936392135122833281923383);
    ensures(y == 18916649078241821902995120848256834946114800886901507603478391788132963576857);
    (x, y)
}
