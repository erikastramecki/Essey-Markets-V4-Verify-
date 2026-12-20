/// TEST-ONLY. Reads this package's stand-in into an `essey_v3_market` Reading.
/// A market bound to `StandinOracle` and to the stand-in object's id accepts nothing else.
/// Testnet markets bind `essey_v3_oracle_pyth` instead.
module essey_v3_oracle_local::standin_oracle;

use essey_v3_market::price::{Self, Reading};
use essey_v3_oracle_local::standin::{Self, PriceInfoObject};
use sui::clock::Clock;

public struct StandinOracle has drop {}

public fun read(obj: &PriceInfoObject, clock: &Clock): Reading {
    let info = standin::price_info(obj);
    let spot = standin::spot(info);
    let ema = standin::ema(info);
    price::new(
        StandinOracle {},
        object::id(obj),
        standin::is_negative(&spot),
        standin::magnitude(&spot),
        standin::conf(&spot),
        standin::timestamp(&spot),
        standin::is_negative(&ema),
        standin::magnitude(&ema),
        standin::conf(&ema),
        standin::timestamp(&ema),
        standin::expo_negative(&spot),
        standin::expo_magnitude(&spot),
        clock,
    )
}
