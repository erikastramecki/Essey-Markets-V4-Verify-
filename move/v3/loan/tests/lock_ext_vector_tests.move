/// The lock-ext vectors `packages/sdk-v3/test/ext.test.ts` asserts `collLockExt` gives, carried over from the R1
/// `liquidation_tests.move` (`git show 094df65f9`), which Z1 lane L deleted; `open_lock_ext` and `topup_lock_ext`
/// did not change.
#[test_only]
module essey_v3::lock_ext_vector_tests;

use essey_v3::liquidation;
use std::unit_test::assert_eq;

#[test]
fun the_lock_ext_vectors_are_the_sdk_s() {
    let ids = vector[@0x1, @0x2, @0x3].map!(|a| object::id_from_address(a));
    assert_eq!(
        liquidation::open_lock_ext(ids[0], ids[1], ids[2], @0x0),
        15178813009186072005923588964600970799777913058459923591035424574210177504511,
    );
    assert_eq!(
        liquidation::topup_lock_ext(ids[0], ids[1], ids[2]),
        9156949543079963292389675607066836665446291634380468192738142556786674615571,
    );
    let high = object::id_from_address(@0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff);
    let tens = object::id_from_address(@0x0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a);
    assert_eq!(
        liquidation::open_lock_ext(high, tens, object::id_from_address(@0x0), @0xE1A7),
        10405511718212351592977396038545926161873896640311079791085227722825430644489,
    );
    assert_eq!(
        liquidation::open_lock_ext(
            ids[0], ids[1], ids[2], @0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
        ),
        14705516291306851350826726362295269664217599146010431227403261430093643616590,
    );
}
