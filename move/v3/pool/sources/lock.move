/// The one Move Lock4 (`circuits/v3/lib/lock.circom:11-37`, C §4.3), which `essey_v3_sale::sale_room` and
/// `essey_v3::loan` both open a lock with (design decision 0176 § 0224 (A)).
module privacy_v3::lock;

use essey_v3_config::domains;
use sui::poseidon::poseidon_bn254;

/// `Poseidon3(amount, Poseidon4(DOM_LOCK, field, owner_pk, Poseidon1(ns)), blind)`. Every input must be below R.
public fun lock4(field: u256, owner_pk: u256, ns: u256, amount: u256, blind: u256): u256 {
    let lock_pk = poseidon_bn254(&vector[
        domains::dom_lock(), field, owner_pk, poseidon_bn254(&vector[ns]),
    ]);
    poseidon_bn254(&vector[amount, lock_pk, blind])
}
