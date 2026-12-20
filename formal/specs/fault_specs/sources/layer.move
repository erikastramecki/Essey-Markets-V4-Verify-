/// F3 (stored layer): an outer layer `outer::parse_for` returns for `leaf` names this package, carries the leaf's
/// keeper key id as id and as aad, names one of the two pinned sets and holds a blob of exactly 1088 bytes.
/// `action::apply_by!` stores only such a layer (`action.move:455-456`).
module essey_v4_fault_specs::layer;

use essey_v4::outer;
use seal::bf_hmac_encryption::EncryptedObject;

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::outer::parse_for))]
fun parse_for_spec(leaf: u256, bytes: vector<u8>): EncryptedObject {
    let e = outer::parse_for(leaf, bytes);
    ensures(outer::pinned_set(&e) != 0);
    ensures(e.blob().length() == 1088);
    ensures(*e.package_id() == outer::package_id());
    ensures(*e.id() == outer::keeper_key_id(leaf));
    ensures(*e.aad() == option::some(outer::keeper_key_id(leaf)));
    e
}
