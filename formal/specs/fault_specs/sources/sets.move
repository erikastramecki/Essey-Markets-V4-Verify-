/// F3, F4 (set selection and responders): `outer::pinned_set` answers 1 only for threshold 2 over three services and
/// 2 only for threshold 3 over five; `outer::responder_keys` returns only for as many indices as keys and at least
/// the set's threshold; `outer::pinned_public_keys` is the whole set. Nothing here says `pinned_public_keys` returns:
/// the VM decodes each pinned key as a G2 point and aborts on an invalid one, which the model does not
/// (`TRUST-LEDGER.md`, pinned Seal keys).
module essey_v4_fault_specs::sets;

use essey_v4::outer;
use seal::bf_hmac_encryption::{EncryptedObject, PublicKey};

#[mode(spec), ext(spec_only)]
use prover::prover::ensures;

#[mode(spec), ext(spec(prove, target = essey_v4::outer::pinned_set))]
fun pinned_set_spec(e: &EncryptedObject): u8 {
    let set = outer::pinned_set(e);
    ensures(set <= 2);
    ensures(set != 1 || e.threshold() == 2 && e.services().length() == 3);
    ensures(set != 2 || e.threshold() == 3 && e.services().length() == 5);
    set
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::outer::responder_keys))]
fun responder_keys_spec(set: u8, key_indices: &vector<u64>, key_count: u64): vector<PublicKey> {
    let keys = outer::responder_keys(set, key_indices, key_count);
    ensures(key_indices.length() == key_count);
    ensures(set != 1 || key_count >= 2);
    ensures(set == 1 || key_count >= 3);
    keys
}

#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4::outer::pinned_public_keys))]
fun pinned_public_keys_spec(set: u8): vector<PublicKey> {
    let keys = outer::pinned_public_keys(set);
    ensures(set != 1 || keys.length() == 3);
    ensures(set == 1 || keys.length() == 5);
    keys
}
