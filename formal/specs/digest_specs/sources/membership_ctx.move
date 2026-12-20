/// D2, D3 and D6 for the membership package. `DOM_MCTX` (membership.move:36) has no getter: `context_of_spec`
/// holds only while the deployed constant is the literal of `tags::dom_mctx`.
module essey_v4_digest_specs::membership_ctx;

use essey_v4_digest_specs::tags;
use essey_v4_membership::membership;
use sui::bcs;
use sui::poseidon::poseidon_bn254;

#[mode(spec), ext(spec_only)]
use prover::prover::{ensures, requires};

#[ext(pure)]
public(package) fun context_input(
    domain: u256,
    room_lo: u256,
    room_hi: u256,
    bind_lo: u256,
    bind_hi: u256,
): vector<u256> {
    vector[1871440201759651492984, domain, room_lo, room_hi, bind_lo, bind_hi]
}

#[ext(pure)]
fun lanes_words(
    tag: u256,
    context: u256,
    horizon_ms: u64,
    epoch: u64,
    ax: u256,
    ay: u256,
    nonce: u256,
): vector<u8> {
    let mut b = bcs::to_bytes(&tag);
    b.append(bcs::to_bytes(&context));
    b.append(bcs::to_bytes(&(horizon_ms as u256)));
    b.append(bcs::to_bytes(&(epoch as u256)));
    b.append(bcs::to_bytes(&ax));
    b.append(bcs::to_bytes(&ay));
    b.append(bcs::to_bytes(&nonce));
    b
}

/// The room and the binding each enter as the two halves `halves` reads from their 32 bytes.
#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_membership::membership::context_of))]
fun context_of_spec(domain: u256, room: ID, bind: vector<u8>): u256 {
    let h = membership::context_of(domain, room, bind);
    let (room_lo, room_hi) = membership::halves(&room.to_bytes());
    let (bind_lo, bind_hi) = membership::halves(&bind);
    let input = context_input(domain, room_lo, room_hi, bind_lo, bind_hi);
    ensures(bind.length() == 32);
    ensures(h == poseidon_bn254(&input));
    ensures(input.length() == 6);
    ensures(input[0] == tags::dom_mctx());
    h
}

#[mode(spec), ext(spec(prove))]
fun context_bound_spec(
    domain: u256,
    room_lo: u256,
    room_hi: u256,
    bind_lo: u256,
    bind_hi: u256,
    domain2: u256,
    room_lo2: u256,
    room_hi2: u256,
    bind_lo2: u256,
    bind_hi2: u256,
) {
    requires(
        context_input(domain, room_lo, room_hi, bind_lo, bind_hi)
            == context_input(domain2, room_lo2, room_hi2, bind_lo2, bind_hi2),
    );
    ensures(domain == domain2 && room_lo == room_lo2 && room_hi == room_hi2);
    ensures(bind_lo == bind_lo2 && bind_hi == bind_hi2);
}

#[ext(pure)]
fun same_32(a: &vector<u8>, b: &vector<u8>): bool {
    a[0] == b[0] && a[1] == b[1] && a[2] == b[2] && a[3] == b[3] && a[4] == b[4] && a[5] == b[5] && a[6] == b[6]
        && a[7] == b[7] && a[8] == b[8] && a[9] == b[9] && a[10] == b[10] && a[11] == b[11] && a[12] == b[12] &&
        a[13] == b[13] && a[14] == b[14] && a[15] == b[15] && a[16] == b[16] && a[17] == b[17] && a[18] == b[18]
        && a[19] == b[19] && a[20] == b[20] && a[21] == b[21] && a[22] == b[22] && a[23] == b[23] && a[24] ==
        b[24] && a[25] == b[25] && a[26] == b[26] && a[27] == b[27] && a[28] == b[28] && a[29] == b[29] && a[30]
        == b[30] && a[31] == b[31]
}

/// D3 for the two halves: 32 bytes with equal halves are the same 32 bytes.
#[mode(spec), ext(spec(prove, ignore_abort))]
fun halves_bound_spec(a: &vector<u8>, b: &vector<u8>) {
    requires(a.length() == 32 && b.length() == 32);
    let (a_lo, a_hi) = membership::halves(a);
    let (b_lo, b_hi) = membership::halves(b);
    ensures(a_lo != b_lo || a_hi != b_hi || same_32(a, b));
}

/// D6 for the seven public lanes: tag, ctx, horizon_ms, epoch, issuerAx, issuerAy, nonce, 32 bytes each.
#[mode(spec), ext(spec(prove, ignore_abort, target = essey_v4_membership::membership::input_lanes))]
fun input_lanes_spec(
    tag: u256,
    context: u256,
    horizon_ms: u64,
    epoch: u64,
    ax: u256,
    ay: u256,
    nonce: u256,
): vector<u8> {
    let out = membership::input_lanes(tag, context, horizon_ms, epoch, ax, ay, nonce);
    ensures(out == lanes_words(tag, context, horizon_ms, epoch, ax, ay, nonce));
    ensures(out.length() == 224);
    out
}

#[mode(spec), ext(spec(prove))]
fun lanes_bound_spec(
    tag: u256,
    context: u256,
    horizon_ms: u64,
    epoch: u64,
    ax: u256,
    ay: u256,
    nonce: u256,
    tag2: u256,
    context2: u256,
    horizon_ms2: u64,
    epoch2: u64,
    ax2: u256,
    ay2: u256,
    nonce2: u256,
) {
    requires(
        lanes_words(tag, context, horizon_ms, epoch, ax, ay, nonce)
            == lanes_words(tag2, context2, horizon_ms2, epoch2, ax2, ay2, nonce2),
    );
    ensures(tag == tag2 && context == context2 && horizon_ms == horizon_ms2 && epoch == epoch2);
    ensures(ax == ax2 && ay == ay2 && nonce == nonce2);
}
