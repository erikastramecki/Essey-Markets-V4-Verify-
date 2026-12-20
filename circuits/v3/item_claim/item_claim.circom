pragma circom 2.1.6;

include "../lib/note.circom";
include "../lib/domains.circom";
include "circomlib/circuits/poseidon.circom";

// ItemClaim, kind 4. No fee_lane (master §2.5, decision C-1): the sale fee is
// taken in SaleSettle. Three public outputs, in this order: itemClaimC, Ni, hCtx.
// hCtx = Poseidon3(roomField, recipientField, relayerField). roomField is the
// sale_key (E-2, E-34), not field(room_id). recipientField and relayerField are
// field(address) = address mod R, and both are Poseidon inputs of hCtx.
// No DivRem and no LessThan, LessEqThan, or GreaterThan in this circuit.
template ItemClaim() {
    signal input claimSk;
    signal input claimSalt;
    signal input roomField;
    signal input recipientField;
    signal input relayerField;

    signal output itemClaimC;
    signal output Ni;
    signal output hCtx;

    component pk = NotePk();
    pk.sk <== claimSk;

    component c = Poseidon(3);
    c.inputs[0] <== DOM_ITEM();
    c.inputs[1] <== pk.pk;
    c.inputs[2] <== claimSalt;
    itemClaimC <== c.out;

    component n = Poseidon(3);
    n.inputs[0] <== DOM_INULL();
    n.inputs[1] <== claimSk;
    n.inputs[2] <== roomField;
    Ni <== n.out;

    component hc = Poseidon(3);
    hc.inputs[0] <== roomField;
    hc.inputs[1] <== recipientField;
    hc.inputs[2] <== relayerField;
    hCtx <== hc.out;
}

component main = ItemClaim();
