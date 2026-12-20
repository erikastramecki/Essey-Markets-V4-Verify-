pragma circom 2.1.6;

include "../lib/lock.circom";
include "../lib/note.circom";
include "../lib/merkle.circom";
include "../lib/fee_flat.circom";
include "../lib/pad.circom";
include "circomlib/circuits/poseidon.circom";

// SaleSettle, kind 2 (Z1 freeze §3.5). Public outputs, in Move's order: rootOut, nLock, nDummy, hCtx, hOut.
// root is echoed as rootOut because circom lists outputs before public inputs (js4.circom:15-17).
// The winning bid is a Lock5 leaf under roomField, proved against the pool root with a private path, so the
// chain cannot tell which leaf won. The price is the room's posted one; a room with no usable bid ends
// through expire (sale_room.move), so there is no no-winner branch.
// The buyer's change is a note under its bid key: the seller knows its opening but not sk_w, so it can
// neither spend it nor compute its nullifier (joinsplit.circom:30-47).
// The balance line funds no relayer fee, so relayer_fee is fixed to 0; Move rebuilds hCtx with
// addr_field(@0x0) and fee 0. encHash is keccak256(bcs(encs)) mod r of the four ciphertexts finish inserts.
// price gets its 64-bit range in FeeFlat (base), amount_w and unlock_w in Lock5, the two amounts in Note.
function VERSION() {
    return 4;
}

template SaleSettle(levels) {
    signal input price;
    signal input postSalt;
    signal input roomField;
    signal input sellerPk;
    signal input sellerSecret;
    signal input amount_w;
    signal input ownerPk_w;
    signal input ns_w;
    signal input b_w;
    signal input unlock_w;
    signal input lockIndex;
    signal input lockPath[levels];
    signal input root;
    signal input padPk;
    signal input padBlind;
    signal input dummySeed;
    signal input relayerField;
    signal input relayer_fee;
    signal input encHash;

    signal input base;
    signal input fee_bps;
    signal input fee_min;
    signal input fee_max;
    signal input fee_pk;
    signal input tX;
    signal input tY;
    signal input fee_salt;
    signal input cfg_version;
    signal input eph;
    signal input q;
    signal input r;
    signal input fee_commit;

    signal output rootOut;
    signal output nLock;
    signal output nDummy;
    signal output hCtx;
    signal output hOut;

    component posted = Poseidon(3);
    posted.inputs[0] <== DOM_BID();
    posted.inputs[1] <== price;
    posted.inputs[2] <== postSalt;

    component W = Lock5();
    W.field <== roomField;
    W.ownerPk <== ownerPk_w;
    W.ns <== ns_w;
    W.amount <== amount_w;
    W.b <== b_w;
    W.unlock_s <== unlock_w;
    nLock <== W.N;

    component path = MerkleProof(levels);
    path.leaf <== W.lock;
    path.pathIndices <== lockIndex;
    for (var i = 0; i < levels; i++) path.pathElements[i] <== lockPath[i];
    path.root === root;
    rootOut <== root;

    base === price;
    component lane = FeeFlat();
    lane.on <== 1;
    lane.base <== base;
    lane.fee_bps <== fee_bps;
    lane.fee_min <== fee_min;
    lane.fee_max <== fee_max;
    lane.fee_pk <== fee_pk;
    lane.tX <== tX;
    lane.tY <== tY;
    lane.fee_salt <== fee_salt;
    lane.cfg_version <== cfg_version;
    lane.eph <== eph;
    lane.q <== q;
    lane.r <== r;
    lane.fee_commit <== fee_commit;

    component secH = Poseidon(1);
    secH.inputs[0] <== sellerSecret;
    component sellerC = Poseidon(3);
    sellerC.inputs[0] <== DOM_SELLER();
    sellerC.inputs[1] <== sellerPk;
    sellerC.inputs[2] <== secH.out;

    component sBlind = Poseidon(3);
    sBlind.inputs[0] <== DOM_SBLIND();
    sBlind.inputs[1] <== sellerSecret;
    sBlind.inputs[2] <== roomField;
    component sellerOut = Note();
    sellerOut.amount <== price - lane.fee;
    sellerOut.pk <== sellerPk;
    sellerOut.blinding <== sBlind.out;

    component cBlind = Poseidon(2);
    cBlind.inputs[0] <== DOM_RBLIND();
    cBlind.inputs[1] <== ns_w;
    component changeNote = Note();
    changeNote.amount <== amount_w - price;
    changeNote.pk <== ownerPk_w;
    changeNote.blinding <== cBlind.out;

    component saltW = Poseidon(2);
    saltW.inputs[0] <== DOM_ISALT();
    saltW.inputs[1] <== ns_w;
    component claimW = Poseidon(3);
    claimW.inputs[0] <== DOM_ITEM();
    claimW.inputs[1] <== ownerPk_w;
    claimW.inputs[2] <== saltW.out;

    component pad = PadLeaf();
    pad.pk <== padPk;
    pad.blinding <== padBlind;
    component dummy = DummyNull();
    dummy.seed <== dummySeed;
    nDummy <== dummy.out;

    relayer_fee === 0;
    component hc = Poseidon(8);
    hc.inputs[0] <== VERSION();
    hc.inputs[1] <== posted.out;
    hc.inputs[2] <== sellerC.out;
    hc.inputs[3] <== fee_commit;
    hc.inputs[4] <== roomField;
    hc.inputs[5] <== relayerField;
    hc.inputs[6] <== relayer_fee;
    hc.inputs[7] <== encHash;
    hCtx <== hc.out;

    component ho = Poseidon(8);
    ho.inputs[0] <== sellerOut.out;
    ho.inputs[1] <== lane.fee_note;
    ho.inputs[2] <== changeNote.out;
    ho.inputs[3] <== claimW.out;
    ho.inputs[4] <== pad.out;
    ho.inputs[5] <== lane.ephX;
    ho.inputs[6] <== lane.ephY;
    ho.inputs[7] <== lane.fee_ct;
    hOut <== ho.out;
}

component main = SaleSettle(20);
