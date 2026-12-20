pragma circom 2.1.6;

include "circomlib/circuits/comparators.circom";
include "circomlib/circuits/poseidon.circom";
include "../../v3/lib/range.circom";
include "domains_v4.circom";

// On-chain spending caps, mechanism A. A capped note is a pool note Poseidon3(amount, cpk, blinding) whose key is a
// tagged hash, LockV4's precedent (lock_v4.circom:8-10): JoinSplit2 needs Poseidon1(sk) = pk
// (../../v3/lib/joinsplit.circom:30-36), so only JoinSplitC (joinsplit_c.circom) opens one.
// capId = Poseidon4(DOM_CAPID, ownerPk, agentPk, capKey), cpk = Poseidon2(DOM_CAPPK, capId),
// nk = Poseidon3(DOM_CAPNK, capId, capKey).
// capKey alone keys nothing: nk, the state blind, the state nullifier and the owner-read pad all hold capId, so a
// second cap made on a reused capKey shares no nullifier and no pad with the first (review round 1, LOW-1).
template CapId() {
    signal input ownerPk;
    signal input agentPk;
    signal input capKey;
    signal output capId;
    signal output cpk;
    signal output nk;

    component id = Poseidon(4);
    id.inputs[0] <== DOM_CAPID();
    id.inputs[1] <== ownerPk;
    id.inputs[2] <== agentPk;
    id.inputs[3] <== capKey;
    capId <== id.out;

    component pk = Poseidon(2);
    pk.inputs[0] <== DOM_CAPPK();
    pk.inputs[1] <== id.out;
    cpk <== pk.out;

    component n = Poseidon(3);
    n.inputs[0] <== DOM_CAPNK();
    n.inputs[1] <== id.out;
    n.inputs[2] <== capKey;
    nk <== n.out;
}

// params = capAct + 2^64 capWin + 2^128 winLen_s + 2^160 expiry_s. The limbs are 64, 64, 32 and 64 bits, so the
// packing is injective and under 2^224. winLen_s is 32 bits because the next limb starts 32 bits above it.
template CapParams() {
    signal input capAct;
    signal input capWin;
    signal input winLen_s;
    signal input expiry_s;
    signal output params;

    component actR = U64();
    actR.in <== capAct;
    component winR = U64();
    winR.in <== capWin;
    component lenR = Range(32);
    lenR.in <== winLen_s;
    component expR = U64();
    expR.in <== expiry_s;

    params <== capAct + (1 << 64) * capWin + (1 << 128) * winLen_s + (1 << 160) * expiry_s;
}

// leaf = Poseidon7(DOM_CAPST, capId, params, winStart_s, total, seq, Poseidon5(DOM_CAPBL, capId, capKey, seq, ephX)).
// ephX is the lane.ephX (../../v3/lib/fee_lane.circom:122) of the proof that WRITES the leaf, so a step proved
// twice writes two leaves (review round 2, MEDIUM-1). The proof that consumes the leaf takes the writer's ephX as a
// private input: it is argument 7 of the writing call.
template CapState() {
    signal input capId;
    signal input params;
    signal input winStart_s;
    signal input total;
    signal input seq;
    signal input capKey;
    signal input ephX;
    signal output leaf;

    component blind = Poseidon(5);
    blind.inputs[0] <== DOM_CAPBL();
    blind.inputs[1] <== capId;
    blind.inputs[2] <== capKey;
    blind.inputs[3] <== seq;
    blind.inputs[4] <== ephX;

    component st = Poseidon(7);
    st.inputs[0] <== DOM_CAPST();
    st.inputs[1] <== capId;
    st.inputs[2] <== params;
    st.inputs[3] <== winStart_s;
    st.inputs[4] <== total;
    st.inputs[5] <== seq;
    st.inputs[6] <== blind.out;
    leaf <== st.out;
}

// nul = Poseidon4(DOM_CAPNUL, capId, capKey, seq): no leaf, no tree index and no ephX in it, so one sequence number
// of one cap is consumed once however often its leaf sits in the tree and whichever proofs wrote it.
template CapNul() {
    signal input capId;
    signal input capKey;
    signal input seq;
    signal output nul;

    component h = Poseidon(4);
    h.inputs[0] <== DOM_CAPNUL();
    h.inputs[1] <== capId;
    h.inputs[2] <== capKey;
    h.inputs[3] <== seq;
    nul <== h.out;
}

// One agent spend against a cap. `ok` is 1 exactly when
//   winStart_s <= now_s                       (R7: no window that starts ahead of the spend)
//   1 <= spend <= capAct                      (B3: a zero spend would race the owner's calls for the state)
//   totalNext <= capWin
//   now_s + 120 <= expiry_s                   (120 s is the lag Move allows now_s, action.move:509-514)
// roll = winStart_s + winLen_s <= now_s restarts the window at now_s with total 0, else the total carries.
// now_s may trail the chain clock by those 120 s, so a window can start up to 120 s early (R7): that is the
// bound, and why the owner tool keeps winLen_s at an hour or more.
// The caller ranges capAct, capWin, winLen_s and expiry_s (CapParams); the four ranged here are the rest. Sums stay
// under 2^65: winStart_s + winLen_s < 2^64 + 2^32, total + spend < 2^65, now_s + 120 < 2^64 + 2^7.
template CapStep() {
    signal input capAct;
    signal input capWin;
    signal input winLen_s;
    signal input expiry_s;
    signal input winStart_s;
    signal input total;
    signal input now_s;
    signal input spend;
    signal output winStartNext;
    signal output totalNext;
    signal output ok;

    component startR = U64();
    startR.in <== winStart_s;
    component totalR = U64();
    totalR.in <== total;
    component nowR = U64();
    nowR.in <== now_s;
    component spendR = U64();
    spendR.in <== spend;

    component started = LessEqThan(64);
    started.in[0] <== winStart_s;
    started.in[1] <== now_s;

    component roll = LessEqThan(65);
    roll.in[0] <== winStart_s + winLen_s;
    roll.in[1] <== now_s;
    winStartNext <== roll.out * (now_s - winStart_s) + winStart_s;
    signal carried <== (1 - roll.out) * total;
    totalNext <== carried + spend;

    component idle = IsZero();
    idle.in <== spend;
    component actOk = LessEqThan(64);
    actOk.in[0] <== spend;
    actOk.in[1] <== capAct;

    component winOk = LessEqThan(65);
    winOk.in[0] <== totalNext;
    winOk.in[1] <== capWin;

    component live = LessEqThan(65);
    live.in[0] <== now_s + 120;
    live.in[1] <== expiry_s;

    signal moved <== (1 - idle.out) * actOk.out;
    signal capsOk <== moved * winOk.out;
    signal timeOk <== started.out * live.out;
    ok <== capsOk * timeOk;
}

// The owner's read. pad(i) = Poseidon6(DOM_CAPCT, capId, capKey, seq, ephX, i),
// ct0 = total + 2^64 change + 2^128 winStart_s + pad(0), ct1 = params + pad(1): field additions, fee_ct's
// construction (../../v3/lib/fee_lane.circom:19). The caller ranges total, change and winStart_s to 64 bits, so the
// first row unpacks one way.
// ephX is the fee lane's ephemeral point (fee_lane.circom:122), fresh in every proof and a call argument the owner
// reads beside cap_ct. Without it two proofs on one state shared a pad, and the difference of their rows was the
// difference of their plaintexts (review round 1, MEDIUM-1).
template CapCt() {
    signal input capId;
    signal input capKey;
    signal input seq;
    signal input ephX;
    signal input total;
    signal input change;
    signal input winStart_s;
    signal input params;
    signal output ct0;
    signal output ct1;

    component pad[2];
    for (var i = 0; i < 2; i++) {
        pad[i] = Poseidon(6);
        pad[i].inputs[0] <== DOM_CAPCT();
        pad[i].inputs[1] <== capId;
        pad[i].inputs[2] <== capKey;
        pad[i].inputs[3] <== seq;
        pad[i].inputs[4] <== ephX;
        pad[i].inputs[5] <== i;
    }
    ct0 <== total + (1 << 64) * change + (1 << 128) * winStart_s + pad[0].out;
    ct1 <== params + pad[1].out;
}
