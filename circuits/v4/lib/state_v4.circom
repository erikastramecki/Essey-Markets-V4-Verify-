pragma circom 2.1.6;

include "circomlib/circuits/poseidon.circom";
include "domains_v4.circom";

// The loan state behind one commitment (design default D-M1). No hash is wider than 14 inputs: sui::poseidon takes
// at most 16.
//   hRound = Poseidon4(DOM_STROUND, reqCommit, close_s, settle_by_s)
//   hCover = Poseidon6(DOM_STCOVER, floor_price, floor_expo, hb_expiry_s, hb_at_s, locked)
//   hCfg   = Poseidon12(DOM_STCFG, feeCommitL, cfgVerL, feeCommitC, cfgVerC, liq_bps, bonus_bps, keeper_liq_bps,
//                       keeper_default_bps, c_dec, l_dec, hb_gap_s)
//   leaf   = Poseidon14(tag, venue, loanKey, borrowerPk, stKey, state, round, nonce, ltv_bps, termsCommit, collNote,
//                       hRound, hCover, hCfg)

template StateRound() {
    signal input reqCommit;
    signal input close_s;
    signal input settle_by_s;
    signal output out;

    component h = Poseidon(4);
    h.inputs[0] <== DOM_STROUND();
    h.inputs[1] <== reqCommit;
    h.inputs[2] <== close_s;
    h.inputs[3] <== settle_by_s;
    out <== h.out;
}

template StateCover() {
    signal input floor_price;
    signal input floor_expo;
    signal input hb_expiry_s;
    signal input hb_at_s;
    signal input locked;
    signal output out;

    component h = Poseidon(6);
    h.inputs[0] <== DOM_STCOVER();
    h.inputs[1] <== floor_price;
    h.inputs[2] <== floor_expo;
    h.inputs[3] <== hb_expiry_s;
    h.inputs[4] <== hb_at_s;
    h.inputs[5] <== locked;
    out <== h.out;
}

// The market snapshot taken at OPEN and never rewritten. Move builds the same hash from the live market and fee
// configs (move/v4/loan/sources/digests.move `market_cfg`).
template StateCfg() {
    signal input feeCommitL;
    signal input cfgVerL;
    signal input feeCommitC;
    signal input cfgVerC;
    signal input liq_bps;
    signal input bonus_bps;
    signal input keeper_liq_bps;
    signal input keeper_default_bps;
    signal input c_dec;
    signal input l_dec;
    signal input hb_gap_s;
    signal output out;

    component h = Poseidon(12);
    h.inputs[0] <== DOM_STCFG();
    h.inputs[1] <== feeCommitL;
    h.inputs[2] <== cfgVerL;
    h.inputs[3] <== feeCommitC;
    h.inputs[4] <== cfgVerC;
    h.inputs[5] <== liq_bps;
    h.inputs[6] <== bonus_bps;
    h.inputs[7] <== keeper_liq_bps;
    h.inputs[8] <== keeper_default_bps;
    h.inputs[9] <== c_dec;
    h.inputs[10] <== l_dec;
    h.inputs[11] <== hb_gap_s;
    out <== h.out;
}

// tag is DOM_ST for a live state and DOM_STPAD for the filler leaf of an action that has no loan. An old leaf is
// always opened under the constant DOM_ST, so a DOM_STPAD leaf never opens as a state.
template StateLeaf() {
    signal input tag;
    signal input venue;
    signal input loanKey;
    signal input borrowerPk;
    signal input stKey;
    signal input state;
    signal input round;
    signal input nonce;
    signal input ltv_bps;
    signal input termsCommit;
    signal input collNote;
    signal input hRound;
    signal input hCover;
    signal input hCfg;
    signal output out;

    component h = Poseidon(14);
    h.inputs[0] <== tag;
    h.inputs[1] <== venue;
    h.inputs[2] <== loanKey;
    h.inputs[3] <== borrowerPk;
    h.inputs[4] <== stKey;
    h.inputs[5] <== state;
    h.inputs[6] <== round;
    h.inputs[7] <== nonce;
    h.inputs[8] <== ltv_bps;
    h.inputs[9] <== termsCommit;
    h.inputs[10] <== collNote;
    h.inputs[11] <== hRound;
    h.inputs[12] <== hCover;
    h.inputs[13] <== hCfg;
    out <== h.out;
}
