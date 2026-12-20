pragma circom 2.1.6;

include "../interest.circom";

// Test harness. The two outputs are the only public signals (2 <= 8).
template InterestMain() {
    signal input principal;
    signal input rate_bps;
    signal input term_ms;
    signal input q_term;
    signal input r_term;
    signal input q_intr;
    signal input r_intr;
    signal output owed;
    signal output term_s;

    component g = Interest();
    g.principal <== principal;
    g.rate_bps <== rate_bps;
    g.term_ms <== term_ms;
    g.q_term <== q_term;
    g.r_term <== r_term;
    g.q_intr <== q_intr;
    g.r_intr <== r_intr;
    owed <== g.owed;
    term_s <== g.term_s;
}

component main = InterestMain();
