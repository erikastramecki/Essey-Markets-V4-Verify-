pragma circom 2.1.6;
template T() { signal input a; signal output out; signal sel <-- 1; sel * (1 - sel) === 0; out <== sel * a; }
component main = T();
