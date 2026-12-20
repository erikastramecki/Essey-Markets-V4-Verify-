pragma circom 2.1.6;
include "circomlib/circuits/comparators.circom";
template T() { signal input a; signal input b; signal output out; component n = Num2Bits(8); n.in <== a; signal sel <-- 1; sel * (1 - sel) === 0; out <== sel * (a - b) + b; }
component main = T();
