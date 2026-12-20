pragma circom 2.1.6;
include "circomlib/circuits/comparators.circom";
template T() { signal input a; signal input b; signal output out;
  component aB = Num2Bits(184); aB.in <== a; component bB = Num2Bits(184); bB.in <== b;
  component lt = LessThan(184); lt.in[0] <== a; lt.in[1] <== b;
  signal sel <-- 1; sel * (1 - sel) === 0; out <== sel * (a - b) + b; }
component main = T();
