#!/bin/bash
# Job 2, second checker: MPU 0.73 refuses Primo-format input ("Unknown certificate type: PRIMO",
# PrimalityProving.pm verify_cert accepts only [MPU - ...]), so PARI's certificate is restated in MPU's ECPP format
# (b from the point, M = N+1-t, Q = M/s; no other change) and verified by MPU's verify_prime.
set -uo pipefail
ROOT=${ROOT:-$HOME/proto}; P=$ROOT/out/prime; cd $P
L=$(cat l.value.txt | awk '{print $3}')
conv() { python3 -I - "$1" "$L" <<'PY'
import ast, sys
c = ast.literal_eval(open(sys.argv[1]).read().strip())
out = ["[MPU - Primality Certificate]", "Version 1.0", "", "Proof for:", "N " + sys.argv[2], ""]
for N, t, s, a, (x, y) in c:
    m = N + 1 - t
    out += ["Type ECPP", f"N {N}", f"A {a % N}", f"B {(y * y - x ** 3 - a * x) % N}", f"M {m}", f"Q {m // s}",
            f"X {x % N}", f"Y {y % N}", ""]
print("\n".join(out))
PY
}
verify_mpu() { perl -MMath::Prime::Util=verify_prime,prime_set_config -e '
  prime_set_config(verbose => 1); local $/; open my $f, "<", $ARGV[0] or die; my $c = <$f>;
  print verify_prime($c) ? "MPU verify_prime: VALID\n" : "MPU verify_prime: INVALID\n"' "$1"; }
conv l.primecert.gp > l.mpu.cert && conv l.primecert.bad.gp > l.mpu.bad.cert
sha256sum l.mpu.cert >> cert.sha256
verify_mpu l.mpu.cert 2>&1 | tee mpu2.out
{ echo "negative (a4+1 in step 1, MPU format):"; verify_mpu l.mpu.bad.cert 2>&1 | tail -1; } | tee -a negatives.out
