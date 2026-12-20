#!/bin/bash
# Batch 3 job 2: primality certificate for the Baby Jubjub subgroup order l (D section 5).
set -uo pipefail
ROOT=${ROOT:-$HOME/proto}; P=$ROOT/out/prime; S=$ROOT/ship; mkdir -p $P && cd $P
L=$(python3 -c 'n = 21888242871839275222246405745257275088614511777268538073601725287587578984328; assert n % 8 == 0; print(n // 8)')
echo "l = $L (EIP-2494 order / 8)" | tee l.value.txt
gp --version-short > gp.version 2>&1; dpkg -l pari-gp | grep '^ii' >> gp.version
perl -MMath::Prime::Util -MMath::Prime::Util::GMP -e 'print "Math::Prime::Util $Math::Prime::Util::VERSION, Math::Prime::Util::GMP $Math::Prime::Util::GMP::VERSION\n"' > mpu.version 2>&1
dpkg -l pari-gp libmath-prime-util-perl libmath-prime-util-gmp-perl | grep '^ii' >> mpu.version
rm -f l.primecert.gp l.primecert.txt l.primo.cert
/usr/bin/time -v gp -q -s 1G > pari.out 2> pari.time <<GP
l = $L;
print("isprime(l) ", isprime(l));
c = primecert(l);
write("l.primecert.gp", c);
write("l.primecert.txt", primecertexport(c, 0));
write("l.primo.cert", primecertexport(c, 1));
print("steps ", #c);
print("primecertisvalid(c) [same implementation, PARI] ", primecertisvalid(c));
GP
cat pari.out
sha256sum l.primecert.gp l.primecert.txt l.primo.cert | tee cert.sha256
verify_mpu() { perl -MMath::Prime::Util=verify_prime,prime_set_config -e '
  prime_set_config(verbose => 1); local $/; open my $f, "<", $ARGV[0] or die; my $c = <$f>;
  print verify_prime($c) ? "MPU verify_prime: VALID\n" : "MPU verify_prime: INVALID\n"' "$1"; }
verify_mpu l.primo.cert > mpu.out 2>&1; cat mpu.out
python3 -I $S/verify_ecpp.py l.primecert.gp $L > py.out 2>&1; cat py.out
# Each checker must refuse a corrupted certificate: change the curve coefficient a4 of the first step.
python3 -I - l.primecert.gp > l.primecert.bad.gp <<'PY'
import ast, sys; c = ast.literal_eval(open(sys.argv[1]).read().strip()); c[0][3] += 1; print(c)
PY
# MPU's negative is prime2.sh's l.mpu.bad.cert: MPU 0.73 refuses every Primo-format file, so a Primo negative shows nothing.
{ echo "negative (a4+1 in step 1):"; python3 -I $S/verify_ecpp.py l.primecert.bad.gp $L 2>&1 | tail -1;
  gp -q <<< "print(\"PARI primecertisvalid on bad: \", primecertisvalid(read(\"l.primecert.bad.gp\")))" 2>&1; } | tee negatives.out
