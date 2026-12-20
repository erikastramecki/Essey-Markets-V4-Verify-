# Baby Jubjub facts used by ARG-GLUE-2-SIX.
# Edwards a, d: circomlib 2.0.5 babyjub.circom:37-38 and montgomery.circom MontgomeryDouble:126-127
# (the same two lines in MontgomeryAdd:94-95). A, B are the vars at montgomery.circom:129-130
# (MontgomeryAdd:97-98 is the same formula). The double's pin is montgomery.circom:138:
#   lamda * (2*B*in[1]) === (3*x1_2 + 2*A*in[0] + 1)
p = 21888242871839275222246405745257275088548364400416034343698204186575808495617
l = 2736030358979909402780800718157159386076813972158567259200215660948447373041
a, d = 168700, 168696
A = 2 * (a + d) * pow(a - d, -1, p) % p
B = 4 * pow(a - d, -1, p) % p
leg = lambda x: pow(x % p, (p - 1) // 2, p)
num = lambda u: (3 * u * u + 2 * A * u + 1) % p
print("a is a square:", leg(a) == 1, "| d is a non-square:", leg(d) == p - 1)
print("Montgomery A =", A, " B =", B)
print("2*B != 0 (denominator 2*B*v vanishes iff v = 0):", (2 * B) % p != 0)
print("A^2 - 4 is a non-square (only affine v = 0 point is (0,0)):", leg(A * A - 4) == p - 1)
print("numerator 3u^2+2Au+1 at u=0:", num(0), "(so (0,0) gives 0*lamda = 1, no witness)")
print("lamda free on a curve point (needs v=0 and numerator 0):", False)
print("u = -1 needs B v^2 = (-1)^3 + A - 1 = A - 2; (A - 2)/B is a non-square:", leg((A - 2) * pow(B, -1, p)) == p - 1)
print("2^148 < l, 2^250 < l < 2^251:", 2**148 < l < 2**251, 2**250 < l)
print("segment-local doublings use exponent <= 147 < log2(l):", 2**147 < l < 2**251)
