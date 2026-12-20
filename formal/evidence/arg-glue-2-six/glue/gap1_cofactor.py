# Gap 1: Baby Jubjub cofactor facts. Run: python3 -I gap1_cofactor.py
import os, sys, random, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bjj import p, a, d, l, B8, O, on_curve, add, mul, point_from_y

rng = random.Random(20261204)
EIP2494_ORDER = 21888242871839275222246405745257275088614511777268538073601725287587578984328

def mr(n, bases):
    d_, s = n - 1, 0
    while d_ % 2 == 0:
        d_ //= 2; s += 1
    for b in bases:
        x = pow(b, d_, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True

def jacobi(a_, n):
    a_ %= n; r = 1
    while a_:
        while a_ % 2 == 0:
            a_ //= 2
            if n % 8 in (3, 5): r = -r
        a_, n = n, a_
        if a_ % 4 == 3 and n % 4 == 3: r = -r
        a_ %= n
    return r if n == 1 else 0

def strong_lucas(n):
    D = 5
    while jacobi(D, n) != -1:
        D = -D - 2 if D > 0 else -D + 2
    P_, Q = 1, (1 - D) // 4
    dd, s = n + 1, 0
    while dd % 2 == 0:
        dd //= 2; s += 1
    U, V, Qk = 0, 2, 1
    inv2 = pow(2, -1, n)
    for bit in bin(dd)[2:]:
        U, V = U * V % n, (V * V - 2 * Qk) % n
        Qk = Qk * Qk % n
        if bit == '1':
            U, V = (P_ * U + V) * inv2 % n, (D * U + P_ * V) * inv2 % n
            Qk = Qk * Q % n
    if U == 0 or V == 0:
        return True
    for _ in range(s - 1):
        V = (V * V - 2 * Qk) % n; Qk = Qk * Qk % n
        if V == 0:
            return True
    return False

small_primes = [q for q in range(2, 320) if all(q % r for r in range(2, int(q ** 0.5) + 1))][:64]
rand_bases = [rng.randrange(2, l - 2) for _ in range(64)]
print("l bits:", l.bit_length())
# self-test of the two tests, so a test that always says True is caught
assert mr(2047, [2]) and not strong_lucas(2047), "2047: base-2 strong pseudoprime, Lucas must reject"
assert not mr(561, small_primes) and not strong_lucas(561)
assert not mr(p * l, small_primes) and not strong_lucas(p * l)
assert mr(p, small_primes) and strong_lucas(p) and strong_lucas(1000003)
print("self-test: 2047 MR(2)=pass Lucas=reject; 561 and p*l rejected by both; p and 1000003 accepted by both: OK")
print("l trial division by primes < 10^5: no factor:", all(l % q for q in range(2, 100000)))
print("Miller-Rabin, 64 smallest prime bases:", mr(l, small_primes))
print("Miller-Rabin, 64 random bases (seed 20261204):", mr(l, rand_bases))
print("strong Lucas (Selfridge) -> with base-2 MR this is BPSW:", strong_lucas(l))
print("NOTE: probabilistic. Pocklington needs >= 126 factored bits of l-1; only 2^4*3*5*11^2*17*967 found,"
      " 222-bit cofactor composite and unfactored (factor_probe.out). No deterministic certificate here.")

print("Base8 on curve:", on_curve(B8), " Base8 != O:", B8 != O)
print("l*Base8 == O:", mul(l, B8) == O)

# a point of order exactly 8: T = l*P with 4T != O, 8T = O
T8 = None
while T8 is None:
    P = point_from_y(rng.randrange(p))
    if P is None: continue
    T = mul(l, P)
    if mul(4, T) != O and mul(8, T) == O:
        T8 = T
print("found T of order exactly 8 (4T != O, 8T == O):", T8 is not None)

# 8 | #E (T8), l | #E (Base8, l prime), gcd(8,l)=1 -> 8l | #E. Hasse: |#E - (p+1)| <= 2 sqrt(p).
r = math.isqrt(p) + 1
lo, hi = p + 1 - 2 * r, p + 1 + 2 * r
ks = [k for k in range((lo // (8 * l)), hi // (8 * l) + 2) if lo <= 8 * l * k <= hi]
print("multiples k*8l inside the Hasse interval: k in", ks)
print("8*l == EIP-2494 order constant 21888242871839275222246405745257275088614511777268538073601725287587578984328:",
      8 * l == EIP2494_ORDER)

n_pts, n_not_in_L, sample_fail = 0, 0, None
while n_pts < 32:
    P = point_from_y(rng.randrange(p))
    if P is None: continue
    assert on_curve(P)
    n_pts += 1
    assert mul(8 * l, P) == O, "8l*P != O"
    if mul(l, P) != O:
        n_not_in_L += 1
        if sample_fail is None: sample_fail = P
print("random curve points multiplied by 8l, all O:", n_pts)
print("of those, l*P != O (not in L):", n_not_in_L)
print("example P with l*P != O: x =", sample_fail[0], "y =", sample_fail[1])
print("and 8*P of that example is in L (l*(8P) == O):", mul(l, mul(8, sample_fail)) == O)
