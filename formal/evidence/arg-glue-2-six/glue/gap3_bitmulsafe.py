# Gap 3 / 5b: BitMulSafe (escalarmul_safe.circom:53-79) and its MontgomeryAddSafe (:10-42) as EscalarMulSafe(253)
# (:132-185) drives them through SegmentMulSafe (:81-129), on Pub in L \ {O} (what EcdhBlind admits, EB:42-67).
# Symbolic: per bit, multiples relative to the segment base Q. Concrete: real field arithmetic op by op.
# Run: python3 -I gap3_bitmulsafe.py [n_random]
import os, sys, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bjj import p, l, O, add, neg, mul, e2m, m2e, madd, mdbl, mon_on_curve, point_from_y, on_curve

N = 253
nsegments = (N - 1) // 148 + 1          # :137
nlast = N - (nsegments - 1) * 148       # :138
segs = [(s * 148, 148 if s < nsegments - 1 else nlast) for s in range(nsegments)]
print("segments (first bit, bits):", segs)

# symbolic: in segment of n bits, BitMulSafe i (i = 0..n-2) gets dblIn = 2^i Q, addIn = k Q with
# k in [1, 2^(i+1)-1] (start Q at :93-96, add 2^(j+1) Q when e[j+1] = 1); adder.in1 = 2^(i+1) Q.
worst = 0
for first, n in segs:
    for i in range(n - 1):
        k1 = 2 ** (i + 1)
        kmin, kmax = 1, 2 ** (i + 1) - 1
        # k1 - k in [1, k1-1], k1 + k in [k1+1, 2^(i+2)-1]: a multiple of l inside either range?
        assert kmax + k1 < l and k1 - kmax >= 1
        assert 2 ** i % l != 0 and k1 % l != 0     # doubler input, inner MontgomeryDouble input: not O
        worst = max(worst, kmax + k1)
print("symbolic: max k1 + k2 over all BitMulSafe adds = 2^%d - 1 < l: %s" % ((worst + 1).bit_length() - 1, worst < l))
print("symbolic: every doubler input 2^i Q and every MontgomeryAddSafe in1 2^(i+1) Q has exponent <= 147 < log2 l")

def segmulsafe(eb, P):
    n = len(eb)
    M = e2m(P)                                           # :88-90
    dbl, acc = M, M
    for i in range(n - 1):                               # BitMulSafe i
        assert dbl[1] % p != 0, "doubler v == 0"
        d2 = mdbl(dbl)                                   # doubler :60, :65-66
        dx = (acc[0] - d2[0]) % p                        # MontgomeryAddSafe dx = in2 - in1, :20
        assert dx != 0, "sameX = 1 reached"
        assert d2[1] % p != 0, "inner MontgomeryDouble v(in1) == 0"   # :36-38
        mdbl(d2)
        s = madd(d2, acc)
        acc = s if eb[i + 1] else acc                    # Mux2Safe :71-74
        dbl = d2
    E = m2e(acc)                                         # :111-113
    out = E if eb[0] else add(E, neg(P))                 # :115-128
    return out, dbl

def escalarmulsafe(e, P):
    assert P[0] % p != 0                                 # zeropoint :144-155 never fires for P in L\{O}
    bits = [(e >> i) & 1 for i in range(N)]
    base, res = P, None
    for first, n in segs:
        out, dbl = segmulsafe(bits[first:first + n], base)
        res = out if res is None else add(res, out)
        assert dbl[1] % p != 0
        base = m2e(mdbl(dbl))                            # :157-165
    return res

rng = random.Random(148105)
def rand_L():
    while True:
        P = point_from_y(rng.randrange(p))
        if P is None: continue
        Q = mul(8, P)
        if Q != O:
            assert mul(l, Q) == O and on_curve(Q)
            return Q

nrand = int(sys.argv[1]) if len(sys.argv) > 1 else 300
edges = [1, 2, 3, l - 1, l + 1, 2 ** 147, 2 ** 148 - 1, 2 ** 148, 2 ** 148 + 1, 2 ** 252, 2 ** 253 - 1,
         (2 ** 148 - 1) * 2 ** 105 + 1, 5 * l + 1]
cnt = 0
for e in edges:
    P = rand_L()
    assert escalarmulsafe(e, P) == mul(e % l, P); cnt += 1
for _ in range(nrand):
    P = rand_L(); e = rng.randrange(1, 2 ** 253)
    assert escalarmulsafe(e, P) == mul(e % l, P); cnt += 1
print(f"concrete: {cnt} (P in L\\{{O}}, e) pairs ({len(edges)} edge scalars incl. 1, l-1, l+1, 2^148, 2^253-1):"
      " dx != 0 at every MontgomeryAddSafe (sameX never 1), v != 0 at every doubler and every inner"
      " MontgomeryDouble, output == e*P")
