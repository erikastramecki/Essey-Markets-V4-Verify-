# Gap 4: every MontgomeryAdd / MontgomeryDouble / conversion inside circomlib EscalarMulFix(253, Base8),
# modelled from escalarmulfix.circom:144-226 (SegmentMulFix) and :235-299 (EscalarMulFix), window layout :48-132.
# Points are tracked as integer multiples k of Base8 (Base8 has prime order l, gap1_cofactor.out), so
# a point is O iff k = 0 mod l, never 2-torsion (L has odd order), and two inputs have equal Montgomery u
# iff k1 = +-k2 mod l. "+" (k1 = k2) leaves lamda free (Det fails); "-" (k1 = -k2) makes
# lamda*0 = -2v unsatisfiable (no witness, a completeness hole, not a Det hole).
#
# Segment-0 adder intervals are not taken from the comment at escalarmulfix.circom:35-46 (that comment
# describes 82 windows and a 2^246 bound). They are derived from the code and checked below:
#   nsegments = (253-1)//246 + 1 = 2          (:239)
#   nlast     = 253 - 249 = 4                 (:240)
#   seg0 bits = 249, nWindows = (249-1)//3 + 1 = 83   (:254-255)
#   window i outputs (1+a_i)*8^i, a_i in 0..7         (:54-58, :130-131)
#   dblLast doubles 8^83 = 2^249, so the adder chain starts at 2^250  (:164, :187-190, :197-198)
#   A_i = 2^250 + sum_{j<i} (1+a_j)*8^j = 2^250 + S_i + E_i
#   S_i = sum_{j<i} 8^j = (8^i-1)/7,  E_i = sum_{j<i} a_j*8^j in [0, 8^i-1]
#   so A_i runs over [2^250 + S_i, 2^250 + S_i + 8^i - 1]
# Run: python3 -I gap4_babypbk.py [n_random]
import os, sys, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bjj import p, l, B8, O, add, neg, mul, e2m, m2e, madd, mdbl, mon_on_curve

N = 253
nsegments = (N - 1) // 246 + 1                 # escalarmulfix.circom:239
nlast = N - (nsegments - 1) * 249              # :240
segs = []
for s in range(nsegments):
    nseg = 249 if s < nsegments - 1 else nlast # :254
    nW = (nseg - 1) // 3 + 1                   # :255
    segs.append((s * 249, nseg, nW))
print("segments (first bit, bits, windows):", segs)

stats = {"adds": 0, "dbls": 0, "conv": 0, "plus_hits": 0, "minus_hits": []}

def chk_nonzero(k, what):
    assert k % l != 0, what + ": input is O"

def chk_add_const(k1, k2, what):
    stats["adds"] += 1
    chk_nonzero(k1, what); chk_nonzero(k2, what)
    assert (k1 - k2) % l != 0, what + ": k1 = k2"
    assert (k1 + k2) % l != 0, what + ": k1 = -k2"

def solutions_in(lo, hi):
    # multiples of l in [lo, hi]
    m0 = -(-lo // l)
    return [m * l for m in range(m0, hi // l + 1)]

def S_closed(i):
    """S_i = sum_{j<i} 8^j = (8^i - 1)/7. S_0 = 0."""
    return 0 if i == 0 else (8 ** i - 1) // 7

# ---- symbolic pass: all scalars e in [0, 2^253) at once ----
base_k = 1
for s, (first, nseg, nW) in enumerate(segs):
    b = base_k
    stats["conv"] += 1; chk_nonzero(b, f"seg{s} e2m(base)")          # :155-157
    w = [b * 8 ** i for i in range(nW + 1)]
    D = []
    for i in range(nW):
        live = [first + 3 * i + j < first + nseg for j in range(3)]  # :263-265 pads e with 0
        D.append(sorted({sum((1 << j) for j in range(3) if (v >> j) & 1) for v in range(8)
                         if all(live[j] or not (v >> j) & 1 for j in range(3))}))
    for i in range(nW):                                               # WindowMulFix :48-132
        stats["dbls"] += 1; chk_nonzero(w[i], f"seg{s} win{i} dbl2")
        for j in range(3, 9):
            chk_add_const(w[i], (j - 1) * w[i], f"seg{s} win{i} adr{j}")
    c = w[0]                                                          # cadders :168-191
    for i in range(nW):
        if i < nW - 1:
            k2 = 8 * w[i]
        else:
            stats["dbls"] += 1; chk_nonzero(8 * w[i], f"seg{s} dblLast")
            k2 = 16 * w[i]
        chk_add_const(c, k2, f"seg{s} cadder{i}")
        c += k2
    # adders :194-205. acc_i = 16*w[nW-1] + sum_{j<i} (1+a_j) w_j, a_j in D_j.
    acc_lo = acc_hi = 16 * w[nW - 1]
    if b == 1:
        # Code-derived start: dblLast input is the last window's out8 = 8^83 = 2^249,
        # and the first adder's in1 is dblLast.out = 2 * 2^249 = 2^250 (:187-198).
        assert nW == 83 and w[nW - 1] == 8 ** 82
        assert acc_lo == 2 ** 250
        print("derivation seg0: nsegments", (N - 1) // 246 + 1, "nlast", N - 249,
              "windows", nW, "adder chain starts at 2^250")
        print("derivation seg0: comment :42-46 (other input <= 2^246) does not hold for this code;",
              "window 82 output reaches 8^83 =", 8 ** 83, "== 2^249:", 8 ** 83 == 2 ** 249)
    for i in range(nW):
        stats["adds"] += 1
        if b == 1:
            lo_f = 2 ** 250 + S_closed(i)
            hi_f = lo_f + 8 ** i - 1
            assert (acc_lo, acc_hi) == (lo_f, hi_f), (i, acc_lo, acc_hi, lo_f, hi_f)
            # The difference A_i - (1+a)*8^i for a in 0..7 stays inside (0, l): checked via solutions_in.
            assert 0 < lo_f and hi_f + 8 ** (i + 1) < 2 * l
        for a_i in D[i]:
            k2 = (1 + a_i) * w[i]
            chk_nonzero(k2, f"seg{s} adder{i} in2")
            if b == 1:
                for sign in (+1, -1):
                    hits = solutions_in(acc_lo - sign * k2, acc_hi - sign * k2)
                    if sign == +1 and hits:
                        stats["plus_hits"] += 1
                        print(f"!! seg{s} adder{i} a={a_i}: k1 = k2 reachable", hits)
                    if sign == -1:
                        for h in hits:
                            stats["minus_hits"].append((s, i, a_i, h))
                zs = solutions_in(acc_lo, acc_hi)
                assert not zs, f"seg{s} adder{i}: accumulator can be O"
            else:
                # tiny segment: enumerate the accumulator exactly
                accs = {16 * w[nW - 1] + sum((1 + aj) * w[j] for j, aj in enumerate(t))
                        for t in __import__("itertools").product(*D[:i])}
                for k1 in accs:
                    chk_nonzero(k1, f"seg{s} adder{i} in1")
                    if (k1 - k2) % l == 0:
                        stats["plus_hits"] += 1; print(f"!! seg{s} adder{i}: k1 = k2")
                    if (k1 + k2) % l == 0:
                        stats["minus_hits"].append((s, i, a_i, k1 + k2))
        span = [(1 + a) * w[i] for a in D[i]]
        acc_lo, acc_hi = acc_lo + min(span), acc_hi + max(span)
    if b == 1:
        print("derivation seg0: checked i=0..82, running [acc_lo, acc_hi] equals "
              "[2^250 + S_i, 2^250 + S_i + 8^i - 1], S_i = (8^i - 1)/7")
        print("derivation seg0 adder 82:", "lo", 2 ** 250 + S_closed(82),
              "hi", 2 ** 250 + S_closed(82) + 8 ** 82 - 1)
        zs = solutions_in(acc_lo, acc_hi)
        print(f"seg{s} m2e(adders out) k range [{acc_lo}, {acc_hi}] multiples of l inside:", len(zs))
        for z in zs:
            stats["minus_hits"].append((s, "m2e", None, z))
    stats["conv"] += 2; chk_nonzero(c, f"seg{s} cm2e")                # :207-213
    print(f"seg{s}: base k = {b}  (= 2^{b.bit_length()-1})  windows {nW}, window digit sets {D[-1] if nW else None} (last),"
          f" cadder total k = {c}, dbl out k = 2^{w[nW].bit_length()-1}")
    base_k = w[nW]                                                    # :224-225, :274-278
    if s < nsegments - 1:
        stats["conv"] += 1; chk_nonzero(base_k, f"m2e seg{s}->seg{s+1}")

print("symbolic: MontgomeryAdd instances checked:", stats["adds"], " MontgomeryDouble:", stats["dbls"],
      " conversions:", stats["conv"])
print("symbolic: k1 = k2 (mod l) reachable at any MontgomeryAdd:", stats["plus_hits"])
print("symbolic: k1 = -k2 (mod l) reachable (no-witness case):")
S83 = (8 ** 83 - 1) // 7
for h in stats["minus_hits"]:
    print("   ", h[:3], "sum k = %d*l" % (h[3] // l))
# reconstruct the unique segment-0 scalar: 2^250 + S83 + e0 = l
e0 = l - 2 ** 250 - S83
print("   segment-0 scalar giving acc = l at the end: e0* = l - 2^250 - (8^83-1)/7 =", e0,
      " 0 <= e0* < 2^249:", 0 <= e0 < 2 ** 249, " top window a82 =", e0 >> 246)
hole = e0

# ---- concrete pass: real field arithmetic, mirroring the circuit op by op ----
def escalarmulfix(e):
    bits = [(e >> i) & 1 for i in range(N)]
    base = B8
    res = None
    for s, (first, nseg, nW) in enumerate(segs):
        eb = [bits[first + i] if i < nseg else 0 for i in range(3 * nW)]
        M = e2m(base)
        assert mon_on_curve(M)
        wb, cad, outs = M, None, []
        for i in range(nW):
            dbl2 = mdbl(wb)
            mult = [wb, dbl2]
            for j in range(3, 9):
                assert (mult[-1][0] - wb[0]) % p != 0
                mult.append(madd(wb, mult[-1]))
            a_i = eb[3 * i] + 2 * eb[3 * i + 1] + 4 * eb[3 * i + 2]
            outs.append(mult[a_i])
            out8 = mult[7]
            if i == 0:
                cad = M
            if i < nW - 1:
                cad = madd(cad, out8)
            else:
                dl = mdbl(out8)
                cad = madd(cad, dl)
            wb = out8
        acc = dl
        for i in range(nW):
            if (acc[0] - outs[i][0]) % p == 0:
                return {"seg": s, "adder": i, "vneg": (acc[1] + outs[i][1]) % p == 0}
            acc = madd(acc, outs[i])
        seg_out = add(m2e(acc), neg(m2e(cad)))
        res = seg_out if res is None else add(res, seg_out)
        base = m2e(wb)
    return res

rng = random.Random(4253)
nrand = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
edges = {"1": 1, "2": 2, "7": 7, "8": 8, "l-1": l - 1, "l": l, "l+1": l + 1, "2l": 2 * l, "5l": 5 * l,
         "2^249-1 (seg0 windows all max, seg1 zero)": 2 ** 249 - 1, "2^249 (seg0 all zero)": 2 ** 249,
         "2^252": 2 ** 252, "2^253-1 (all windows max)": 2 ** 253 - 1, "0 (EB rejects, EB:38-40)": 0,
         "e0* (completeness hole)": hole, "e0* + 2^249": hole + 2 ** 249, "e0* + 15*2^249": hole + 15 * 2 ** 249,
         "e0* - 1": hole - 1, "e0* + 1": hole + 1}
assert 5 * l < 2 ** 253 < 6 * l
ok = 0
for name, e in edges.items():
    r = escalarmulfix(e)
    if isinstance(r, dict):
        print(f"edge {name}: MontgomeryAdd u1==u2 at seg{r['seg']} adder{r['adder']}, v1 == -v2: {r['vneg']} -> no witness")
    else:
        good = r == mul(e % l, B8)
        print(f"edge {name}: no u1==u2 at any add, result == e*Base8: {good}, result is O: {r == O}")
        assert good
for t in range(nrand):
    e = rng.randrange(1, 2 ** 253)
    r = escalarmulfix(e)
    assert not isinstance(r, dict), ("u1==u2", e, r)
    assert r == mul(e % l, B8)
    ok += 1
print(f"random scalars in [1, 2^253): {ok}/{nrand} with u1 != u2 at every MontgomeryAdd, v != 0 at every double,"
      " and output == e*Base8")
