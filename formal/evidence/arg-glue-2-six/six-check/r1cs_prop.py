# Concrete-input uniqueness propagation on a compiled circom R1CS (iden3 .r1cs + .wtns + .sym).
# Start: wire 0 (the constant 1) and every main input wire are "fixed". Repeat: for a constraint A*B = C, substitute
# the fixed wires by their witness values; if A or B is then a constant, the constraint is linear in the remaining
# wires; if exactly one remaining wire has a non-zero coefficient, that wire is uniquely determined by the fixed ones.
# Sound by induction: every satisfying assignment that agrees on the inputs agrees on every wire marked here.
# Second rule: a linear constraint whose unknowns are all boolean wires (b*(b-1) = 0) with coefficients c*2^k, distinct
# k spanning at most 253 bits, fixes every bit (binary representation below p is unique; this is the Num2Bits step).
# Not complete: a wire left unmarked may still be unique (a quadratic step is never solved).
# Usage: python3 -I r1cs_prop.py <r1cs> <wtns> <sym> [label]
import struct, sys
from collections import defaultdict

def sections(buf, magic):
    assert buf[:4] == magic, "bad magic"
    n = struct.unpack_from("<I", buf, 8)[0]
    off, out = 12, {}
    for _ in range(n):
        t, size = struct.unpack_from("<IQ", buf, off)
        out[t] = (off + 12, size)
        off += 12 + size
    return out

def read_r1cs(path):
    b = open(path, "rb").read()
    s = sections(b, b"r1cs")
    o, _ = s[1]
    n8 = struct.unpack_from("<I", b, o)[0]
    prime = int.from_bytes(b[o + 4:o + 4 + n8], "little")
    o += 4 + n8
    nWires, nOut, nPubIn, nPrvIn = struct.unpack_from("<IIII", b, o)
    nLabels, m = struct.unpack_from("<QI", b, o + 16)
    o, _ = s[2]
    cons = []
    for _ in range(m):
        lcs = []
        for _ in range(3):
            k = struct.unpack_from("<I", b, o)[0]; o += 4
            lc = {}
            for _ in range(k):
                w = struct.unpack_from("<I", b, o)[0]
                c = int.from_bytes(b[o + 4:o + 4 + n8], "little")
                lc[w] = c; o += 4 + n8
            lcs.append(lc)
        cons.append(lcs)
    return prime, nWires, nOut, nPubIn, nPrvIn, cons

def read_wtns(path):
    b = open(path, "rb").read()
    s = sections(b, b"wtns")
    o, _ = s[1]
    n8 = struct.unpack_from("<I", b, o)[0]
    n = struct.unpack_from("<I", b, o + 4 + n8)[0]
    o, _ = s[2]
    return [int.from_bytes(b[o + i * n8:o + (i + 1) * n8], "little") for i in range(n)]

def read_sym(path):
    names = {}
    for line in open(path):
        lab, wire, _comp, name = line.rstrip("\n").split(",", 3)
        if int(wire) >= 0:
            names.setdefault(int(wire), name)
    return names

def ev(lc, w, p):
    return sum(c * w[i] for i, c in lc.items()) % p

def main():
    r1cs, wtns, sym = sys.argv[1:4]
    label = sys.argv[4] if len(sys.argv) > 4 else ""
    p, nW, nOut, nPubIn, nPrvIn, cons = read_r1cs(r1cs)
    w = read_wtns(wtns)
    names = read_sym(sym)
    assert len(w) == nW, (len(w), nW)
    bad = sum(1 for A, B, C in cons if ev(A, w, p) * ev(B, w, p) % p != ev(C, w, p))
    assert bad == 0, f"witness violates {bad} constraints"
    outs = list(range(1, 1 + nOut))
    ins = list(range(1 + nOut, 1 + nOut + nPubIn + nPrvIn))
    fixed = [False] * nW
    fixed[0] = True
    for i in ins:
        fixed[i] = True
    by_wire = defaultdict(list)
    for ci, (A, B, C) in enumerate(cons):
        for wi in set(A) | set(B) | set(C):
            by_wire[wi].append(ci)

    boolean = set()
    for A, B, C in cons:
        if C or not (1 <= len(A) <= 2) or not (1 <= len(B) <= 2):
            continue
        wa = [i for i in A if i != 0]; wb = [i for i in B if i != 0]
        if len(wa) != 1 or wa != wb:
            continue
        x = wa[0]
        roots = {(-A.get(0, 0) * pow(A[x], -1, p)) % p, (-B.get(0, 0) * pow(B[x], -1, p)) % p}
        if roots == {0, 1}:
            boolean.add(x)

    def split(lc):
        const, unk = 0, {}
        for i, c in lc.items():
            if fixed[i]:
                const = (const + c * w[i]) % p
            elif c % p:
                unk[i] = c % p
        return const, unk

    def try_solve(ci):
        A, B, C = cons[ci]
        a0, au = split(A); b0, bu = split(B); c0, cu = split(C)
        if au and bu:
            return None
        lin = defaultdict(int)
        if au:      # B constant: b0 * A - C = 0
            for i, c in au.items(): lin[i] += b0 * c
        if bu:      # A constant: a0 * B - C = 0
            for i, c in bu.items(): lin[i] += a0 * c
        for i, c in cu.items(): lin[i] -= c
        nz = [i for i, c in lin.items() if c % p]
        if len(nz) == 1:
            return nz
        return bit_decomposition(nz, lin)

    def log2_signed(r):
        for v, sign in ((r, 1), (pow(r, -1, p), -1)):
            k = v.bit_length() - 1
            if v == 1 << k:
                return sign * k
        return None

    def bit_decomposition(nz, lin):
        # all unknowns boolean, coefficients c*2^k with distinct k <= 252: the binary representation is unique
        if len(nz) < 2 or not all(i in boolean for i in nz):
            return None
        c0 = lin[nz[0]] % p
        ic0 = pow(c0, -1, p)
        ks = []
        for i in nz:
            k = log2_signed(lin[i] * ic0 % p)
            if k is None:
                return None
            ks.append(k)
        shift = min(ks)
        if len(set(ks)) != len(ks) or max(ks) - shift > 252:
            return None
        return nz

    work = list(range(len(cons)))
    inq = [True] * len(cons)
    while work:
        ci = work.pop()
        inq[ci] = False
        solved = try_solve(ci)
        if solved is None:
            continue
        for s in solved:
            fixed[s] = True
            for cj in by_wire[s]:
                if not inq[cj]:
                    inq[cj] = True; work.append(cj)
        if not inq[ci]:
            inq[ci] = True; work.append(ci)

    und = [i for i in range(nW) if not fixed[i]]
    out_und = [i for i in outs if not fixed[i]]
    print(f"[{label}] wires={nW} constraints={len(cons)} inputs={len(ins)} outputs={nOut} "
          f"witness-satisfies-all=yes determined={nW - len(und)} undetermined={len(und)} "
          f"outputs-determined={nOut - len(out_und)}/{nOut}")
    groups = defaultdict(int)
    for i in und:
        n = names.get(i, f"wire{i}")
        groups[".".join(part.split("[")[0] for part in n.split("."))] += 1
    for g, k in sorted(groups.items()):
        print(f"    undetermined: {k:4d} x {g}")
    for i in out_und:
        print(f"    OUTPUT NOT DETERMINED: {names.get(i, i)}")

if __name__ == "__main__":
    main()
