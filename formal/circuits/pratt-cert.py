#!/usr/bin/env python3
"""Prints the Pratt certificate theorems of formal/specs/circuit_glue_specs/lean/Proofs/GluePrime.lean for bn254: for
each prime in the tree, a generator and the factorization of n - 1. Lean checks every number; nothing here is trusted.

usage: python3 formal/circuits/pratt-cert.py
"""
import math
import random

P = 21888242871839275222246405745257275088548364400416034343698204186575808495617
SMALL = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]


def probably_prime(n):
    if n < 2:
        return False
    for p in SMALL:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d, s = d // 2, s + 1
    for a in SMALL:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def rho(n):
    if n % 2 == 0:
        return 2
    while True:
        c, x = random.randrange(1, n), random.randrange(2, n)
        y, d = x, 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d


def factor(n, out):
    if n == 1:
        return
    if probably_prime(n):
        out[n] = out.get(n, 0) + 1
        return
    d = rho(n)
    factor(d, out)
    factor(n // d, out)


def certify(n, certs):
    if n == 2 or n in certs:
        return
    fs = {}
    factor(n - 1, fs)
    fl = sorted(fs.items())
    a = next(a for a in range(2, n)
             if pow(a, n - 1, n) == 1 and all(pow(a, (n - 1) // q, n) != 1 for q, _ in fl))
    certs[n] = (a, fl)
    for q, _ in fl:
        certify(q, certs)


def wrap(items, indent, first):
    out, line = [], first
    for i, x in enumerate(items):
        tok = x + (", " if i < len(items) - 1 else "")
        if len(line) + len(tok.rstrip()) > 116:
            out.append(line.rstrip())
            line = " " * indent + tok
        else:
            line += tok
    out.append(line)
    return "\n".join(out)


def theorem(n, a, fl):
    fs = wrap(["(%d, %d)" % (q, e) for q, e in fl], 6, "    (fs := [") + "])"
    ps = wrap(["prime_%d" % q for q, _ in fl] + ["trivial⟩"], 6, "    ⟨")
    if n == P:
        head = "theorem lucas_bn254 : IsPrime bn254 ∧ ∀ t, 0 < t → t < bn254 → t ^ (bn254 - 1) % bn254 = 1 :=\n"
        return head + "  lucas_of_check (n := bn254) (a := %d)\n%s (by decide +kernel)\n%s\n" % (a, fs, ps)
    head = "theorem prime_%d : IsPrime %d := (\n" % (n, n)
    return head + "  lucas_of_check (n := %d) (a := %d)\n%s (by decide +kernel)\n%s).1\n" % (n, a, fs, ps)


certs = {}
certify(P, certs)
print("\n".join(theorem(n, *certs[n]) for n in sorted(certs)))
