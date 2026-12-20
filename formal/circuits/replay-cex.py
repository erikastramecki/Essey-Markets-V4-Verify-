"""Replay a Picus counterexample as two field witnesses: both must satisfy every constraint of the mutated r1cs.

usage: python3 replay-cex.py <picus log> <mutated .r1cs> <mutated .sym> <honest .r1cs> <honest .sym>
SNARKJS = path of snarkjs/build/cli.cjs (default: the server's circuits/v3 copy).
"""
import json
import os
import re
import subprocess
import sys

P = 21888242871839275222246405745257275088548364400416034343698204186575808495617
SNARKJS = os.environ.get("SNARKJS", "/root/proto/circuits/v3/node_modules/snarkjs/build/cli.cjs")


def section(text, name):
    m = re.search(name + r":\n((?:\s+main\.[^\n]*\n)+)", text)
    return dict((k, int(v)) for k, v in re.findall(r"(main\.[^:]+): (-?\d+)", m.group(1))) if m else {}


def load(r1cs, sym):
    out = r1cs + ".json"
    subprocess.check_call(["node", SNARKJS, "r1cs", "export", "json", r1cs, out], stdout=subprocess.DEVNULL)
    idx = {}
    for line in open(sym):
        p = line.strip().split(",")
        if len(p) >= 4 and int(p[1]) >= 0:
            idx[",".join(p[3:])] = int(p[1])
    return json.load(open(out)), idx


def check(r1cs, idx, w):
    full = {0: 1}
    for name, v in w.items():
        if name in idx:
            full[idx[name]] = v % P
    missing = set(range(r1cs["nVars"])) - set(full)
    if missing:
        return "missing wires %s" % sorted(missing)[:5]
    ev = lambda lc: sum(int(c) * full[int(k)] for k, c in lc.items()) % P
    bad = [i for i, (a, b, c) in enumerate(r1cs["constraints"]) if ev(a) * ev(b) % P != ev(c)]
    if bad:
        return "violates %d constraints (first %d)" % (len(bad), bad[0])
    return "satisfies all %d constraints" % len(r1cs["constraints"])


def main():
    log, r1cs, sym, honest_r1cs, honest_sym = sys.argv[1:6]
    text = re.sub(r"\x1b\[[0-9;]*m", "", open(log).read())
    inputs = section(text, "inputs")
    w1 = {**inputs, **section(text, "first internal variables")}
    w2 = {**inputs, **section(text, "second internal variables")}
    mut, honest = load(r1cs, sym), load(honest_r1cs, honest_sym)
    print("inputs", inputs)
    print("signals that differ:", sorted(k for k in w1 if w1[k] != w2.get(k)))
    for label, (j, idx) in (("mutated", mut), ("honest", honest)):
        for n, w in ((1, w1), (2, w2)):
            print("%s r1cs, witness %d:" % (label, n), check(j, idx, w))


main()
