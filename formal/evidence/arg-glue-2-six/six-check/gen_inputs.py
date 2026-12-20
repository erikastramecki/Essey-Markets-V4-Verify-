# Writes input JSONs for the six pieces: points in L \ {O}, boolean bits, edge scalars.
# Usage: python3 -I gen_inputs.py <glue dir holding bjj.py> <out dir>
import json, os, random, sys
sys.path.insert(0, sys.argv[1])
from bjj import B8, O, l, mul, on_curve, point_from_y

OUT = sys.argv[2]
rng = random.Random(20261206)
E0STAR = 797546722194482024037982888770643071568945925300745316575367714387401675944

def rand_L():
    while True:
        P = point_from_y(rng.randrange(1, 2 ** 254))
        if P is None:
            continue
        Q = mul(8, P)
        if Q != O:
            assert on_curve(Q) and mul(l, Q) == O
            return Q

def bits(e, n):
    return [str((e >> i) & 1) for i in range(n)]

def put(name, obj):
    json.dump(obj, open(os.path.join(OUT, name + ".json"), "w"))

scalars = {"rand1": rng.randrange(1, 2 ** 253), "rand2": rng.randrange(1, 2 ** 253), "one": 1,
           "max": 2 ** 253 - 1, "lp1": l + 1, "e0m1": E0STAR - 1, "e0p1": E0STAR + 1}
for k, e in scalars.items():
    assert e % l != 0
    P = rand_L() if k.startswith("rand") else B8
    put(f"babypbk.{k}", {"in": str(e)})
    put(f"escmulsafe253.{k}", {"e": bits(e, 253), "p": [str(P[0]), str(P[1])]})
    put(f"ecdh.{k}", {"e": str(e), "pubX": str(P[0]), "pubY": str(P[1])})
for n in (105, 148):
    for k, e in {"rand": rng.randrange(0, 2 ** n), "zero": 0, "one": 1, "max": 2 ** n - 1}.items():
        P = rand_L()
        put(f"segmul{n}.{k}", {"e": bits(e, n), "p": [str(P[0]), str(P[1])]})
for k, (on, bps) in {"live": (1, 100), "off": (0, 100), "bps0": (1, 0)}.items():
    T = rand_L()
    put(f"feeflat.{k}", {"on": str(on), "base": "10000", "fee_bps": str(bps), "fee_min": "5", "fee_max": "5",
                         "fee_pk": str(rng.randrange(2 ** 250)), "tX": str(T[0]), "tY": str(T[1]),
                         "fee_salt": str(rng.randrange(2 ** 250)), "cfg_version": "1",
                         "eph": str(rng.randrange(1, 2 ** 253)), "q": "0", "r": "0", "fee_commit": "FILL"})
print("written to", OUT)
