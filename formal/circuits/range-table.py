#!/usr/bin/env python3
"""Source scan for RANGE-CHECKS.md (P4.2, L3.4). Lists every range component (Range, Num2Bits, U64, Bps, Bps10k)
with the expression it ranges, and every circomlib comparator with its two inputs and whether each input is an
identifier ranged in the same template at a width no larger than the comparator's. Reads sources only.
usage: range-table.py <repo root> <circom file>...
"""
import os
import re
import sys

RANGE = {"Range": None, "Num2Bits": None, "U64": 64, "Bps": 14, "Bps10k": 14}
COMP = ("LessThan", "LessEqThan", "GreaterThan", "GreaterEqThan")
DECL = re.compile(r"(\w+)(?:\[[^\]]*\])?\s*=\s*(\w+)\(([^()]*)\)\s*;")
WIRE = re.compile(r"(\w+)(?:\[[^\]]*\])?\.in(\[[01]\])?\s*<==\s*(.+?);")


def width(t, args):
    if RANGE.get(t):
        return RANGE[t]
    a = args.strip()
    return int(a) if a.isdigit() else a


def scan(path, rel):
    kinds, ranged, rows, comps = {}, {}, [], {}
    lines = open(path).read().split("\n")
    tpl = ""
    for n, line in enumerate(lines, 1):
        code = line.split("//")[0]
        m = re.match(r"\s*template\s+(\w+)", code)
        if m:
            tpl = m.group(1)
        for name, t, args in DECL.findall(code):
            if t in RANGE or t in COMP:
                kinds[name] = (t, width(t, args))
        m = WIRE.search(code)
        if not m or m.group(1) not in kinds:
            continue
        name, idx, expr = m.group(1), m.group(2), m.group(3).strip()
        t, w = kinds[name]
        if t in RANGE:
            rows.append((f"{rel}:{n}", t, w, expr))
            ranged.setdefault((tpl, expr), []).append(w)
        else:
            comps.setdefault((tpl, name, t, w), {})[idx] = (expr, n)
    out = []
    for (tpl, name, t, w), ins in comps.items():
        cells = []
        for k in ("[0]", "[1]"):
            expr, n = ins.get(k, ("?", 0))
            ws = [x for x in ranged.get((tpl, expr), []) if isinstance(x, int) and isinstance(w, int) and x <= w]
            cells.append((expr, n, "yes" if ws else "see note"))
        out.append((f"{rel}:{cells[0][1]}", f"{t}({w})", cells))
    return rows, out


def main():
    root = sys.argv[1]
    for f in sys.argv[2:]:
        rel = os.path.relpath(f, root)
        rows, comps = scan(f, rel)
        if not rows and not comps:
            continue
        print(f"\n### `{rel}`\n")
        if rows:
            print("| Site | Check | Bits | Value ranged |\n|---|---|---|---|")
            for site, t, w, expr in rows:
                print(f"| `{site}` | {t} | {w} | `{expr}` |")
        if comps:
            print("\n| Site | Comparator | in[0] | ranged here | in[1] | ranged here |\n|---|---|---|---|---|---|")
            for site, t, cells in comps:
                (a, _, ra), (b, _, rb) = cells
                print(f"| `{site}` | {t} | `{a}` | {ra} | `{b}` | {rb} |")


main()
