#!/usr/bin/env python3
"""Writes the cut of each glued template as a Lean module for formal/specs/circuit_glue_specs (P1-3, ARG-GLUE-2).

usage: python3 formal/circuits/glue-lean.py [--check] [--circomlib DIR]   (from the repo root; DIR defaults to
circuits/v3/node_modules/circomlib, the circomlib 2.0.5 sources pinned in circuits/v3/package-lock.json)

One node per component instance and per template-level `<==` signal, in a dependency order; for each node, every
input port its template declares and the wires its wiring reads. `var`s are expanded to the signals they name (G3).
A template-level `<--` stops the run (G1). --check fails unless every committed module equals what this writes.
"""
import hashlib
import os
import re
import sys

OUT = "formal/specs/circuit_glue_specs/lean/Proofs"
TARGETS = [
    ("LoanAction", "circuits/v4/loan_action/loan_action.circom", "LoanAction"),
    ("Js4c", "circuits/v4/joinsplit/js4c.circom", "JS4C"),
    ("FeeLane", "circuits/v3/lib/fee_lane.circom", "FeeLane"),
]
IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")


def strip_comments(text):
    text = re.sub(r"/\*.*?\*/", lambda m: "\n" * m.group(0).count("\n"), text, flags=re.S)
    return re.sub(r"//[^\n]*", "", text)


def includes(path, lib):
    seen, todo = [], [path]
    while todo:
        p = os.path.normpath(todo.pop())
        if p in seen:
            continue
        seen.append(p)
        for inc in re.findall(r'^include\s+"([^"]+)"', open(p).read(), flags=re.M):
            local = os.path.join(os.path.dirname(p), inc)
            todo.append(local if os.path.exists(local) else os.path.join(lib, inc.split("/", 1)[1]))
    return seen


def body_end(text, start):
    depth = 1
    for i in range(start, len(text)):
        depth += {"{": 1, "}": -1}.get(text[i], 0)
        if depth == 0:
            return i
    raise SystemExit("unbalanced braces")


def templates(paths):
    found = {}
    for p in paths:
        text = strip_comments(open(p).read())
        for m in re.finditer(r"^template\s+([A-Za-z0-9_]+)\s*\(([^)]*)\)\s*\{", text, flags=re.M):
            found.setdefault(m.group(1), (p, text, m.end(), body_end(text, m.end())))
    return found


def statements(text, start, end):
    line = text.count("\n", 0, start) + 1
    cur, cur_line, parens = "", None, 0
    for ch in text[start:end]:
        if ch == "\n":
            line += 1
        parens += {"(": 1, ")": -1}.get(ch, 0)
        if ch in ";{}" and parens == 0:
            if cur.strip():
                yield cur_line, cur.strip()
            cur, cur_line = "", None
            continue
        if cur_line is None and not ch.isspace():
            cur_line = line
        cur += ch
    if cur.strip():
        yield cur_line, cur.strip()


def strip_for(s):
    while re.match(r"(for|if|else\s+if)\s*\(", s):
        depth = 0
        for j in range(s.index("("), len(s)):
            depth += {"(": 1, ")": -1}.get(s[j], 0)
            if depth == 0:
                break
        else:
            raise SystemExit("unbalanced header: %s" % s)
        s = s[j + 1:].strip()
    return re.sub(r"^else\s+", "", s)


def input_ports(text, start, end):
    return [m.group(1) for _, s in statements(text, start, end)
            for m in [re.match(r"signal\s+input\s+([A-Za-z0-9_]+)", s)] if m]


ASSIGN = re.compile(r"(?:signal\s+(?:output\s+)?)?([A-Za-z0-9_]+)(?:\[[^\]]*\])*\s*(\.\s*[A-Za-z0-9_]+)?"
                    r"(?:\[[^\]]*\])*\s*<==\s*(.*)$", flags=re.S)
REVERSED = re.compile(r"(.*?)==>\s*([A-Za-z0-9_]+)(?:\[[^\]]*\])*\s*(\.\s*[A-Za-z0-9_]+)?", flags=re.S)
VAR = re.compile(r"(?:var\s+)?([A-Za-z0-9_]+)(?:\[[^\]]*\])*\s*(?:\+=|-=|\*=|=)(?!=)\s*(.*)$", flags=re.S)
COMPONENT = re.compile(r"(?:component\s+)?([A-Za-z0-9_]+)(?:\[[^\]]*\])*\s*=\s*([A-Z][A-Za-z0-9_]*)\s*\(")
SCALAR = re.compile(r"(?:component\s+)?([A-Za-z0-9_]+)\s*=\s*[A-Z][A-Za-z0-9_]*\s*\(\s*((?:\d+\s*(?:,\s*\d+\s*)*)?)\)$")


def cut(path, name, lib):
    tmpls = templates(includes(path, lib))
    _, text, start, end = tmpls[name]
    stmts = [(n, strip_for(s)) for n, s in statements(text, start, end)]
    inputs, outputs, comps, decls = [], [], {}, {}
    for n, s in stmts:
        if "<--" in s:
            raise SystemExit("%s:%d: template-level <-- (G1)" % (path, n))
        m = re.match(r"signal\s+(input|output)\s+([A-Za-z0-9_]+)", s)
        if m:
            (inputs if m.group(1) == "input" else outputs).append(m.group(2))
        m = COMPONENT.match(s)
        if m and "==" not in s and not s.startswith("var"):
            comps.setdefault(m.group(1), (n, m.group(2)))
            lit = SCALAR.match(s)
            decls.setdefault(m.group(1), []).append(lit and [int(a) for a in re.findall(r"\d+", lit.group(2))])
    sig_rhs, port_rhs, var_rhs = {}, {}, {}
    for n, s in stmts:
        m, r = ASSIGN.match(s), REVERSED.match(s)
        if m:
            target, port, rhs = m.group(1), m.group(2), m.group(3)
        elif r:
            target, port, rhs = r.group(2), r.group(3), r.group(1)
        else:
            m = VAR.match(s)
            if m and m.group(1) not in comps and "===" not in s:
                var_rhs.setdefault(m.group(1), []).append(m.group(2))
            continue
        if port:
            if target not in comps:
                raise SystemExit("%s:%d: port of unknown component %s" % (path, n, target))
            port_rhs.setdefault(target, {}).setdefault(port.strip(". "), []).append(rhs)
        else:
            sig_rhs.setdefault(target, []).append((n, rhs))

    def refs(expr, seen=()):
        found = set()
        for tok in IDENT.finditer(expr):
            t = tok.group(0)
            if expr[tok.end():tok.end() + 1] == "(":
                continue
            if t in comps or t in inputs or t in sig_rhs:
                found.add(t)
            elif t in var_rhs and t not in seen:
                for e in var_rhs[t]:
                    found |= refs(e, seen + (t,))
        return found

    nodes = {}
    for c, (n, tmpl) in comps.items():
        if tmpl not in tmpls:
            raise SystemExit("%s: template %s not found" % (path, tmpl))
        _, ttext, ts, te = tmpls[tmpl]
        ports = {p: sorted(set().union(*[refs(e) for e in es])) for p, es in port_rhs.get(c, {}).items()}
        nodes[c] = (tmpl, n, input_ports(ttext, ts, te), ports)
    for x, defs in sig_rhs.items():
        nodes[x] = ("<==", defs[0][0], ["rhs"], {"rhs": sorted(set().union(*[refs(e) for _, e in defs]) - {x})})
    order, done = [], set(inputs)
    while len(order) < len(nodes):
        ready = [k for k in nodes if k not in done and all(set(v) <= done for v in nodes[k][3].values())]
        if not ready:
            raise SystemExit("%s: NO ORDER among %s" % (path, sorted(k for k in nodes if k not in done)))
        ready.sort(key=lambda k: (nodes[k][1], k))
        order.append(ready[0])
        done.add(ready[0])
    public = re.search(r"component\s+main\s*(?:\{\s*public\s*\[([^\]]*)\]\s*\})?\s*=\s*" + name + r"\b", text)
    pub_in = [p.strip() for p in public.group(1).split(",")] if public and public.group(1) else []
    # Arguments only of a component built once, as a scalar, from integer literals: an array or a symbolic size
    # gets no entry.
    args = {c: d[0] for c, d in decls.items() if len(d) == 1 and d[0] is not None}
    return inputs, order, nodes, pub_in, outputs, args


def lean_list(xs):
    return "[%s]" % ", ".join('"%s"' % x for x in xs)


def render(mod, path, name, lib):
    inputs, order, nodes, pub_in, outputs, args = cut(path, name, lib)
    wire = {w: i for i, w in enumerate(inputs + order)}
    sha = hashlib.sha256(open(path, "rb").read()).hexdigest()
    out = ["import Proofs.GluePiece", "",
           "/-! Generated by `formal/circuits/glue-lean.py` from `%s` (template `%s`, sha256 `%s`). Do not edit. -/"
           % (path, name, sha),
           "namespace Proofs.GlueGen.%s" % mod, "", "open Proofs.GluePiece", "",
           "def mainInputs : List String := %s" % lean_list(inputs), "",
           "def publicInputs : List String := %s" % lean_list(pub_in), "",
           "def outputs : List String := %s" % lean_list(outputs), "",
           "def nodes : List Node := ["]
    for k in order:
        tmpl, line, declared, ports = nodes[k]
        port_s = ", ".join('("%s", [%s])' % (p, ", ".join(str(wire[v]) for v in vs)) for p, vs in sorted(ports.items()))
        out.append('  ⟨"%s", "%s", %d, %s, [%s]⟩,' % (k, tmpl, line, lean_list(declared), port_s))
    out[-1] = out[-1].rstrip(",")
    arg_s = ", ".join('("%s", [%s])' % (k, ", ".join(map(str, args[k]))) for k in order if k in args)
    out += ["]", "", "def args : List (String × List Nat) := [%s]" % arg_s, "", "end Proofs.GlueGen.%s" % mod, ""]
    return "\n".join(out)


def main():
    args = sys.argv[1:]
    check = "--check" in args
    lib = args[args.index("--circomlib") + 1] if "--circomlib" in args else "circuits/v3/node_modules/circomlib"
    stale = 0
    for mod, path, name in TARGETS:
        target = os.path.join(OUT, "GlueGen%s.lean" % mod)
        text = render(mod, path, name, lib)
        if not check:
            open(target, "w").write(text)
        elif not os.path.exists(target) or open(target).read() != text:
            print("glue-lean: %s is not current" % target)
            stale += 1
    if check:
        print("glue-lean: %d of %d modules current" % (len(TARGETS) - stale, len(TARGETS)))
    sys.exit(1 if stale else 0)


main()
