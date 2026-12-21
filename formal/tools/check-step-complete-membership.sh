#!/bin/bash
# Fails when the membership proofs stop covering the membership package. The proofs are Lean theorems over the
# rendered functions, so these facts about the package are what make them say something about it. Every fact is
# read from the COMPILED package (a non-test build of a copy: signatures with every type resolved, abilities,
# and the bytecode), never from the Move source text, so no spelling of a type or attribute can hide a function.
# With K = PassKey, C = PassAdminCap, M = Membership of module membership:
#   * the public, public(package) and entry functions with a parameter that mentions K other than as `&K` are
#     exactly the constructors of `inductive Step` in MembershipKey.lean, and each has a parameter that mentions C;
#   * the open functions with a parameter that mentions C other than as `&C` are exactly the constructors of
#     `inductive CapStep` in MembershipIssuer.lean (the calls that can write the issuer map under a cap);
#   * only those functions take a mutable borrow of a field of K; none unpacks K; K is packed in `init` and
#     `new_pass_key` only, and `new_pass_key` has a parameter that mentions C;
#   * C is packed in `init` only and never unpacked; no open function returns a mutable reference, K, C or a UID;
#   * M is packed in `from_proof` and `from_proof_seal` only and those are the only functions that return it; it
#     is unpacked in the six consume functions only and those are the only functions that take it, by value; no
#     struct or enum of the package has a field whose type mentions M, so a pass cannot be parked in a wrapper; no
#     field of M is borrowed mutably, and none is borrowed at all outside those eight functions;
#     the take and return rule is for module membership: another module of the package may take an M by value
#     and pass it on to a consume function;
#   * `assert_proved` is called from `from_proof` and `from_proof_seal` only;
#   * M has no ability (Move then lets each pass be consumed once and never copied, dropped or stored), K has
#     `key` only and C `key` and `store`;
#   * outside module membership, K and C appear in signatures only behind a reference;
#   * the constant `assert_proved` loads as its verifying key is the `VK` byte list of MembershipMint.lean.
# usage: check-step-complete-membership.sh [membership-package-dir MembershipKey.lean MembershipMint.lean
#        [MembershipIssuer.lean]]
#   SUI_BIN names the sui binary (default: sui on PATH). MEMBERSHIP_VIEW=<dir> reuses the compiled view a previous
#   run left in that dir instead of building.
# exit 0 match, 1 mismatch or refusal, 2 cannot run (missing file, no sui, build failed), 3 sui printed key material.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
pkg=${1:-$here/../../move/v4/membership}
key=${2:-$here/../specs/membership_specs/lean/Proofs/MembershipKey.lean}
mint=${3:-$here/../specs/membership_specs/lean/Proofs/MembershipMint.lean}
issuer=${4:-$here/../specs/membership_specs/lean/Proofs/MembershipIssuer.lean}
for f in "$key" "$mint" "$issuer"; do [ -f "$f" ] || { echo "step-complete(membership): missing $f"; exit 2; }; done
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

view=${MEMBERSHIP_VIEW:-$work/view}
if [ ! -f "$view/membership.dis" ]; then
  sui=${SUI_BIN:-sui}
  command -v "$sui" > /dev/null || { echo "step-complete(membership): no sui binary ($sui); set SUI_BIN"; exit 2; }
  [ -d "$pkg/sources" ] || { echo "step-complete(membership): missing $pkg/sources"; exit 2; }
  # sui runs only against a config written here, with an empty keystore and an address nothing listens on.
  mkdir -p "$work/cfg" "$work/src" "$view"
  printf '[]\n' > "$work/cfg/sui.keystore"
  printf -- '---\nkeystore:\n  File: %s\nenvs:\n  - alias: testnet\n    rpc: "http://127.0.0.1:9"\n' \
    "$work/cfg/sui.keystore" > "$work/cfg/client.yaml"
  printf -- '    ws: ~\n    basic_auth: ~\nactive_env: testnet\nactive_address: ~\n' >> "$work/cfg/client.yaml"
  cp -r "$pkg" "$work/src/membership"
  rm -rf "$work/src/membership/build"
  run_sui() {
    (cd "$work/src/membership" && SUI_CONFIG_DIR="$work/cfg" "$sui" "$@" < /dev/null) >> "$work/sui.log" 2>&1
  }
  built=1
  run_sui move build -e testnet --silence-warnings --no-lint || built=0
  mods=$(ls -d "$work"/src/membership/build/*/bytecode_modules 2> /dev/null | head -n 1 || true)
  [ -n "$mods" ] || built=0
  [ "$built" -eq 0 ] || run_sui move summary --bytecode -p "$mods" --output-directory "$view/summary" || built=0
  [ "$built" -eq 0 ] || (cd "$work/src/membership" && SUI_CONFIG_DIR="$work/cfg" "$sui" move disassemble \
    "$mods/membership.mv" < /dev/null) > "$view/membership.dis" 2>> "$work/sui.log" || built=0
  if grep -q -i -E 'recovery phrase|mnemonic|secret key' "$work/sui.log" "$view/membership.dis" 2> /dev/null ||
    [ "$(cat "$work/cfg/sui.keystore")" != "[]" ]; then
    echo "step-complete(membership): STOP, sui printed or stored key material"; exit 3
  fi
  [ "$built" -eq 1 ] ||
    { echo "step-complete(membership): the membership package did not build"; tail -n 20 "$work/sui.log"; exit 2; }
fi

# The Lean byte list: the lines from `abbrev VK` to the closing bracket, numerals only.
awk '/^abbrev VK /{on = 1; next} on {print} on && /\]/ {exit}' "$mint" |
  { grep -o '([0-9]* : BoundedNat (2^8))' || true; } | sed -E 's/^\(([0-9]*) .*/\1/' | tr '\n' ' ' > "$work/vk.lean"

python3 -I - "$view" "$work/vk.lean" "$work/move-cap" > "$work/move-names" <<'PY' || { echo "step-complete(membership): FAIL"; exit 1; }
import glob, json, re, sys

view, vk_lean, cap_out = sys.argv[1], sys.argv[2], sys.argv[3]
found = glob.glob(view + "/summary/*/membership.json")
if len(found) != 1:
    sys.exit("step-complete(membership): want one compiled membership module, found %d" % len(found))
own = json.load(open(found[0]))["id"]["address"]
bad = []
CONSUMES = ["consume", "consume_for_deposit", "consume_for_keeper", "consume_for_keeper_read", "consume_for_seal",
            "consume_for_spend"]
MINTS = ["from_proof", "from_proof_seal"]

def is_type(t, module, name):
    d = t.get("Datatype") if isinstance(t, dict) else None
    return bool(d) and d["name"] == name and d["module"]["name"] == module and (
        d["module"]["address"] == own or module != "membership")

def mentions(t, module, name):
    if is_type(t, module, name):
        return True
    if isinstance(t, dict):
        return any(mentions(v, module, name) for v in t.values())
    if isinstance(t, list):
        return any(mentions(v, module, name) for v in t)
    return False

def ref_to(t, mutable, module, name):
    r = t.get("Reference") if isinstance(t, dict) else None
    return bool(r) and r[0] in mutable and is_type(r[1], module, name)

def mut_ref(t):
    return isinstance(t, dict) and "Reference" in t and t["Reference"][0]

steps, cap_steps, with_cap, returns_m, takes_m = [], [], set(), [], []
for path in sorted(glob.glob(view + "/summary/" + own + "/*.json")):
    mod = json.load(open(path))
    m = mod["id"]["name"]
    if m == "membership":
        for s, want in (("Membership", []), ("PassAdminCap", ["Key", "Store"]), ("PassKey", ["Key"])):
            got = sorted(mod["structs"].get(s, {"abilities": ["missing"]})["abilities"])
            if got != want:
                bad.append("struct %s has abilities %s, the proofs assume %s" % (s, got, want))
    for kind in ("structs", "enums"):
        for s, decl in mod.get(kind, {}).items():
            if mentions(decl, "membership", "Membership"):
                bad.append("%s::%s has a field whose type mentions Membership" % (m, s))
    for name, f in mod["functions"].items():
        params = [p["type_"] for p in f["parameters"]]
        rets = f["return_"]
        open_ = f["visibility"] != "Private" or f["entry"]
        where = m + "::" + name
        if m != "membership":
            for t in params + rets:
                for s in ("PassKey", "PassAdminCap"):
                    if mentions(t, "membership", s) and not ref_to(t, (False, True), "membership", s):
                        bad.append("%s holds a %s other than by reference" % (where, s))
            continue
        if any(mentions(p, "membership", "PassAdminCap") for p in params):
            with_cap.add(name)
        if mentions(rets, "membership", "Membership"):
            returns_m.append(name)
        for p in params:
            if mentions(p, "membership", "Membership"):
                takes_m.append(name)
                if not is_type(p, "membership", "Membership"):
                    bad.append(where + " takes a Membership other than by value")
        if not open_:
            continue
        if any(mentions(p, "membership", "PassKey") and not ref_to(p, (False,), "membership", "PassKey")
               for p in params):
            steps.append(name)
            if name not in with_cap:
                bad.append(where + " can change a PassKey and has no PassAdminCap parameter")
        if any(mentions(p, "membership", "PassAdminCap") and not ref_to(p, (False,), "membership", "PassAdminCap")
               for p in params):
            cap_steps.append(name)
        leaks = [s for s in ("PassKey", "PassAdminCap") if mentions(rets, "membership", s)]
        if mentions(rets, "object", "UID"):
            leaks.append("UID")
        if any(mut_ref(t) for t in rets):
            leaks.append("a mutable reference")
        if leaks:
            bad.append(where + " returns " + ", ".join(leaks))

fn, in_consts, consts, vk_loads = None, False, {}, []
packs = {"Membership": [], "PassAdminCap": [], "PassKey": []}
unpacks = {"Membership": [], "PassAdminCap": [], "PassKey": []}
writers = {"Membership": set(), "PassKey": set()}
readers, provers = set(), set()
for line in open(view + "/membership.dis"):
    if line.startswith("Constants ["):
        in_consts = True
        continue
    if in_consts:
        c = re.match(r"^\s*(\d+) => vector<u8>: ([0-9a-f]+)\s*$", line)
        if c:
            consts[int(c.group(1))] = c.group(2)
        continue
    head = re.match(r"^(?:public(?:\(\w+\))? |entry |native )*(\w+)(?:<[^(]*>)?\(", line)
    if head and not line.startswith(("\t", " ")):
        fn = head.group(1)
    for s in packs:
        if re.search(r"\bPack(?:Generic)?\[\d+\]\(%s\b" % s, line):
            packs[s].append(fn)
        if re.search(r"\bUnpack(?:Generic)?\[\d+\]\(%s\b" % s, line):
            unpacks[s].append(fn)
    for s in writers:
        if re.search(r"\bMutBorrowField(?:Generic)?\[\d+\]\(%s\." % s, line):
            writers[s].add(fn)
    if re.search(r"\b(?:Imm|Mut)BorrowField(?:Generic)?\[\d+\]\(Membership\.", line):
        readers.add(fn)
    if re.search(r"\bCall (?:[0-9a-fx]+[.:]+)?(?:membership::)?assert_proved\b", line):
        provers.add(fn)
    load = re.search(r"\bLdConst\[(\d+)\]\(vector<u8>", line)
    if load and fn == "assert_proved":
        vk_loads.append(int(load.group(1)))

def want(label, got, expected):
    if sorted(map(str, got)) != sorted(expected):
        bad.append("%s: %s; the proofs assume: %s" % (label, ", ".join(sorted(map(str, got))) or "nowhere",
                                                      ", ".join(sorted(expected)) or "nowhere"))

want("Membership is packed in", packs["Membership"], MINTS)
want("Membership is returned by", returns_m, MINTS)
want("Membership is unpacked in", unpacks["Membership"], CONSUMES)
want("Membership is taken by", takes_m, CONSUMES)
want("a field of Membership is borrowed mutably in", writers["Membership"], [])
for name in sorted(readers - set(MINTS) - set(CONSUMES)):
    bad.append("%s borrows a field of Membership and is not a mint or consume function" % name)
want("assert_proved is called from", provers, MINTS)
want("PassAdminCap is packed in", packs["PassAdminCap"], ["init"])
want("PassAdminCap is unpacked in", unpacks["PassAdminCap"], [])
want("PassKey is packed in", packs["PassKey"], ["init", "new_pass_key"])
want("PassKey is unpacked in", unpacks["PassKey"], [])
for name in sorted(set(packs["PassKey"]) - {"init"}):
    if name not in with_cap:
        bad.append("%s builds a PassKey and has no PassAdminCap parameter" % name)
for name in sorted(writers["PassKey"] - set(steps)):
    bad.append("%s writes a PassKey field and is not an open function that takes the key mutably" % name)

lean_vk = [int(x) for x in open(vk_lean).read().split()]
if len(vk_loads) != 1:
    bad.append("want one byte-vector constant loaded by assert_proved, found %d" % len(vk_loads))
elif vk_loads[0] not in consts:
    bad.append("the constant assert_proved loads is not printed as hex bytes, so it is not the VK of the proofs")
else:
    raw = bytes.fromhex(consts[vk_loads[0]])
    n, shift, i = 0, 0, 0
    while True:
        n |= (raw[i] & 0x7F) << shift
        shift += 7
        i += 1
        if raw[i - 1] < 0x80:
            break
    body = list(raw[i:])
    if n != len(body) or not body:
        bad.append("the verifying key constant does not decode as a byte vector")
    elif body != lean_vk:
        bad.append("VK in MembershipMint.lean (%d bytes) differs from the constant assert_proved loads (%d bytes)"
                   % (len(lean_vk), len(body)))

for b in bad:
    print("step-complete(membership): " + b, file=sys.stderr)
print(len(lean_vk))
print("\n".join(sorted(steps)))
open(cap_out, "w").write("".join(n + "\n" for n in sorted(cap_steps)))
sys.exit(1 if bad else 0)
PY
vk_bytes=$(head -n 1 "$work/move-names")
tail -n +2 "$work/move-names" | sed '/^$/d' | sort > "$work/move"

awk '
  /^inductive Step[ :]/ { n++; on = 1; next }
  on && /^[^ \t]/ { on = 0 }
  on && /^[ \t]*\|[ \t]*[A-Za-z_]/ { sub(/^[ \t]*\|[ \t]*/, ""); sub(/[^A-Za-z0-9_].*/, ""); print }
  END { if (n != 1) { print "step-complete(membership): want one inductive Step, found " n+0 > "/dev/stderr"; exit 1 } }
' "$key" | sort > "$work/step"
awk '
  /^inductive CapStep[ :]/ { n++; on = 1; next }
  on && /^[^ \t]/ { on = 0 }
  on && /^[ \t]*\|[ \t]*[A-Za-z_]/ { sub(/^[ \t]*\|[ \t]*/, ""); sub(/[^A-Za-z0-9_].*/, ""); print }
  END { if (n != 1) { print "step-complete(membership): want one inductive CapStep, found " n+0 > "/dev/stderr"; exit 1 } }
' "$issuer" | sort > "$work/capstep"

failed=0
sort -o "$work/move-cap" "$work/move-cap"
for set in move step move-cap capstep; do
  [ -s "$work/$set" ] || { echo "step-complete(membership): no $set names found"; failed=1; }
  dups=$(uniq -d "$work/$set")
  [ -z "$dups" ] || { echo "step-complete(membership): $set names repeated: $dups"; failed=1; }
done
if ! diff -u --label "compiled membership functions that can change a PassKey" --label "Step constructors ($key)" \
  "$work/move" "$work/step" > "$work/diff"; then
  echo "step-complete(membership): Step constructors differ from the compiled module (- missing, + extra)"
  tail -n +4 "$work/diff"
  failed=1
fi
if ! diff -u --label "compiled membership functions that can write a PassAdminCap" \
  --label "CapStep constructors ($issuer)" "$work/move-cap" "$work/capstep" > "$work/diff"; then
  echo "step-complete(membership): CapStep constructors differ from the compiled module (- missing, + extra)"
  tail -n +4 "$work/diff"
  failed=1
fi
[ "$failed" -eq 0 ] || exit 1
echo "step-complete(membership): $(wc -l < "$work/move") functions and constructors match, $vk_bytes VK bytes match"
echo "step-complete(membership): $(wc -l < "$work/move-cap") cap function and CapStep constructor match"
