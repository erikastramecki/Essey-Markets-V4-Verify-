#!/bin/bash
# Fails when the pool spend-once proof stops covering every way a pool can change.
# What it is for: drift. A new or changed function in ordinary code that the proofs do not cover fails here. It is
# not a defence against proof files, specs and source edited together to deceive it; that is what review is for.
# It reads the COMPILED pool package (a non-test build of a copy: signatures with resolved types from the bytecode
# summary, bodies from the disassembly of pool), never the Move source text, so no spelling of a type, path, alias or
# attribute can hide a function. With P = essey_v4_pool::pool::Pool, matched with any type arguments:
#   * in module pool, the public, public(package) and entry functions with a parameter that mentions P other than as
#     `&P` must be exactly the constructors of `inductive Step` in PoolSpend.lean and exactly the `<name>_keeps_spent`
#     specs of spent_frame.move, each with a proof file that states its theorem (comments are stripped from all three);
#   * no such function of pool returns `&mut` anything, or a type that mentions P, `UID` or `Table`, and none takes
#     `&mut UID`; no open function anywhere in the package returns `&mut` P, `UID` or `Table`;
#   * P has `key` and no other ability; pool packs P only in `new_pool` or `create` and never unpacks it;
#   * outside pool, no function mentions P other than as `&P` or `&mut P` (it can then change a pool only through
#     pool's functions), and no struct or enum of the package has a field whose type mentions P.
# usage: check-step-complete.sh [move-root PoolSpend.lean spent_frame.move frame-proofs-dir]
#   move-root holds v3/ and v4/ (default: this repo's move/). SUI_BIN names the sui binary (default: sui on PATH).
#   POOL_VIEW=<dir> reuses the compiled view a previous run left in that dir instead of building.
# exit 0 match, 1 mismatch or refusal, 2 cannot run (missing file, no sui, build failed), 3 sui printed key material.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
move=${1:-$here/../../move}
lean=${2:-$here/../specs/pool_specs/lean/Proofs/PoolSpend.lean}
frame=${3:-$here/../specs/pool_specs/sources/spent_frame.move}
proofs=${4:-$here/../specs/pool_specs/lean/essey_v4_pool_specs/Spent_frame_Proofs}
for f in "$lean" "$frame"; do [ -f "$f" ] || { echo "step-complete: missing $f"; exit 2; }; done
[ -d "$proofs" ] || { echo "step-complete: missing $proofs"; exit 2; }
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

view=${POOL_VIEW:-$work/view}
if [ ! -f "$view/pool.dis" ]; then
  sui=${SUI_BIN:-sui}
  command -v "$sui" > /dev/null || { echo "step-complete: no sui binary ($sui); set SUI_BIN"; exit 2; }
  [ -d "$move/v4/pool/sources" ] || { echo "step-complete: missing $move/v4/pool/sources"; exit 2; }
  # sui runs only against a config written here, with an empty keystore and an address nothing listens on.
  mkdir -p "$work/cfg" "$work/src" "$view"
  printf '[]\n' > "$work/cfg/sui.keystore"
  printf -- '---\nkeystore:\n  File: %s\nenvs:\n  - alias: testnet\n    rpc: "http://127.0.0.1:9"\n' \
    "$work/cfg/sui.keystore" > "$work/cfg/client.yaml"
  printf -- '    ws: ~\n    basic_auth: ~\nactive_env: testnet\nactive_address: ~\n' >> "$work/cfg/client.yaml"
  cp -r "$move/v3" "$move/v4" "$work/src/"
  rm -rf "$work/src/v4/pool/build"
  run_sui() { (cd "$work/src/v4/pool" && SUI_CONFIG_DIR="$work/cfg" "$sui" "$@" < /dev/null) >> "$work/sui.log" 2>&1; }
  built=1
  run_sui move build -e testnet --silence-warnings --no-lint || built=0
  mods=$work/src/v4/pool/build/essey_v4_pool/bytecode_modules
  [ "$built" -eq 0 ] || run_sui move summary --bytecode -p "$mods" --output-directory "$view/summary" || built=0
  [ "$built" -eq 0 ] || (cd "$work/src/v4/pool" && SUI_CONFIG_DIR="$work/cfg" "$sui" move disassemble \
    "$mods/pool.mv" < /dev/null) > "$view/pool.dis" 2>> "$work/sui.log" || built=0
  if grep -q -i -E 'recovery phrase|mnemonic|secret key' "$work/sui.log" "$view/pool.dis" 2> /dev/null ||
    [ "$(cat "$work/cfg/sui.keystore")" != "[]" ]; then
    echo "step-complete: STOP, sui printed or stored key material"; exit 3
  fi
  [ "$built" -eq 1 ] || { echo "step-complete: the pool package did not build"; tail -n 20 "$work/sui.log"; exit 2; }
fi

python3 -I - "$view" > "$work/move-names" <<'PY' || { echo "step-complete: FAIL"; exit 1; }
import glob, json, re, sys

view = sys.argv[1]
pools = glob.glob(view + "/summary/*/pool.json")
if len(pools) != 1:
    sys.exit("step-complete: want one compiled pool module, found %d" % len(pools))
pool_mod = json.load(open(pools[0]))
own = pool_mod["id"]["address"]
bad = []
if pool_mod["structs"]["Pool"]["abilities"] != ["Key"]:
    bad.append("Pool abilities are %s, want key only" % pool_mod["structs"]["Pool"]["abilities"])

def has_mut_ref(t):
    if isinstance(t, dict):
        r = t.get("Reference")
        return bool(r and r[0]) or any(has_mut_ref(v) for v in t.values())
    return isinstance(t, list) and any(has_mut_ref(v) for v in t)

# A type is matched by module and name, with any type arguments; pool must be this package's own module.
def is_type(t, module, name):
    d = t.get("Datatype") if isinstance(t, dict) else None
    return bool(d) and d["name"] == name and d["module"]["name"] == module and (
        d["module"]["address"] == own or module != "pool")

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

INNER = (("pool", "Pool"), ("object", "UID"), ("table", "Table"))
steps = []
for path in sorted(glob.glob(view + "/summary/" + own + "/*.json")):
    mod = json.load(open(path))
    m = mod["id"]["name"]
    for kind in ("structs", "enums"):
        for s, decl in (mod.get(kind) or {}).items():
            if mentions(decl, "pool", "Pool"):
                bad.append("%s::%s has a field whose type mentions Pool" % (m, s))
    for name, f in mod["functions"].items():
        params = [p["type_"] for p in f["parameters"]]
        rets = f["return_"]
        open_ = f["visibility"] != "Private" or f["entry"]
        where = m + "::" + name
        if open_:
            for t in rets:
                for mod_name, s in INNER:
                    if ref_to(t, (True,), mod_name, s):
                        bad.append("%s returns &mut %s" % (where, s))
        if m == "pool":
            if not open_:
                continue
            if any(mentions(p, "pool", "Pool") and not ref_to(p, (False,), "pool", "Pool") for p in params):
                steps.append(name)
            leaks = [s for mod_name, s in INNER if mentions(rets, mod_name, s)]
            if has_mut_ref(rets):
                leaks.append("&mut")
            if leaks:
                bad.append(where + " returns " + ", ".join(leaks))
            if any(ref_to(p, (True,), "object", "UID") for p in params):
                bad.append(where + " takes &mut UID")
        else:
            for t in params + rets:
                if mentions(t, "pool", "Pool") and not ref_to(t, (False, True), "pool", "Pool"):
                    bad.append(where + " holds a Pool other than by reference")

fn, packs, unpacks = None, [], []
for line in open(view + "/pool.dis"):
    head = re.match(r"^(?:public(?:\(\w+\))? |entry |native )*(\w+)(?:<[^(]*>)?\(", line)
    if head and not line.startswith(("\t", " ")):
        fn = head.group(1)
        continue
    if re.search(r"\bPack(?:Generic)?\[\d+\]\(Pool\b", line):
        packs.append(fn)
    if re.search(r"\bUnpack(?:Generic)?\[\d+\]\(Pool\b", line):
        unpacks.append(fn)
if not packs or set(packs) - {"new_pool", "create"}:
    bad.append("want Pool packed only in new_pool or create; packed in: " + (", ".join(map(str, packs)) or "nowhere"))
if unpacks:
    bad.append("Pool is unpacked in: " + ", ".join(map(str, unpacks)))

for b in sorted(set(bad)):
    print("step-complete: " + b, file=sys.stderr)
print("\n".join(sorted(steps)))
sys.exit(1 if bad else 0)
PY
sed -i '/^$/d' "$work/move-names"
sort -o "$work/move" "$work/move-names"

perl -0777 -pe 's{/-.*?-/}{ }gs; s{--[^\n]*}{}g' "$lean" > "$work/lean-code"
awk '
  /^inductive Step[ :]/ { n++; on = 1; next }
  on && /^[^ \t]/ { on = 0 }
  on && /^[ \t]*\|[ \t]*[A-Za-z_]/ { sub(/^[ \t]*\|[ \t]*/, ""); sub(/[^A-Za-z0-9_].*/, ""); print }
  END { if (n != 1) { print "step-complete: want one inductive Step, found " n+0 > "/dev/stderr"; exit 1 } }
' "$work/lean-code" | sort > "$work/step"

# A frame spec counts when spent_frame.move declares it outside a comment and its proof file states its theorem
# outside a comment. Whether that theorem is proven is the audit's job, not this script's.
perl -0777 -pe 's{/\*.*?\*/}{ }gs; s{//[^\n]*}{}g' "$frame" > "$work/frame-code"
{ grep -o -E '\bfun[[:space:]]+[A-Za-z0-9_]+_keeps_spent\b' "$work/frame-code" || true; } |
  sed -E 's/^fun[[:space:]]+//; s/_keeps_spent$//' | sort > "$work/spec"
for f in "$proofs"/*_keeps_spent_correct.lean; do
  [ -f "$f" ] || continue
  name=$(basename "$f" _keeps_spent_correct.lean)
  perl -0777 -pe 's{/-.*?-/}{ }gs; s{--[^\n]*}{}g' "$f" | grep -q -E "^theorem ${name}_keeps_spent_correct\b" ||
    { echo "step-complete: $f does not state its theorem" >&2; exit 1; }
  echo "$name"
done | sort > "$work/spec-proof" || exit 1
cmp -s "$work/spec" "$work/spec-proof" ||
  { echo "step-complete: frame specs and their proof files differ"; diff "$work/spec" "$work/spec-proof" || true; exit 1; }

failed=0
for set in move step spec; do
  [ -s "$work/$set" ] || { echo "step-complete: no $set names found"; failed=1; }
  dups=$(uniq -d "$work/$set")
  [ -z "$dups" ] || { echo "step-complete: $set names repeated: $dups"; failed=1; }
done
compare() {
  local label=$1 other=$2
  if ! diff -u --label "compiled pool functions that take a Pool" --label "$label" "$work/move" "$work/$other" \
    > "$work/diff"; then
    echo "step-complete: $label differs from the compiled module (- missing, + extra)"
    tail -n +4 "$work/diff"
    failed=1
  fi
}
compare "Step constructors ($lean)" step
compare "*_keeps_spent specs ($frame)" spec
[ "$failed" -eq 0 ] || exit 1
echo "step-complete: $(wc -l < "$work/move") functions, constructors and specs match"
