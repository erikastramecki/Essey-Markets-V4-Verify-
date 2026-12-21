#!/bin/bash
# Fails when the state-book spend-once proof stops covering every way a book can change.
# What it is for: drift. A new or changed function in ordinary code that the proofs do not cover fails here. It is
# not a defence against proof files, specs and source edited together to deceive it; that is what review is for.
# It reads the COMPILED loan package (a non-test build of a copy: signatures with resolved types from the bytecode
# summary, bodies from the disassembly of state_book). With S = essey_v4::state_book::StateBook:
#   * in module state_book, the public, public(package) and entry functions with a parameter that mentions S other
#     than as `&S` must be exactly the constructors of `inductive Step` in BookSpend.lean, less `outside` (which must
#     be there once), and exactly the `<name>_keeps_spent` specs of book_frame.move, each with a proof file that
#     holds its theorem (comments are stripped from all three before reading);
#   * no such function of state_book returns `&mut` anything, or a type that mentions S, `UID`, `NullKey` or
#     `LeafKey`, and none takes `&mut UID`;
#   * in state_book's bytecode a `NullKey` or `LeafKey` is packed only by those functions and by the getters
#     is_spent, has_leaf, record and is_faulted (each takes `&S`, so it can only read with the key), and `S.id` is
#     borrowed mutably only by those functions;
#   * outside state_book, no function mentions S other than as `&S` or `&mut S` (it can then change the book only
#     through state_book), none mentions `NullKey`, `LeafKey` or `FaultTreeKey`, and no public one returns `&mut UID`;
#   * one book per package, never destroyed or wrapped: S has `key` and no other ability, state_book packs S once,
#     in `init`, `init` has no branch, nothing calls `init`, and S is never unpacked;
#   * the book's two writes are reached only through proven code: `state_book::apply` and `state_book::mark_faulted`
#     are public(package) and not entry, `apply` is called by exactly action::act, act_pair, act_unpriced and
#     act_unpriced_standin, `mark_faulted` by exactly outer::fault_inner, and that private function by exactly
#     outer::prove_fault (bodies from the disassembly of every module of the package);
#   * the spent IMT changes only through `spent_imt::insert`: it is the one open function of spent_imt that takes
#     `&mut UID`, it is public(package) and not entry, and `state_book::apply` is its one caller;
#   * no field of S (`id`, `tree`, `tree_no`, `retired`, `version`) is borrowed mutably in state_book outside the
#     Step functions, so a private helper cannot append to `book.tree` or write a key under `book.id`;
#   * the fault tree's key `FaultTreeKey` is packed only by mark_faulted, fault_root and is_known_fault_root, and
#     named by no function outside state_book (the frame `ring_valid_of_frame` of fault_specs reads it this way);
#   * `inductive LoanBookStep` in LoanBook.lean, the package-level step relation of P0-2, has exactly the Step
#     constructors less `apply`, plus one constructor per function that calls `state_book::apply` (by name);
#   * `inductive FaultReach` in fault_specs' FaultRing.lean has exactly the Step constructors plus `start` and
#     `fault_inner` (its `outside` keeps the fault-tree fields).
# usage: check-book-step-complete.sh [move-root BookSpend.lean book_frame.move frame-proofs-dir LoanBook.lean
#   FaultRing.lean]
#   move-root holds v3/ and v4/ (default: this repo's move/). SUI_BIN names the sui binary (default: sui on PATH).
#   BOOK_VIEW=<dir> reuses the compiled view a previous run left in that dir instead of building.
# exit 0 match, 1 mismatch or refusal, 2 cannot run (missing file, no sui, build failed), 3 sui printed key material.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
move=${1:-$here/../../move}
lean=${2:-$here/../specs/loan_specs/lean/Proofs/BookSpend.lean}
frame=${3:-$here/../specs/loan_specs/sources/book_frame.move}
proofs=${4:-$here/../specs/loan_specs/lean/essey_v4_loan_specs/Book_frame_Proofs}
relation=${5:-$here/../specs/loan_specs/lean/Proofs/LoanBook.lean}
fault=${6:-$here/../specs/fault_specs/lean/Proofs/FaultRing.lean}
for f in "$lean" "$frame" "$relation" "$fault"; do [ -f "$f" ] || { echo "book-step-complete: missing $f"; exit 2; }; done
[ -d "$proofs" ] || { echo "book-step-complete: missing $proofs"; exit 2; }
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

view=${BOOK_VIEW:-$work/view}
if [ ! -f "$view/state_book.dis" ] || [ ! -d "$view/dis" ]; then
  sui=${SUI_BIN:-sui}
  command -v "$sui" > /dev/null || { echo "book-step-complete: no sui binary ($sui); set SUI_BIN"; exit 2; }
  [ -d "$move/v4/loan/sources" ] || { echo "book-step-complete: missing $move/v4/loan/sources"; exit 2; }
  # sui runs only against a config written here, with an empty keystore and an address nothing listens on.
  mkdir -p "$work/cfg" "$work/src" "$view"
  printf '[]\n' > "$work/cfg/sui.keystore"
  printf -- '---\nkeystore:\n  File: %s\nenvs:\n  - alias: testnet\n    rpc: "http://127.0.0.1:9"\n    ws: ~\n    basic_auth: ~\nactive_env: testnet\nactive_address: ~\n' \
    "$work/cfg/sui.keystore" > "$work/cfg/client.yaml"
  cp -r "$move/v3" "$move/v4" "$work/src/"
  rm -rf "$work/src/v4/loan/build"
  run_sui() { (cd "$work/src/v4/loan" && SUI_CONFIG_DIR="$work/cfg" "$sui" "$@" < /dev/null) >> "$work/sui.log" 2>&1; }
  built=1
  run_sui move build -e testnet --silence-warnings --no-lint || built=0
  mods=$work/src/v4/loan/build/essey_v4/bytecode_modules
  [ "$built" -eq 0 ] || run_sui move summary --bytecode -p "$mods" --output-directory "$view/summary" || built=0
  [ "$built" -eq 0 ] || (cd "$work/src/v4/loan" && SUI_CONFIG_DIR="$work/cfg" "$sui" move disassemble \
    "$mods/state_book.mv" < /dev/null) > "$view/state_book.dis" 2>> "$work/sui.log" || built=0
  mkdir -p "$view/dis"
  for mv in "$mods"/*.mv; do
    [ "$built" -eq 0 ] || (cd "$work/src/v4/loan" && SUI_CONFIG_DIR="$work/cfg" "$sui" move disassemble "$mv" \
      < /dev/null) > "$view/dis/$(basename "$mv" .mv).dis" 2>> "$work/sui.log" || built=0
  done
  if grep -q -r -i -E 'recovery phrase|mnemonic|secret key' "$work/sui.log" "$view/state_book.dis" "$view/dis" \
    2> /dev/null ||
    [ "$(cat "$work/cfg/sui.keystore")" != "[]" ]; then
    echo "book-step-complete: STOP, sui printed or stored key material"; exit 3
  fi
  [ "$built" -eq 1 ] || { echo "book-step-complete: the loan package did not build"; tail -n 20 "$work/sui.log"; exit 2; }
fi

python3 -I - "$view" "$work/apply-callers" > "$work/move-names" <<'PY' || { echo "book-step-complete: FAIL"; exit 1; }
import glob, json, os, re, sys

view = sys.argv[1]
books = glob.glob(view + "/summary/*/state_book.json")
if len(books) != 1:
    sys.exit("book-step-complete: want one compiled state_book module, found %d" % len(books))
book_mod = json.load(open(books[0]))
own = book_mod["id"]["address"]
bad = []
if book_mod["structs"]["StateBook"]["abilities"] != ["Key"]:
    bad.append("StateBook abilities are %s, want key only" % book_mod["structs"]["StateBook"]["abilities"])

def has_mut_ref(t):
    if isinstance(t, dict):
        r = t.get("Reference")
        return bool(r and r[0]) or any(has_mut_ref(v) for v in t.values())
    return isinstance(t, list) and any(has_mut_ref(v) for v in t)

def is_type(t, module, name):
    d = t.get("Datatype") if isinstance(t, dict) else None
    return bool(d) and d["name"] == name and d["module"]["name"] == module and (
        d["module"]["address"] == own or module != "state_book")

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

steps = []
imt_writers = set()
for path in sorted(glob.glob(view + "/summary/" + own + "/*.json")):
    mod = json.load(open(path))
    m = mod["id"]["name"]
    for name, f in mod["functions"].items():
        params = [p["type_"] for p in f["parameters"]]
        rets = f["return_"]
        open_ = f["visibility"] != "Private" or f["entry"]
        where = m + "::" + name
        keys = [k for k in ("NullKey", "LeafKey", "FaultTreeKey") if mentions(params + rets, "state_book", k)]
        if m == "spent_imt" and open_ and any(ref_to(p, (True,), "object", "UID") for p in params):
            imt_writers.add(name)
        if m == "state_book":
            if not open_:
                continue
            if any(mentions(p, "state_book", "StateBook") and not ref_to(p, (False,), "state_book", "StateBook")
                   for p in params):
                steps.append(name)
            leaks = [k for k in ("StateBook", "NullKey", "LeafKey") if mentions(rets, "state_book", k)]
            if mentions(rets, "object", "UID"):
                leaks.append("UID")
            if has_mut_ref(rets):
                leaks.append("&mut")
            if leaks:
                bad.append(where + " returns " + ", ".join(leaks))
            if any(ref_to(p, (True,), "object", "UID") for p in params):
                bad.append(where + " takes &mut UID")
        else:
            if keys:
                bad.append(where + " names " + ", ".join(keys))
            for t in params + rets:
                if mentions(t, "state_book", "StateBook") and not ref_to(t, (False, True), "state_book", "StateBook"):
                    bad.append(where + " holds a StateBook other than by reference")
            if open_ and any(ref_to(t, (True,), "object", "UID") for t in rets):
                bad.append(where + " returns &mut UID")

READERS = {"is_spent", "has_leaf", "record", "is_faulted"}
FAULT_KEY = {"mark_faulted", "fault_root", "is_known_fault_root"}
fn, packs, unpacks = None, [], []
for line in open(view + "/state_book.dis"):
    head = re.match(r"^(?:public(?:\(\w+\))? |entry )*(\w+)(?:<[^(]*>)?\(", line)
    if head and not line.startswith(("\t", " ")):
        fn = head.group(1)
        continue
    if re.search(r"\bPack(?:Generic)?\[\d+\]\(StateBook\b", line):
        packs.append(fn)
    if re.search(r"\bUnpack(?:Generic)?\[\d+\]\(StateBook\b", line):
        unpacks.append(fn)
    key = re.search(r"\bPack(?:Generic)?\[\d+\]\((NullKey|LeafKey)\b", line)
    if key and fn not in READERS and fn not in steps:
        bad.append("state_book::%s packs a %s" % (fn, key.group(1)))
    if re.search(r"\bPack(?:Generic)?\[\d+\]\(FaultTreeKey\b", line) and fn not in FAULT_KEY:
        bad.append("state_book::%s packs a FaultTreeKey" % fn)
    field = re.search(r"\bMutBorrowField(?:Generic)?\[\d+\]\(StateBook\.(\w+)\b", line)
    if field and fn not in steps:
        bad.append("state_book::%s borrows StateBook.%s mutably" % (fn, field.group(1)))
    if fn == "init" and re.search(r"^\s*\d+: (?:BrTrue|BrFalse|Branch)\b", line):
        bad.append("init branches: " + line.strip())
    if re.search(r"^\s*\d+: Call init\(", line):
        bad.append("state_book::%s calls init" % fn)
# Who calls the book's two writes. Both are public(package), so only this package's modules can; the private
# fault_inner only from outer. A call inside a macro shows under the function the macro expanded into.
WRITES = {
    ("state_book", "apply"): {"action::act", "action::act_pair", "action::act_unpriced", "action::act_unpriced_standin"},
    ("state_book", "mark_faulted"): {"outer::fault_inner"},
    ("outer", "fault_inner"): {"outer::prove_fault"},
    ("spent_imt", "insert"): {"state_book::apply"},
}
# The spent IMT's fields change only through insert, and insert only through apply (Proofs/Imt.lean `Run`).
if imt_writers != {"insert"}:
    bad.append("spent_imt functions that take &mut UID: %s, want exactly insert" % (", ".join(sorted(imt_writers)) or "none"))
for (m, name), vis in ((("state_book", "apply"), "Friend"), (("state_book", "mark_faulted"), "Friend"),
                       (("outer", "fault_inner"), "Private"), (("spent_imt", "insert"), "Friend")):
    mods = glob.glob(view + "/summary/" + own + "/" + m + ".json")
    f = json.load(open(mods[0]))["functions"].get(name) if len(mods) == 1 else None
    if f is None:
        bad.append("%s::%s not found in the compiled package" % (m, name))
    elif f["visibility"] != vis or f["entry"]:
        bad.append("%s::%s is %s%s, want %s" % (m, name, f["visibility"], " entry" if f["entry"] else "", vis))
callers = {k: set() for k in WRITES}
dis_files = sorted(glob.glob(view + "/dis/*.dis"))
if not any(p.endswith("/state_book.dis") for p in dis_files):
    bad.append("no disassembly of the package's modules")
for path in dis_files:
    mod, cur = os.path.basename(path)[: -len(".dis")], None
    for line in open(path):
        head = re.match(r"^(?:public(?:\(\w+\))? |entry )*(\w+)(?:<[^(]*>)?\(", line)
        if head and not line.startswith(("\t", " ")):
            cur = head.group(1)
            continue
        call = re.match(r"^\s*\d+: Call(?:Generic)?(?:\[\d+\])? (?:(\w+)::)?(\w+)\b", line)
        if call and (call.group(1) or mod, call.group(2)) in callers:
            callers[(call.group(1) or mod, call.group(2))].add(mod + "::" + str(cur))
open(sys.argv[2], "w").write("".join(c.split("::")[1] + "\n" for c in sorted(callers[("state_book", "apply")])))
for (m, name), want in sorted(WRITES.items()):
    if callers[(m, name)] != want:
        bad.append("%s::%s is called by %s, want exactly %s" % (m, name, ", ".join(sorted(callers[(m, name)])) or "nothing",
                                                             ", ".join(sorted(want))))

if packs != ["init"]:
    bad.append("want one StateBook pack, in init; packed in: " + (", ".join(map(str, packs)) or "nowhere"))
if unpacks:
    bad.append("StateBook is unpacked in: " + ", ".join(map(str, unpacks)))

for b in sorted(set(bad)):
    print("book-step-complete: " + b, file=sys.stderr)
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
  END { if (n != 1) { print "book-step-complete: want one inductive Step, found " n+0 > "/dev/stderr"; exit 1 } }
' "$work/lean-code" | sort > "$work/step-all"
[ "$(grep -c -x outside "$work/step-all")" -eq 1 ] || { echo "book-step-complete: want one outside constructor"; exit 1; }
grep -v -x outside "$work/step-all" > "$work/step" || true

# A frame spec counts when book_frame.move declares it outside a comment and its proof file states its theorem
# outside a comment. Whether that theorem is proven is the audit's job, not this script's.
perl -0777 -pe 's{/\*.*?\*/}{ }gs; s{//[^\n]*}{}g' "$frame" > "$work/frame-code"
{ grep -o -E '\bfun[[:space:]]+[A-Za-z0-9_]+_keeps_spent\b' "$work/frame-code" || true; } |
  sed -E 's/^fun[[:space:]]+//; s/_keeps_spent$//' | sort > "$work/spec-src"
for f in "$proofs"/*_keeps_spent_correct.lean; do
  [ -f "$f" ] || continue
  name=$(basename "$f" _keeps_spent_correct.lean)
  perl -0777 -pe 's{/-.*?-/}{ }gs; s{--[^\n]*}{}g' "$f" | grep -q -E "^theorem ${name}_keeps_spent_correct\b" ||
    { echo "book-step-complete: $f does not state its theorem" >&2; exit 1; }
  echo "$name"
done | sort > "$work/spec-proof" || exit 1
cp "$work/spec-src" "$work/spec"
cmp -s "$work/spec-src" "$work/spec-proof" ||
  { echo "book-step-complete: frame specs and their proof files differ"; diff "$work/spec-src" "$work/spec-proof" || true; exit 1; }

failed=0
for set in move step spec; do
  [ -s "$work/$set" ] || { echo "book-step-complete: no $set names found"; failed=1; }
  dups=$(uniq -d "$work/$set")
  [ -z "$dups" ] || { echo "book-step-complete: $set names repeated: $dups"; failed=1; }
done
compare() {
  local label=$1 other=$2
  if ! diff -u --label "compiled state_book functions that take a StateBook" --label "$label" "$work/move" "$work/$other" \
    > "$work/diff"; then
    echo "book-step-complete: $label differs from the compiled module (- missing, + extra)"
    tail -n +4 "$work/diff"
    failed=1
  fi
}
compare "Step constructors ($lean)" step
compare "*_keeps_spent specs ($frame)" spec
[ "$failed" -eq 0 ] || exit 1

# P0-2: LoanBookStep is the book's Step less `apply`, plus one constructor per caller of `apply`, so a proof over
# LoanBookStep covers every compiled path to a stored leaf.
perl -0777 -pe 's{/-.*?-/}{ }gs; s{--[^\n]*}{}g' "$relation" > "$work/relation-code"
awk '
  /^inductive LoanBookStep[ :]/ { n++; on = 1; next }
  on && /^[^ \t]/ { on = 0 }
  on && /^[ \t]*\|[ \t]*[A-Za-z_]/ { sub(/^[ \t]*\|[ \t]*/, ""); sub(/[^A-Za-z0-9_].*/, ""); print }
  END { if (n != 1) { print "book-step-complete: want one inductive LoanBookStep, found " n+0 > "/dev/stderr"; exit 1 } }
' "$work/relation-code" | sort > "$work/relation" || exit 1
[ -z "$(uniq -d "$work/relation")" ] || { echo "book-step-complete: LoanBookStep constructors repeated"; exit 1; }
{ grep -v -x apply "$work/step-all"; cat "$work/apply-callers"; } | sort > "$work/relation-want"
if ! diff -u --label "Step less apply, plus the callers of apply" --label "LoanBookStep constructors ($relation)" \
  "$work/relation-want" "$work/relation" > "$work/diff"; then
  echo "book-step-complete: LoanBookStep constructors differ (- missing, + extra)"
  tail -n +4 "$work/diff"
  exit 1
fi

# P1-2 frame: FaultReach names every Step constructor, so the fault ring covers every book step.
perl -0777 -pe 's{/-.*?-/}{ }gs; s{--[^\n]*}{}g' "$fault" > "$work/fault-code"
awk '
  /^inductive FaultReach[ :]/ { n++; on = 1; next }
  on && /^[^ \t]/ { on = 0 }
  on && /^[ \t]*\|[ \t]*[A-Za-z_]/ { sub(/^[ \t]*\|[ \t]*/, ""); sub(/[^A-Za-z0-9_].*/, ""); print }
  END { if (n != 1) { print "book-step-complete: want one inductive FaultReach, found " n+0 > "/dev/stderr"; exit 1 } }
' "$work/fault-code" | sort > "$work/fault-reach" || exit 1
[ -z "$(uniq -d "$work/fault-reach")" ] || { echo "book-step-complete: FaultReach constructors repeated"; exit 1; }
{ cat "$work/step-all"; printf 'fault_inner\nstart\n'; } | sort > "$work/fault-want"
if ! diff -u --label "Step plus start and fault_inner" --label "FaultReach constructors ($fault)" \
  "$work/fault-want" "$work/fault-reach" > "$work/diff"; then
  echo "book-step-complete: FaultReach constructors differ (- missing, + extra)"
  tail -n +4 "$work/diff"
  exit 1
fi
echo "book-step-complete: $(wc -l < "$work/move") functions, constructors and specs match;" \
  "LoanBookStep: $(wc -l < "$work/relation") constructors match; FaultReach: $(wc -l < "$work/fault-reach") match"
