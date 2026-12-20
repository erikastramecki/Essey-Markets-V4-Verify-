#!/bin/bash
# Negative tests for check-footprints.sh that do not need the sui-prover binary.
# They need Lean 4.32.2's lake on PATH (or LEAN_BIN pointing at that bin directory).
# The full fork (`build-fork.sh`) is not invoked.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [ -n "${LEAN_BIN:-}" ]; then export PATH="$LEAN_BIN:$PATH"; fi
command -v lake >/dev/null || { echo "footprint tests: lake not on PATH"; exit 2; }
command -v lean >/dev/null || { echo "footprint tests: lean not on PATH"; exit 2; }
got=$(lean --version)
echo "$got" | grep -q 'version 4.32.2' || { echo "footprint tests: want Lean 4.32.2, got: $got"; exit 2; }

pass=0
fail=0
run() {
  local name=$1 expect=$2
  shift 2
  local work log rc
  work=$(mktemp -d)
  log="$work/log"
  cp -a "$here/fixtures/footprints/$name/." "$work/proj"
  # A symlink target that lies outside the project.
  [ ! -d "$here/fixtures/footprints/$name-outside" ] || cp -a "$here/fixtures/footprints/$name-outside/." "$work/outside"
  set +e
  "$here/check-footprints.sh" "$work/proj" >"$log" 2>&1
  rc=$?
  set -e
  local ok=1
  if [ "$expect" = pass ]; then
    [ "$rc" -eq 0 ] || ok=0
  else
    [ "$rc" -ne 0 ] || ok=0
  fi
  for needle in "$@"; do
    grep -q -F "$needle" "$log" || ok=0
  done
  if [ "$ok" -eq 1 ]; then
    echo "PASS $name (rc $rc)"
    pass=$((pass + 1))
  else
    echo "FAIL $name (rc $rc, expected $expect)"
    echo "---- log ----"
    cat "$log"
    echo "---- end ----"
    fail=$((fail + 1))
  fi
  rm -rf "$work"
}

# Positive control: the shard's own qualified theorem, footprint is the three standard axioms.
run positive pass \
  "FOUND|Pkg.Math_Proofs.pos_correct|" \
  "footprint: 1 proofs, 1 proof modules, every axiom counted by the ledger"

# A shard that only has `theorem _root_.root_false_correct` is refused. The audit would fall back
# to that bare name; this check does not.
run root-false reject \
  "|BARE|root_false_correct|" \
  "only a bare declaration resolved"

# (b) the declaration is not in the shard.
run missing reject \
  "REJECT missing_correct: lookup status=MISSING"

# (b) the declaration is present and its axiom footprint is empty.
run empty reject \
  "|FOUND|Pkg.Math_Proofs.empty_correct|" \
  "EMPTY empty_correct"

# The root-false log must not have resolved the foreign qualified homonym.
work=$(mktemp -d)
cp -a "$here/fixtures/footprints/root-false/." "$work/proj"
set +e
"$here/check-footprints.sh" "$work/proj" >"$work/log" 2>&1
set -e
if grep -q '|FOUND|Pkg.Math_Proofs.root_false_correct|' "$work/log"; then
  echo "FAIL root-false resolved the qualified homonym instead of the _root_ declaration"
  cat "$work/log"
  fail=$((fail + 1))
else
  echo "PASS root-false did not resolve the qualified homonym"
  pass=$((pass + 1))
fi
rm -rf "$work"

# Review r1 HIGH: a side-library axiom with the native_decide name, type False.
run nd-helper reject \
  "rests on Helper.large_uint_u64_1_val._native.native_decide.ax_1_1"

# Review r1 HIGH: `false = true` even when the file sits on the generator's path layout.
run nd-false-eq reject \
  "rests on large_uint_u64_1_val._native.native_decide.ax_1_1"

# The generator's real shape (`opaque <alias> := <decimal>`, `<alias>.val = <decimal>` by native_decide) counts.
run nd-literal pass \
  "|large_uint_u64_100_val|Gen.Lit|lit" \
  "footprint: 1 proofs, 1 proof modules, every axiom counted by the ledger"

# Lean review r1 (an internal development branch) MEDIUM-1: a hand-written axiom of the exact synthetic type about a false statement.
run nd-axiom-exact-type reject \
  "|large_uint_u64_1_val|Trick|no" \
  "rests on large_uint_u64_1_val._native.native_decide.ax_1_1"

# A real native_decide axiom whose compiled code (`implemented_by`) disagrees with the kernel: no axiom in source.
# Refused before any build by the token, like every compiled-code override.
run nd-implemented-by reject \
  "Gen/Lit.lean:10: build-time effect token 'implemented_by'"

# The generator module may not declare an axiom of its own.
run nd-axiom-token reject \
  "|large_uint_u64_100_val|Gen.Lit|lit" \
  "rests on large_uint_u64_100_val._native.native_decide.ax_1_1"

# The generator lines inside a block comment do not count; the real theorem is on one line.
run nd-comment-line reject \
  "|large_uint_u64_100_val|Gen.Lit|lit" \
  "rests on large_uint_u64_100_val._native.native_decide.ax_1_1"

# Lean review r1 (an internal development branch) LOW-1: the generator lines inside a raw string, then the real theorem on one line.
run nd-rawstring reject \
  "|large_uint_u64_100_val|Gen.Lit|lit" \
  "rests on large_uint_u64_100_val._native.native_decide.ax_1_1"

# The same lines inside a string nested in an interpolation `s!"{"…"}"`.
run nd-interp reject \
  "|large_uint_u64_100_val|Gen.Lit|lit" \
  "rests on large_uint_u64_100_val._native.native_decide.ax_1_1"

# Lean review r2 (an internal development branch) LOW-1 (A): a `«a"b»` name around a string holding the generator lines.
run nd-guillemet reject \
  "RANGE|large_uint_u64_100_val|17|0|17|" \
  "rests on large_uint_u64_100_val._native.native_decide.ax_1_1"

# Review r2 LOW-1 (I): the generator lines are `Other.large_uint_u64_100_val`, not the theorem the proof uses.
run nd-other-namespace reject \
  "RANGE|large_uint_u64_100_val|15|0|15|" \
  "rests on large_uint_u64_100_val._native.native_decide.ax_1_1"

# Review r2 LOW-1 (G): an `#eval` rewrites its own source during `lake build`, here into the generator's attribute.
run nd-eval-rewrites-self reject \
  "Gen/Lit.lean:1: build-time effect token '#eval'"

# Review r3 MEDIUM-1: an `#eval` starts a detached process that swaps the query for forged lines (rc 0 before).
run A-daemon reject \
  "build-time effect token '#eval'"

# An `initialize` block runs when the module is imported.
run A-init reject \
  "Gen/Lit.lean:15: build-time effect token 'initialize'"

# A lakefile `target` runs during `lake build` with no Lean token at all (it created PWNED, measured 2026-12-17).
run A-lakefile reject \
  "lakefile line outside the generator's shape:   extraDepTargets := #[\`evil]"

# A package required from outside the fork's vendor directory brings its own lakefile.
run A-require reject \
  "lakefile line outside the generator's shape: require evil from \"../outside/evil\""

# A lake-manifest.json entry that points a package outside the fork's vendor directory.
run A-manifest reject \
  "lake-manifest.json dir \"/nonexistent/evil\""

run A-lakefile-toml reject \
  "lakefile.toml: lakefile.toml"

# The proof srcDir lies outside the project (as `../lean` does in a generated output) and is scanned too.
run A-srcdir reject \
  "Proofs/Pkg/Math_Proofs/pos_nd_correct.lean:10: build-time effect token '#eval'"

# Review r3 LOW-1: Gen is a symlink to a directory outside the project, which the hash walk did not follow (rc 0 before).
run A-symdir reject \
  "refusing symlink"

# A token-bearing file counts as the fork's code only when it is byte-identical to the bundle under FOOTPRINT_SHARE.
bundle_case() {
  local name=$1 expect=$2 work rc
  work=$(mktemp -d)
  cp -a "$here/fixtures/footprints/nd-literal/." "$work/proj"
  echo "-- a bundle file may say macro" >> "$work/proj/Gen/Lit.lean"
  mkdir -p "$work/share/lemmas/Gen"
  cp "$work/proj/Gen/Lit.lean" "$work/share/lemmas/Gen/Lit.lean"
  [ "$expect" = pass ] || echo >> "$work/share/lemmas/Gen/Lit.lean"
  set +e
  FOOTPRINT_SHARE="$work/share" "$here/check-footprints.sh" "$work/proj" >"$work/log" 2>&1
  rc=$?
  set -e
  if { [ "$expect" = pass ] && [ "$rc" -eq 0 ]; } ||
    { [ "$expect" = reject ] && [ "$rc" -ne 0 ] && grep -q -F "build-time effect token 'macro'" "$work/log"; }; then
    echo "PASS $name (rc $rc)"
    pass=$((pass + 1))
  else
    echo "FAIL $name (rc $rc, expected $expect)"
    cat "$work/log"
    fail=$((fail + 1))
  fi
  rm -rf "$work"
}
bundle_case bundle-identical pass
bundle_case bundle-differs reject

# The alias must be the generator's one line `opaque <alias> : BoundedNat (2^<bits>) := <decimal>`.
run nd-alias-shape reject \
  "|large_uint_u64_100_val|Gen.Lit|lit" \
  "rests on large_uint_u64_100_val._native.native_decide.ax_1_1"

# The only attribute line counted is the generator's `@[move_effect]` or `@[move_wide_val]`.
run nd-attr-other reject \
  "|large_uint_u64_100_val|Gen.Lit|lit" \
  "rests on large_uint_u64_100_val._native.native_decide.ax_1_1"

# The alias's value must be the literal the generator writes, not a constructor.
run nd-anon-ctor reject \
  "|large_uint_u64_100_val|Gen.Lit|no" \
  "rests on large_uint_u64_100_val._native.native_decide.ax_1_1"

# `<alias>_val` must be a theorem of exactly the decided type; the generator's lines elsewhere do not count.
run nd-base-not-generator reject \
  "|large_uint_u64_100_val|Gen.Lit|no" \
  "rests on large_uint_u64_100_val._native.native_decide.ax_1_1"

# Lean review r1 LOW-1: the Groth16 soundness axiom declared in a proof-source module named Sui.Groth16Natives.
run g16-shadow reject \
  "rests on Groth16.verify_groth16_proof_internal_sound (declared in Sui.Groth16Natives)"

# Review r1 MEDIUM: ir_name "-n" is shard `_n` (empty), not the decoy shard `_`.
run stem-n reject \
  "|FOUND|Pkg.Math_Proofs.t|Pkg.Math_Proofs._n|" \
  "EMPTY t"

stem_eq() {
  local name=$1 input=$2 want=$3 got
  got=$("$here/check-footprints.sh" --shard-stem "$input")
  if [ "$got" = "$want" ]; then
    echo "PASS stem $name"
    pass=$((pass + 1))
  else
    echo "FAIL stem $name got [$got] want [$want]"
    fail=$((fail + 1))
  fi
}
stem_eq plain insert_pair_correct insert_pair_correct
stem_eq dash-n -n _n
stem_eq dash-e -e _e
stem_eq dash-nE -nE _nE
stem_eq newline $'foo\nbar' foo_bar
stem_eq audit-vector '9-bad/name' _9_bad_name
stem_eq empty '' _
stem_eq apostrophe "'foo" "_'foo"

echo "footprint tests: $pass passed, $fail failed"
[ "$fail" -eq 0 ]
