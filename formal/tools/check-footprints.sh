#!/bin/bash
# Prints the axiom footprint of every committed proof in a generated Lean project, with the module that declares
# each axiom, and fails on any axiom the trust ledger (formal/TRUST-LEDGER.md) does not count. `--audit-proofs`
# trusts every bundle axiom and every `native_decide` synthetic; names can be forged from a proof file, so every
# rule below is decided by the declaring module the environment reports.
#
# Each theorem obligation is resolved in its OWN shard environment, the way the audit resolves it
# (crates/sui-prover/src/lean/audit.rs, pin d4a6a9ed):
#   * withImportModules of exactly `<module>_Proofs.<shard stem>` (audit.rs:4074, one group per import);
#   * names built by Name.mkStr from dot-components with guillemets stripped (audit.rs:3922-3929, 4110-4117),
#     not String.toName (that turns a numeric component into Name.num and yields Name.anonymous when a
#     component is not an identifier, so it can see a different constant than the audit);
#   * require `<module>_Proofs.<lean_decl>` declared in that shard. The audit's bare-name fallback
#     (audit.rs:4118-4121) is refused: a `theorem _root_.<lean_decl>` in the shard is not the proof.
#   * then require the resolved constant's module Name and its printed module to be that shard, and its kind
#     to be theorem (audit.rs:3224-3246).
# A missing declaration, a declaration in any other module, a non-theorem, or an empty axiom footprint fails
# the script. An empty footprint is not success: the audit can still say "proven" for a theorem whose
# precomputed axiom list is empty while a different walk of the same proof sees a bundle axiom.
# Every constant declared in a proof-source module (the srcDir of SourceProofs) is checked as well.
# Before any `lake` call it refuses a project that could run its own code (build-time effect tokens, a lakefile
# outside the generator's shape, symlinks); see the gate below.
# usage: [FOOTPRINT_SHARE=<fork>/share/sui-lean] check-footprints.sh <spec-package>/output
#        check-footprints.sh --shard-stem <ir_name>
set -euo pipefail

# audit.rs:600-616 proof_shard_stem, character by character. printf, not echo:
# bash echo eats a leading -n / -e / -E, and a newline never reaches sed's s///.
shard_stem() {
  local input=$1 i char out="" first
  local -i n=${#input}
  for ((i = 0; i < n; i++)); do
    char=${input:i:1}
    case $char in
      [A-Za-z0-9_]|\' ) out+="$char" ;;
      *) out+="_" ;;
    esac
  done
  first=${out:0:1}
  if [ -z "$out" ] || ! [[ $first =~ ^[A-Za-z_]$ ]]; then
    out="_${out}"
  fi
  printf '%s' "$out"
}

if [ "${1:-}" = --shard-stem ]; then
  [ $# -eq 2 ]
  shard_stem "$2"
  printf '\n'
  exit 0
fi

out=${1:?generated project dir}
lib=$(grep -A3 '^lean_lib SourceProofs' "$out/lakefile.lean")
roots=$(echo "$lib" | grep '^ *roots :=' | grep -o '`[A-Za-z0-9_.]*' | tr -d '`' | sort -u)
[ -n "$roots" ] || { echo "footprint: no committed proofs in $out"; exit 1; }
src_rel=$(echo "$lib" | sed -n 's/^ *srcDir := "\(.*\)"$/\1/p')
out=$(cd "$out" && pwd)
src=$(cd "$out/${src_rel:?no SourceProofs srcDir}" && pwd)
proof_modules=$(cd "$src" && find . -name '*.lean' | sed -e 's|^\./||' -e 's|\.lean$||' -e 's|/|.|g' | sort -u)
name_re="^[A-Za-z_][A-Za-z0-9_'.]*$"

# No project code may run during `lake build` or `lake env`: a module's `#eval` started a process that rewrote the
# query (review r3 of an internal development branch, MEDIUM-1, fixture A-daemon), and a lakefile `target` runs with no token at all
# (fixture A-lakefile). Every file under the project and every srcDir, outside the top-level .lake, is refused on a
# plain token search (comments and strings included) unless it is byte-identical to the fork bundle file at
# $FOOTPRINT_SHARE/lemmas/<path> or $FOOTPRINT_SHARE/lemmas/natives/<path>. Symlinks are refused, not followed.
share=${FOOTPRINT_SHARE:-}
effect_re='#eval|#exit|#exec|\b(run_cmd|run_elab|run_meta|run_tac|initialize|builtin_initialize|init|builtin_init|extern'
effect_re+='|implemented_by|macro|macro_rules|elab|elab_rules|syntax|declare_syntax_cat|simproc|dsimproc|command_elab'
effect_re+='|term_elab|by_elab|tactic|meta|include_str|CoreM|MetaM|TermElabM|CommandElabM|TacticM|EIO|BaseIO)\b|\bunsafe|\bIO'
# The generator's lakefile shape (lean-pipeline::render); `require` only from the fork's vendor directory.
lakefile_re='import Lake|open Lake DSL|package [A-Za-z_][A-Za-z0-9_]* where|lean_lib [A-Za-z_][A-Za-z0-9_]* where'
lakefile_re+='|@\[default_target\]|  fixedToolchain := (true|false)|  leanOptions := #\[⟨`linter\.all, false⟩\]'
lakefile_re+='|  srcDir := "[^"]*"|  (roots|globs) := #\[[A-Za-z0-9_.`, ]*\]| *--.*|'
manifest_keys='version|packagesDir|packages|type|scope|name|manifestFile|inherited|dir|configFile|lakeDir|fixedToolchain'
refuse() { echo "footprint: refusing $1"; exit 1; }
vendor_dir() {
  local rest=${1#"$share/vendor/"}
  [ -n "$share" ] && [ "$rest" != "$1" ] && [[ $rest =~ ^[A-Za-z0-9_-]+$ ]]
}
check_lakefile() {
  local line
  while IFS= read -r line; do
    [[ $line =~ ^require\ [A-Za-z_][A-Za-z0-9_]*\ from\ \"([^\"]*)\"$ ]] && vendor_dir "${BASH_REMATCH[1]}" && continue
    refuse "$1: lakefile line outside the generator's shape: $line"
  done < <(grep -vxE "$lakefile_re" "$1" || true)
}
check_manifest() {
  local kv key value
  ! grep -q '\\' "$1" || refuse "$1: a backslash in lake-manifest.json"
  while IFS= read -r kv; do
    key=$(echo "$kv" | sed 's/^"\([^"]*\)".*/\1/')
    value=$(echo "$kv" | sed -n 's/^"[^"]*" *: *"\(.*\)"$/\1/p')
    [[ $key =~ ^($manifest_keys)$ ]] || refuse "$1: lake-manifest.json key \"$key\""
    case $key in
      type) [ "$value" = path ] ;;
      dir) vendor_dir "$value" ;;
      packagesDir) [ "$value" = .lake/packages ] ;;
      lakeDir) [ "$value" = .lake ] ;;
      manifestFile) [ "$value" = lake-manifest.json ] ;;
      configFile) [ "$value" = lakefile.toml ] || [ "$value" = lakefile.lean ] ;;
    esac || refuse "$1: lake-manifest.json $key \"$value\""
  done < <(grep -oE '"[^"]*" *: *("[^"]*")?' "$1")
}
bundle_file() {
  local rel=${1#"$out/"}
  [ -n "$share" ] && [ "$rel" != "$1" ] &&
    { cmp -s "$1" "$share/lemmas/$rel" || cmp -s "$1" "$share/lemmas/natives/$rel"; }
}
scan_roots=("$out")
while IFS= read -r dir; do
  case $dir in /*) ;; *) dir="$out/$dir" ;; esac
  scan_roots+=("$(cd "$dir" && pwd)") || refuse "srcDir $dir"
done < <(sed -n 's/^ *srcDir := "\(.*\)"$/\1/p' "$out/lakefile.lean")
for root in "${scan_roots[@]}"; do
  link=$(find "$root" -path "$out/.lake" -prune -o -type l -print -quit)
  [ -z "$link" ] || refuse "symlink $link (symlinks are not followed)"
  while IFS= read -r -d '' f; do
    case ${f##*/} in
      lakefile.toml) refuse "$f: lakefile.toml" ;;
      lakefile.lean) check_lakefile "$f" ;;
    esac
    [ "$f" != "$out/lake-manifest.json" ] || check_manifest "$f"
    hit=$(grep -noE -m1 "$effect_re" "$f" | head -n1 || true)
    [ -z "$hit" ] || bundle_file "$f" || refuse "$f:${hit%%:*}: build-time effect token '${hit#*:}'"
  done < <(find "$root" -path "$out/.lake" -prune -o -type f -print0)
done

# One row per theorem obligation in obligations.toml (the audit's roster): label|shard|decl|namespace.
obligations=$(awk -F' = ' '
  { gsub(/"/, "", $2) }
  /^\[\[/ { if (kind == "theorem") print module "|" ir "|" decl; kind = module = ir = decl = "" }
  $1 == "kind" { kind = $2 } $1 == "module" { module = $2 } $1 == "ir_name" { ir = $2 } $1 == "lean_decl" { decl = $2 }
  END { if (kind == "theorem") print module "|" ir "|" decl }' "$out/obligations.toml")
[ -n "$obligations" ] || { echo "footprint: no theorem obligations in $out/obligations.toml"; exit 1; }
rows=""
while IFS='|' read -r module ir decl; do
  for n in "$module" "$decl"; do [[ $n =~ $name_re ]] || { echo "footprint: unsupported Lean name '$n'"; exit 1; }; done
  ns="${module}_Proofs"
  imp="${ns}.$(shard_stem "$ir")"
  rows+="$decl|$imp|$decl|$ns"$'\n'
done <<< "$obligations"
rows=$(echo "$rows" | sed '/^$/d')

# Shards the audit would load, plus every proof-source module, each in its own environment.
mods=$(printf '%s\n' "$proof_modules" "$(echo "$rows" | cut -d'|' -f2)" | sed '/^$/d' | sort -u)

# Every Lean source of the project outside .lake, hashed before `lake build` and again after the query. The gate
# above leaves no fixture that rewrites a source (nd-eval-rewrites-self is now refused by its `#eval`); this is the
# second line if Lean or Lake ever runs project code without one of those tokens.
source_hashes() {
  (cd "$out" && find . -path ./.lake -prune -o -type f -name '*.lean' -print |
    LC_ALL=C sort | while IFS= read -r f; do sha256sum "$f"; done)
}
hashes_before=$(source_hashes)

# A clean-room audit builds in an isolated copy, so the project's own build may lack the proof modules.
(cd "$out" && lake build SourceProofs > /dev/null) || { echo "footprint: lake build SourceProofs failed in $out"; exit 1; }

nonce=$(od -An -N8 -tx1 /dev/urandom | tr -d ' \n')
query_dir=$(mktemp -d)
trap 'rm -rf "$query_dir"' EXIT
query="$query_dir/footprint.lean"
{
  cat <<'LEAN'
import Lean
open Lean

def strip (c : String) : String :=
  let c := if c.startsWith "«" then (c.drop 1).copy else c
  if c.endsWith "»" then (c.dropEnd 1).copy else c

def comps (s : String) : List String :=
  (s.splitOn ".").map strip

def mk (cs : List String) : Name :=
  cs.foldl (init := Name.anonymous) Name.mkStr

/-- `large_uint_u<bits>_<decimal>_val` → the decimal the generator's `_val` fact decides. -/
def largeUintDecimal? (comp : String) : Option Nat :=
  if !(comp.startsWith "large_uint_u") || !(comp.endsWith "_val") then none
  else
    let rest := ((comp.drop 12).dropEnd 4).copy
    match rest.splitOn "_" with
    | [bits, dec] =>
      if bits.all Char.isDigit && !bits.isEmpty && dec.all Char.isDigit && !dec.isEmpty then
        dec.toNat?
      else none
    | _ => none

def aliasOfBase (base : Name) : Option (Name × Nat) :=
  match base with
  | .str p comp =>
    match largeUintDecimal? comp with
    | some dec =>
      let aliasComp := (comp.dropEnd 4).copy
      some (.str p aliasComp, dec)
    | none => none
  | _ => none

def exprHasConst (e : Expr) (n : Name) : Bool :=
  match e with
  | .const c _ => c == n
  | .app f a => exprHasConst f n || exprHasConst a n
  | _ => false

def exprNat? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal k) => some k
  | _ =>
    if e.isAppOfArity ``OfNat.ofNat 3 then
      match e.getAppArgs[1]! with
      | .lit (.natVal k) => some k
      | _ => none
    else none

/-- `@Eq Bool (Decidable.decide p) Bool.true` → `p`. `false = true` is `@Eq Bool Bool.false Bool.true`. -/
def decidedProp? (axType : Expr) : Option Expr :=
  if !(axType.isAppOfArity ``Eq 3) then none
  else
    let args := axType.getAppArgs
    if !(args[0]!.isConstOf ``Bool) || !(args[2]!.isConstOf ``Bool.true) then none
    else
      let e := args[1]!
      if !(e.isAppOf ``Decidable.decide) || e.getAppArgs.size < 1 then none
      else some e.getAppArgs[0]!

def literalValue? (env : Environment) (n : Name) : Option Expr :=
  match env.find? n with
  | some (.opaqueInfo v) => if v.levelParams.isEmpty then some v.value else none
  | some (.defnInfo v) => if v.levelParams.isEmpty then some v.value else none
  | _ => none

/- The generator emits `opaque <alias> : BoundedNat (2^<bits>) := <decimal>` and
   `theorem <alias>_val : <alias>.val = <decimal> := by native_decide`. Lean's `nativeEqTrue` then adds the axiom
   `@Eq Bool (Decidable.decide (<alias>.val = <decimal>)) Bool.true`. A hand-written axiom can have that exact
   type, so the decided statement itself must be true: the alias's own value is the literal <decimal>, and the
   kernel reduces `<alias>.val` with the alias replaced by that value to <decimal>. `<alias>_val` must be a
   theorem of exactly the decided type whose proof uses this axiom. -/
def isGeneratorLiteralSynthetic (env : Environment) (ax : Name) (axType : Expr) (base : Name) : Bool :=
  match aliasOfBase base, decidedProp? axType with
  | some (aliasName, dec), some p =>
    if !(p.isAppOfArity ``Eq 3) || !(p.getAppArgs[0]!.isConstOf ``Nat) then false
    else
      let lhs := p.getAppArgs[1]!
      let rhs := p.getAppArgs[2]!
      let baseProvesIt := match env.find? base with
        | some (.thmInfo t) => t.type == p && t.value.getUsedConstants.contains ax
        | _ => false
      match literalValue? env aliasName with
      | none => false
      | some value =>
        let substituted := lhs.replace fun e => if e.isConstOf aliasName then some value else none
        let reducesToDecimal := match Kernel.isDefEq env {} substituted rhs with
          | .ok b => b
          | .error _ => false
        exprHasConst lhs aliasName && exprNat? rhs == some dec && exprNat? value == some dec &&
          baseProvesIt && reducesToDecimal
  | _, _ => false

/-- `<line>|<column>|<end line>|<end column>` of a declaration's source range as the environment records it. -/
def rangeOf (n : Name) : CoreM String := do
  match ← findDeclarationRanges? n with
  | some r => pure s!"{r.range.pos.line}|{r.range.pos.column}|{r.range.endPos.line}|{r.range.endPos.column}"
  | none => pure "-|-|-|-"

/-- The source ranges of `<alias>_val` and of `<alias>`, for the shell's line comparison. -/
def rangeReport (base : Name) : CoreM String := do
  let aliasRange ← match aliasOfBase base with
    | some (aliasName, _) => rangeOf aliasName
    | none => pure "-|-|-|-"
  pure s!"{base}|{← rangeOf base}|{aliasRange}"
LEAN
  echo "def groups : List (String × List (String × String × String)) := ["
  # One withImportModules per shard. Obligations for that shard are the inner list
  # (label, lean_decl, `<module>_Proofs`), matching audit.rs namespaceComps.
  echo "$mods" | while IFS= read -r imp; do
    obs=$(echo "$rows" | awk -F'|' -v i="$imp" '$2 == i { print $1 "|" $3 "|" $4 }')
    printf '  ("%s", [' "$imp"
    if [ -n "$obs" ]; then
      echo "$obs" | while IFS='|' read -r label decl ns; do
        printf '("%s", "%s", "%s"), ' "$label" "$decl" "$ns"
      done
    fi
    echo "]),"
  done
  echo "]"
  cat <<LEAN
unsafe def go : IO Unit := do
  for (imp, obs) in groups do
    let moduleName := mk (comps imp)
    let _ ← withImportModules #[{ module := moduleName }] {} fun env => do
      let declaredHere (nm : Name) : Bool :=
        match env.getModuleIdxFor? nm with
        | some idx => env.allImportedModuleNames[idx.toNat]! == moduleName
        | none => false
      let modStr (nm : Name) : String :=
        match env.getModuleIdxFor? nm with
        | some idx => toString (env.allImportedModuleNames[idx.toNat]!)
        | none => "-"
      let _ ← Core.CoreM.toIO (ctx := { fileName := "", fileMap := default, options := {} }) (s := { env }) do
        for (label, decl, ns) in obs do
          -- Stricter than audit.rs:4118-4121: the qualified name must be the one in this shard.
          -- A bare _root_ declaration is reported BARE and is not the proof.
          let bare := mk (comps decl)
          let declarationNamespace := mk (comps ns)
          let qualified := (comps decl).foldl (init := declarationNamespace) Name.mkStr
          let kindOf (n : Name) : String := match env.find? n with
            | some (.defnInfo value) => if value.hints.isAbbrev then "abbrev" else "def"
            | some (.opaqueInfo _) => "opaque"
            | some (.thmInfo _) => "theorem"
            | some (.axiomInfo _) => "axiom"
            | some _ => "other"
            | none => "-"
          let qualifiedHere := (env.find? qualified).isSome && declaredHere qualified && modStr qualified == imp
          if !qualifiedHere then
            if (env.find? bare).isSome && declaredHere bare && modStr bare == imp then
              IO.println s!"$nonce|OB|{label}|{imp}|BARE|{bare}|{modStr bare}|{kindOf bare}|{qualified}|{bare}"
            else if (env.find? qualified).isNone && (env.find? bare).isNone then
              IO.println s!"$nonce|OB|{label}|{imp}|MISSING|{bare}|-|-|{qualified}|{bare}"
            else
              let n := if (env.find? qualified).isSome then qualified else bare
              IO.println s!"$nonce|OB|{label}|{imp}|WRONGMOD|{n}|{modStr n}|{kindOf n}|{qualified}|{bare}"
          else
            let n := qualified
            let kind := kindOf n
            IO.println s!"$nonce|OB|{label}|{imp}|FOUND|{n}|{modStr n}|{kind}|{qualified}|{bare}"
            let axs ← collectAxioms n
            if axs.isEmpty then
              IO.println s!"$nonce|EMPTY|{label}|{n}"
            for a in axs do
              let base := a.getPrefix.getPrefix.getPrefix
              let syn := match env.find? a with
                | some info => if isGeneratorLiteralSynthetic env a info.type base then "lit" else "no"
                | none => "no"
              IO.println s!"$nonce|AX|ob:{label}|{a}|{modStr a}|{base}|{modStr base}|{syn}"
              if syn == "lit" then IO.println s!"$nonce|RANGE|{← rangeReport base}"
        for i in [0:env.allImportedModuleNames.size] do
          let m := env.allImportedModuleNames[i]!
          if m == moduleName then
            let consts := env.header.moduleData[i]!.constNames
            IO.println s!"$nonce|MOD|{m}|{consts.size}"
            for c in consts do
              for a in (← collectAxioms c) do
                let base := a.getPrefix.getPrefix.getPrefix
                let syn := match env.find? a with
                  | some info => if isGeneratorLiteralSynthetic env a info.type base then "lit" else "no"
                  | none => "no"
                IO.println s!"$nonce|AX|{m}|{a}|{modStr a}|{base}|{modStr base}|{syn}"
                if syn == "lit" then IO.println s!"$nonce|RANGE|{← rangeReport base}"
        pure ()
      pure ()
  IO.println "$nonce|END"

run_cmd go
LEAN
} > "$query"
raw=$(cd "$out" && lake env lean "$query") || { echo "$raw"; echo "footprint: the query failed"; exit 1; }
report=$(echo "$raw" | grep "^$nonce|" | cut -d'|' -f2- || true)
echo "$report"
[ "$(source_hashes)" = "$hashes_before" ] || {
  echo "footprint: a Lean source in $out changed during lake build or the query"; exit 1; }

proof_module() { echo "$proof_modules" | grep -qx "$1"; }
# A generated Move module lives at <output>/<dotted/path>.lean (the renderer's default srcDir),
# not under the proof srcDir and not in the lemma bundle or the Lean/vendor roots.
# A side lake lib whose sources sit elsewhere (Lib/Helper.lean for module Helper) is not one.
generated_module() {
  local mod=$1 root file file_dir src_dir
  proof_module "$mod" && return 1
  root=${mod%%.*}
  case "$root" in
    Prelude|Sui|MoveStdlib|Prover|Generated|Init|Lean|Batteries|Aesop|Auto|Std|Lake) return 1 ;;
  esac
  file="$out/${mod//./\/}.lean"
  [ -f "$file" ] || return 1
  file_dir=$(cd "$(dirname "$file")" && pwd)
  src_dir=$(cd "$src" && pwd)
  case "$file_dir/" in
    "$src_dir"/*|"$src_dir/") return 1 ;;
  esac
  return 0
}
# emit_opaque_const_aliases (crates/lean-pipeline/src/render/mod.rs:5286-5307, patched fork tree) writes one line
# `opaque <alias> : BoundedNat (2^<bits>) := <decimal>`, then `@[move_effect]` or `@[move_wide_val]`, then
# `theorem <alias>_val : <alias>.val = <decimal> := by` and `  native_decide`. The lines compared are exactly the
# source ranges the environment records for `<alias>` and `<alias>_val` (RANGE), so text elsewhere in the file
# (a comment, a string, another namespace) is never read. The attribute line is optional here because the
# fixtures cannot import the attribute. Ranges are environment data a module could write itself
# (`addDeclarationRanges` from a `run_cmd`, which the token gate now refuses), so this is a shape check only;
# soundness rests on checks (2)-(4) in TRUST-LEDGER.md plus the assumption that Lean and Lake run no project code
# without one of the refused tokens.
# The module may not contain the token `axiom` anywhere, comments included.
generator_literal_source() {
  local file=$1 base=$2
  local comp bits dec alias range
  local tl tc el ec al ac ael aec
  comp=${base##*.}
  [[ $comp =~ ^large_uint_u([0-9]+)_([0-9]+)_val$ ]] || return 1
  bits=${BASH_REMATCH[1]}
  dec=${BASH_REMATCH[2]}
  alias=${comp%_val}
  grep -q -w axiom "$file" && return 1
  range=$(echo "$report" | awk -F'|' -v b="$base" '$1 == "RANGE" && $2 == b { print; exit }')
  IFS='|' read -r _ _ tl tc el ec al ac ael aec <<< "$range"
  for n in "$tl" "$tc" "$el" "$ec" "$al" "$ac" "$ael" "$aec"; do [[ $n =~ ^[0-9]+$ ]] || return 1; done
  local opaque_line="opaque ${alias} : BoundedNat (2^${bits}) := ${dec}"
  [ "$al" -eq "$ael" ] && [ "$ac" -eq 0 ] && [ "$aec" -eq "${#opaque_line}" ] || return 1
  [ "$(sed -n "${al}p" "$file")" = "$opaque_line" ] || return 1
  [ "$tc" -eq 0 ] && [ "$ec" -eq 15 ] || return 1
  if [ "$el" -eq $((tl + 2)) ]; then
    case "$(sed -n "${tl}p" "$file")" in
      "@[move_effect]" | "@[move_wide_val]") ;;
      *) return 1 ;;
    esac
  elif [ "$el" -ne $((tl + 1)) ]; then
    return 1
  fi
  [ "$(sed -n "$((el - 1))p" "$file")" = "theorem ${alias}_val : ${alias}.val = ${dec} := by" ] || return 1
  [ "$(sed -n "${el}p" "$file")" = "  native_decide" ] || return 1
  return 0
}
lines() { echo "$report" | awk -F'|' -v a="$1" -v b="$2" -v c="${3:-}" '$1 == a && $2 == b && (c == "" || $3 == c)' ; }
bad=0
[ "$(echo "$report" | tail -n1)" = END ] || { echo "footprint: the query printed no END line"; bad=1; }
while IFS='|' read -r label imp _ _; do
  resolved=$(lines OB "$label" "$imp")
  nlines=$(echo "$resolved" | sed '/^$/d' | wc -l | tr -d ' ')
  status=$(echo "$resolved" | head -n1 | cut -d'|' -f4)
  name=$(echo "$resolved" | head -n1 | cut -d'|' -f5)
  mod=$(echo "$resolved" | head -n1 | cut -d'|' -f6)
  kind=$(echo "$resolved" | head -n1 | cut -d'|' -f7)
  qualified=$(echo "$resolved" | head -n1 | cut -d'|' -f8)
  bare=$(echo "$resolved" | head -n1 | cut -d'|' -f9)
  if [ "$status" = BARE ]; then
    echo "footprint: REJECT $label: only a bare declaration resolved ($name in ${mod:-$imp}); required $qualified declared in $imp (stricter than audit.rs:4118-4121)"
    bad=1
    continue
  fi
  if [ "$nlines" != 1 ] || [ "$status" != FOUND ] || [ "$mod" != "$imp" ] || [ "$kind" != theorem ]; then
    echo "footprint: REJECT $label: lookup status=${status:-absent} name=${name:-} module=${mod:-} kind=${kind:-} (required one qualified theorem $qualified declared in $imp; bare=$bare)"
    bad=1
    continue
  fi
  if echo "$report" | awk -F'|' -v l="$label" '$1 == "EMPTY" && $2 == l { found = 1 } END { exit !found }'; then
    echo "footprint: EMPTY $label: $name has an empty axiom footprint"
    bad=1
  fi
  echo "$roots" | grep -qx "$imp" || { echo "footprint: MISSING $label: $imp is not a committed proof root"; bad=1; }
done <<< "$rows"
while IFS='|' read -r tag label name; do
  [ "$tag" = EMPTY ] || continue
  echo "$rows" | awk -F'|' -v l="$label" '$1 == l { found = 1 } END { exit !found }' || {
    echo "footprint: EMPTY $label: $name has an empty axiom footprint"; bad=1; }
done <<< "$report"
for root in $roots; do
  [ -n "$(lines MOD "$root")" ] || { echo "footprint: proof module $root was not swept"; bad=1; }
done
while IFS='|' read -r tag root ax ax_mod base base_mod syn; do
  [ "$tag" = AX ] || continue
  case "$ax" in
    propext | Classical.choice | Quot.sound)
      [[ $ax_mod == Init.* ]] && continue ;;
    Groth16.verify_groth16_proof_internal_sound)
      # The bundle module, not a proof-source file of the same name.
      [ "$ax_mod" = Sui.Groth16Natives ] && ! proof_module "$ax_mod" && continue ;;
    *._native.native_decide.ax_*)
      # A real generator synthetic, and nothing else. See TRUST-LEDGER.md.
      # `syn=lit` means the Environment type is `@Eq Bool (Decidable.decide (<alias>.val = <decimal>)) Bool.true`
      # for the decimal in `large_uint_u<bits>_<decimal>_val`. `false = true` is not that.
      if [[ ${base##*.} =~ ^large_uint_u[0-9]+_[0-9]+_val$ && $ax =~ \._native\.native_decide\.ax_[0-9]+_[0-9]+$ ]] &&
        [ "$syn" = lit ] && [ "$base_mod" = "$ax_mod" ] && generated_module "$ax_mod" &&
        generator_literal_source "$out/${ax_mod//./\/}.lean" "$base"; then
        continue
      fi ;;
  esac
  echo "footprint: $root rests on $ax (declared in $ax_mod), which the trust ledger does not count"
  bad=1
done <<< "$report"
[ "$bad" -eq 0 ] || exit 1
echo "footprint: $(echo "$rows" | wc -l) proofs, $(echo "$proof_modules" | wc -l) proof modules, every axiom counted by the ledger"
