#!/bin/bash
# Fails when the capacity proof stops naming every way a call can insert notes. Two sets must match:
#   * every non-test `public`, `public(package)` or `entry` function of pool.move with a `&mut Pool<` parameter whose
#     body calls `insert_leaves`, directly or through other functions of pool.move;
#   * the constructors of `inductive Inserts` in PoolInv.lean.
# usage: check-inserts-complete.sh [pool.move PoolInv.lean]   (defaults: this repo's files)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
pool=${1:-$here/../../move/v4/pool/sources/pool.move}
lean=${2:-$here/../specs/pool_specs/lean/Proofs/PoolInv.lean}
for f in "$pool" "$lean"; do [ -f "$f" ] || { echo "inserts-complete: missing $f"; exit 2; }; done
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# Comments are removed first. Each `fun` is read with its attributes, its parameter list, and its body up to the
# matching brace; a call is any `name(` or `name<...>(` of a function declared in pool.move.
perl -0777 -e '
  my $s = <>;
  $s =~ s{/\*.*?\*/}{ }gs;
  $s =~ s{//[^\n]*}{}g;
  my (%body, %entry);
  while ($s =~ /((?:#\[[^\]]*\]\s*)*)\b((?:public(?:\s*\(\s*\w+\s*\))?\s+)?(?:entry\s+)?(?:macro\s+)?)fun\s+(\w+)\b/g) {
    my ($attrs, $vis, $name) = ($1, $2, $3);
    my $i = pos($s);
    $i++ while $i < length($s) && substr($s, $i, 1) ne "(";
    my ($depth, $j) = (0, $i);
    for (; $j < length($s); $j++) {
      my $c = substr($s, $j, 1);
      $depth++ if $c eq "(";
      $depth-- if $c eq ")";
      last if $depth == 0;
    }
    my $params = substr($s, $i, $j - $i + 1);
    my $k = $j;
    $k++ while $k < length($s) && substr($s, $k, 1) ne "{" && substr($s, $k, 1) ne ";";
    my $body = "";
    if (substr($s, $k, 1) eq "{") {
      my ($d, $m) = (0, $k);
      for (; $m < length($s); $m++) {
        my $c = substr($s, $m, 1);
        $d++ if $c eq "{";
        $d-- if $c eq "}";
        last if $d == 0;
      }
      $body = substr($s, $k, $m - $k + 1);
    }
    next if $attrs =~ /\btest_only\b/;
    $body{$name} = $body;
    $entry{$name} = 1 if $vis ne "" && $params =~ /&\s*mut\s+Pool\s*</;
  }
  my %reach = (insert_leaves => 1);
  my $grew = 1;
  while ($grew) {
    $grew = 0;
    for my $f (keys %body) {
      next if $reach{$f};
      for my $g (keys %reach) {
        if ($body{$f} =~ /(?<![\w:.])\Q$g\E\s*(?:<[^()]*>)?\s*\(/) { $reach{$f} = 1; $grew = 1; last }
      }
    }
  }
  print "$_\n" for grep { $entry{$_} && $reach{$_} } keys %entry;
' "$pool" | sort > "$work/move"

awk '
  /^inductive Inserts[ :]/ { n++; on = 1; next }
  on && /^[^ \t]/ { on = 0 }
  on && /^[ \t]*\|[ \t]*[A-Za-z_]/ { sub(/^[ \t]*\|[ \t]*/, ""); sub(/[^A-Za-z0-9_].*/, ""); print }
  END { if (n != 1) { print "inserts-complete: want one inductive Inserts, found " n+0 > "/dev/stderr"; exit 1 } }
' "$lean" | sort > "$work/lean"

failed=0
for set in move lean; do
  [ -s "$work/$set" ] || { echo "inserts-complete: no $set names parsed"; failed=1; }
  dups=$(uniq -d "$work/$set")
  [ -z "$dups" ] || { echo "inserts-complete: $set names repeated: $dups"; failed=1; }
done
if ! diff -u --label "pool.move &mut Pool functions reaching insert_leaves" --label "Inserts constructors ($lean)" \
  "$work/move" "$work/lean" > "$work/diff"; then
  echo "inserts-complete: Inserts constructors differ from pool.move (- missing, + extra)"
  tail -n +4 "$work/diff"
  failed=1
fi
[ "$failed" -eq 0 ] || exit 1
echo "inserts-complete: $(wc -l < "$work/move") inserting functions and constructors match"
