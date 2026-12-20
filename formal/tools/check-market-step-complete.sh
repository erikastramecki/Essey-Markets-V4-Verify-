#!/bin/bash
# Fails when the market parameter invariant stops covering every way outside code can change a market. Two sets
# must match:
#   * every non-test `public`, `public(package)` or `entry` function of market.move with a `&mut Market<` parameter;
#   * the constructors of `inductive MStep` in ParamsFacts.lean.
# A non-test public function whose parameters name `Market<` and whose return type holds `&mut` is refused outright.
# The parsing is that of check-step-complete.sh.
# usage: check-market-step-complete.sh [market.move ParamsFacts.lean]   (defaults: this repo's files)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
market=${1:-$here/../../move/v3/market/sources/market.move}
lean=${2:-$here/../specs/price_specs/lean/Proofs/ParamsFacts.lean}
for f in "$market" "$lean"; do [ -f "$f" ] || { echo "market-step-complete: missing $f"; exit 2; }; done
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

perl -0777 -e '
  my $s = <>;
  $s =~ s{/\*.*?\*/}{ }gs;
  $s =~ s{//[^\n]*}{}g;
  my $bad = 0;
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
    my $rest = substr($s, $j + 1);
    my ($ret) = $rest =~ /^([^{;]*)/;
    next if $attrs =~ /\btest_only\b/;
    next if $vis eq "";
    if ($params =~ /\bMarket\s*</ && $ret =~ /&\s*mut\b/) {
      print STDERR "market-step-complete: $name returns a mutable reference into a market:$ret\n";
      $bad = 1;
    }
    print "$name\n" if $params =~ /&\s*mut\s+Market\s*</;
  }
  exit $bad;
' "$market" | sort > "$work/move" || { echo "market-step-complete: FAIL"; exit 1; }

awk '
  /^inductive MStep[ :]/ { n++; on = 1; next }
  on && /^[^ \t]/ { on = 0 }
  on && /^[ \t]*\|[ \t]*[A-Za-z_]/ { sub(/^[ \t]*\|[ \t]*/, ""); sub(/[^A-Za-z0-9_].*/, ""); print }
  END { if (n != 1) { print "market-step-complete: want one inductive MStep, found " n+0 > "/dev/stderr"; exit 1 } }
' "$lean" | sort > "$work/step"

failed=0
for set in move step; do
  [ -s "$work/$set" ] || { echo "market-step-complete: no $set names parsed"; failed=1; }
  dups=$(uniq -d "$work/$set")
  [ -z "$dups" ] || { echo "market-step-complete: $set names repeated: $dups"; failed=1; }
done
if ! diff -u --label "market.move &mut Market functions" --label "MStep constructors ($lean)" \
  "$work/move" "$work/step" > "$work/diff"; then
  echo "market-step-complete: MStep constructors differ from market.move (- missing, + extra)"
  tail -n +4 "$work/diff"
  failed=1
fi
[ "$failed" -eq 0 ] || exit 1
echo "market-step-complete: $(wc -l < "$work/move") functions and constructors match"
