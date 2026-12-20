#!/bin/bash
# Fails when the fee-config invariant (`Inv` in FeeCfg.lean: version at least 1, at least 2 once a previous commit
# exists) stops covering every way a FeeConfig can come to be or change. FeeConfig's fields are private to
# fee_config.move, so only its own functions count:
#   * every non-test function with a `&mut FeeConfig` parameter must have a `<name>_keeps_inv` theorem in FeeCfg.lean,
#     and every such theorem must name one of them;
#   * the only non-test function that builds a FeeConfig is `create`, whose start state is read from the source;
#   * no non-test function may return `&mut` or a `FeeConfig` by value.
# usage: check-feecfg-step-complete.sh [fee_config.move FeeCfg.lean]   (defaults: this repo's files)
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cfg=${1:-$here/../../move/v3/config/sources/fee_config.move}
lean=${2:-$here/../specs/loan_math_specs/lean/Proofs/FeeCfg.lean}
for f in "$cfg" "$lean"; do [ -f "$f" ] || { echo "feecfg-step-complete: missing $f"; exit 2; }; done
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# Comments are removed first. Each `fun` is read with its attributes, whole parameter list, return type and body.
perl -0777 -e '
  my $s = <>;
  $s =~ s{/\*.*?\*/}{ }gs;
  $s =~ s{//[^\n]*}{}g;
  my $bad = 0;
  sub close_of { my ($i, $o, $c) = @_; my $d = 0;
    for (; $i < length($s); $i++) { my $x = substr($s, $i, 1); $d++ if $x eq $o; $d-- if $x eq $c; return $i if $d == 0 && $x eq $c; }
    return -1; }
  while ($s =~ /((?:#\[[^\]]*\]\s*)*)\b(?:public(?:\s*\(\s*\w+\s*\))?\s+)?(?:entry\s+)?fun\s+(\w+)\b/g) {
    my ($attrs, $name) = ($1, $2);
    my $i = index($s, "(", pos($s));
    my $j = close_of($i, "(", ")");
    my $b = index($s, "{", $j);
    my $e = close_of($b, "{", "}");
    my ($params, $ret, $body) = (substr($s, $i, $j - $i + 1), substr($s, $j + 1, $b - $j - 1), substr($s, $b, $e - $b + 1));
    next if $attrs =~ /\btest_only\b/;
    if ($ret =~ /&\s*mut\b|\bFeeConfig\b/) { print STDERR "feecfg-step-complete: $name returns$ret\n"; $bad = 1; }
    print "step $name\n" if $params =~ /&\s*mut\s+FeeConfig\b/;
    print "make $name\n" if $body =~ /\bFeeConfig\s*(?:<[^>{}]*>)?\s*\{/;
  }
  exit $bad;
' "$cfg" > "$work/funs" || { echo "feecfg-step-complete: FAIL"; exit 1; }
sed -n 's/^step //p' "$work/funs" | sort > "$work/move"
sed -n 's/^make //p' "$work/funs" | sort > "$work/make"
sed -n 's/^theorem \([A-Za-z0-9_]*\)_keeps_inv\b.*/\1/p' "$lean" | sort > "$work/lean"

failed=0
[ -s "$work/move" ] || { echo "feecfg-step-complete: no &mut FeeConfig function parsed"; failed=1; }
[ "$(cat "$work/make")" = create ] ||
  { echo "feecfg-step-complete: FeeConfig is built by: $(tr '\n' ' ' < "$work/make")(want create alone)"; failed=1; }
if ! diff -u --label "fee_config.move &mut FeeConfig functions" --label "*_keeps_inv theorems ($lean)" \
  "$work/move" "$work/lean" > "$work/diff"; then
  echo "feecfg-step-complete: theorems differ from fee_config.move (- missing, + extra)"
  tail -n +4 "$work/diff"
  failed=1
fi
[ "$failed" -eq 0 ] || exit 1
echo "feecfg-step-complete: $(wc -l < "$work/move") function(s) with a keeps_inv theorem, built by create alone"
