#!/usr/bin/env bash
# Builds the Essey fork of sui-prover: upstream d4a6a9ed plus patches/*.patch, in order.
# Usage: build-fork.sh <empty work dir> <lean bin dir (Lean 4.32.2)>
# Leaves <work>/bin/sui-prover-essey, a wrapper that runs the fork against its own bundle.
set -euo pipefail

REV=d4a6a9ede3f0334cccb265ce17034bf3e6a7f537
ARCHIVE_SHA256=3fb5a70769aee128cc407f22af508e7c8f0901f10309fd43751f7086dcd93e5c
HERE=$(cd "$(dirname "$0")" && pwd)
WORK=${1:?work dir}
LEAN_BIN=${2:?lean bin dir}

"$LEAN_BIN/lean" --version | grep -q 'version 4.32.2'
mkdir -p "$WORK"
git clone --quiet https://github.com/asymptotic-code/sui-prover.git "$WORK/src"
cd "$WORK/src"
git checkout --quiet "$REV"
test "$(git archive --format=tar "$REV" | sha256sum | cut -d' ' -f1)" = "$ARCHIVE_SHA256"
for patch in "$HERE"/patches/*.patch; do
  git apply --index "$patch"
done

export PATH="$LEAN_BIN:$PATH"
cargo build --release --locked -p sui-prover

DATA="$WORK/share/sui-lean"
mkdir -p "$DATA"
cp -R crates/lean-pipeline/lemmas vendor "$DATA/"
for package in batteries aesop lean-auto; do
  (cd "$DATA/vendor/$package" && lake build)
done
LD_LIBRARY_PATH="${FORK_LIB_PATH:-}" SUI_LEAN_LEMMAS_DIR="$DATA/lemmas" target/release/sui-prover --backend lean \
  --build-olean-seed "$DATA/olean-seed"

mkdir -p "$WORK/bin"
cat > "$WORK/bin/sui-prover-essey" <<EOF
#!/bin/sh
LD_LIBRARY_PATH="${FORK_LIB_PATH:-}" PATH="$LEAN_BIN:\$PATH" SUI_LEAN_LEMMAS_DIR="$DATA/lemmas" \\
  SUI_LEAN_OLEAN_SEED="$DATA/olean-seed" exec "$WORK/src/target/release/sui-prover" "\$@"
EOF
chmod 755 "$WORK/bin/sui-prover-essey"
sha256sum "$WORK/src/target/release/sui-prover"
