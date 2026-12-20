#!/bin/bash
# One Picus run on one .r1cs (P4.2.2). The wall cap is held on the container (`docker wait` under `timeout`, then
# `docker kill`), and the container's cgroup memory.peak is sampled every second while it runs (growth in the last second before exit is not seen).
# Writes <out>/<name>.<mode>[.<solver>.<ms>].log (Picus text log) and the matching .json verdict record.
# usage: run-picus.sh <r1cs> <name> <default|strong> <wall cap s> <memory, e.g. 8g> <out dir> [solver] [timeout ms]
set -uo pipefail
R1CS=$(readlink -f "$1"); NAME=$2; MODE=$3; CAP=$4; MEM=$5; OUT=$(readlink -f "$6")
SOLVER=${7:-cvc5}; TMS=${8:-5000}
IMAGE=veridise/picus:v1.0.3
DIGEST=sha256:06a96b4a70e707730226d639af85913e199fb6ceca1736a7bac462dd4bd703a1
[ "$(docker image inspect --format '{{.Id}}' $IMAGE)" = "$DIGEST" ] || { echo "picus image is not $DIGEST"; exit 2; }
case $MODE in default) FLAG=;; strong) FLAG=--strong;; *) echo "mode?"; exit 2;; esac
TAG=$NAME.$MODE; [ "$SOLVER.$TMS" = cvc5.5000 ] || TAG=$TAG.$SOLVER.$TMS
LOG=$OUT/$TAG.log; CNT=p5-$(echo "$TAG" | tr -c 'a-zA-Z0-9_.\n' -)
mkdir -p "$OUT"
docker rm -f "$CNT" > /dev/null 2>&1
START=$(date -u +%FT%TZ); T0=$(date +%s)
ID=$(docker run -d --name "$CNT" --memory="$MEM" -v "$(dirname "$R1CS")":/in:ro $IMAGE bash -c \
  "cd /Picus && ./run-picus --solver $SOLVER --timeout $TMS $FLAG /in/$(basename "$R1CS")")
PEAK=0
# Picus keeps every per-query .smt2 file until the run ends: whole circuits wrote 5-21 GB an hour. Every 300 s the
# sampler deletes query files older than 10 minutes (a query is capped at the solver timeout, 60 s at most here).
( n=0; while docker inspect -f '{{.State.Running}}' "$ID" 2> /dev/null | grep -q true; do
    p=$(cat /sys/fs/cgroup/system.slice/docker-$ID.scope/memory.peak 2> /dev/null) && echo "$p" > "$OUT/.$TAG.peak"
    n=$(( n + 1 )); [ $(( n % 300 )) -eq 0 ] \
      && docker exec "$ID" sh -c 'find /var/tmp -maxdepth 2 -name "*.smt2" -mmin +10 -delete' 2> /dev/null
    sleep 1
  done ) &
SAMPLER=$!
RC=$(timeout "$CAP" docker wait "$ID") || { docker kill "$ID" > /dev/null 2>&1; RC=timeout; }
wait $SAMPLER
WALL=$(( $(date +%s) - T0 )); END=$(date -u +%FT%TZ)
docker logs "$ID" > "$LOG" 2>&1
OOM=$(docker inspect -f '{{.State.OOMKilled}}' "$ID")
docker rm -f "$ID" > /dev/null 2>&1
[ -f "$OUT/.$TAG.peak" ] && PEAK=$(cat "$OUT/.$TAG.peak") && rm -f "$OUT/.$TAG.peak"
if [ "$RC" = timeout ]; then RES=timeout
elif [ "$OOM" = true ]; then RES=oom
elif grep -q 'The circuit is properly constrained' "$LOG"; then RES=safe
elif grep -q 'The circuit is underconstrained' "$LOG"; then RES=unsafe
elif grep -q 'Cannot determine whether the circuit is properly constrained' "$LOG"; then RES=unknown
else RES=error; fi
echo "exit=$RC wall=${WALL}s peak_bytes=$PEAK oom=$OOM start=$START end=$END" >> "$LOG"
python3 - "$OUT/$TAG.json" << EOF
import json, sys
json.dump({"circuit": "$NAME", "r1cs": "$(basename "$R1CS")", "r1cs_sha256": "$(sha256sum "$R1CS" | cut -d' ' -f1)",
  "picus_image_digest": "$DIGEST", "solver": "$SOLVER", "timeout_ms": $TMS, "mode": "$MODE", "result": "$RES",
  "wall_cap_s": $CAP, "wall_s": $WALL, "peak_mb": round($PEAK / 1048576), "memory_limit": "$MEM", "exit": "$RC",
  "start": "$START", "end": "$END", "host": "$(hostname)"}, open(sys.argv[1], "w"), indent=1)
EOF
printf '%s\t%s\t%s\t%ss\t%sMB\n' "$NAME" "$MODE" "$RES" "$WALL" "$(( PEAK / 1048576 ))"
