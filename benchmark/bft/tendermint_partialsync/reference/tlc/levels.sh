#!/bin/sh
# Not upstream. Distinct states TLC finds within each BFS depth 0..MAXDEPTH of
# MC_<name>.cfg, one worker, as `depth distinct violated`:
#   TLA2TOOLS=/path/to/tla2tools.jar TLAPS_LIB=/path/to/tlapm/stdlib ./levels.sh n1r1 12
# The source EXTENDS TLAPS, so TLC needs TLAPS.tla: TLAPS_LIB is the directory
# that holds it (tlapm's lib/tlapm/stdlib).
# Each run bounds the search with CONSTRAINT TLCGet("level") <= d; depth 0
# counts the initial states.
set -eu
name=$1; max=$2
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$here"/../TendermintPartialSync.tla "$here/MC_TendermintPartialSync.tla" "$work"/
d=0
while [ "$d" -le "$max" ]; do
  printf -- '---- MODULE L_%s ----\nEXTENDS MC_TendermintPartialSync, TLC\nLevelBound == TLCGet("level") <= %s\n====\n' "$name" "$d" > "$work/L_$name.tla"
  { echo 'CONSTRAINT LevelBound'; cat "$here/MC_$name.cfg"; } > "$work/L_$name.cfg"
  out=$(cd "$work" && java -XX:+UseParallelGC -DTLA-Library="$TLAPS_LIB" -cp "$TLA2TOOLS" tlc2.TLC -workers 1 -metadir "$work/states" \
        -config "L_$name.cfg" "L_$name.tla" 2>&1 || true)
  rm -rf "$work/states"
  n=$(printf '%s\n' "$out" | grep -oE '[0-9,]+ distinct states found' | tail -1 | tr -d , | cut -d' ' -f1)
  v=$(printf '%s\n' "$out" | grep -c 'is violated' || true)
  echo "$d $n $v"
  d=$((d + 1))
done
