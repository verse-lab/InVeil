#!/bin/sh
# Not upstream. Distinct states TLC finds within each BFS depth 0..MAXDEPTH of
# MC_<name>.cfg, two workers, as `depth distinct violated`:
#   TLA2TOOLS=/path/to/tla2tools.jar ./levels.sh n3t2v2 10
# Each run adds CONSTRAINT TLCGet("level") <= d to the cfg; depth 0 counts
# the initial states.
set -eu
name=$1; max=$2
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$here"/../MongoLoglessDynamicRaft.tla "$work"/
d=0
while [ "$d" -le "$max" ]; do
  printf -- '---- MODULE L_%s ----\nEXTENDS MongoLoglessDynamicRaft, TLC\nLevelBound == TLCGet("level") <= %s\n====\n' "$name" "$d" > "$work/L_$name.tla"
  { echo 'CONSTRAINT LevelBound'; cat "$here/MC_$name.cfg"; } > "$work/L_$name.cfg"
  out=$(cd "$work" && java -Xmx4g -XX:+UseParallelGC -cp "$TLA2TOOLS" tlc2.TLC -workers 2 -metadir "$work/states" \
        -config "L_$name.cfg" "L_$name.tla" 2>&1 || true)
  rm -rf "$work/states"
  n=$(printf '%s\n' "$out" | grep -oE '[0-9,]+ distinct states found' | tail -1 | tr -d , | cut -d' ' -f1)
  v=$(printf '%s\n' "$out" | grep -c 'is violated' || true)
  echo "$d $n $v"
  d=$((d + 1))
done
