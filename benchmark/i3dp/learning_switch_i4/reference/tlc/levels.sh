#!/bin/sh
# Written for the InVeil port. Cumulative distinct states TLC finds within BFS depth 0..MAX of
# MC_<name>.cfg, as `depth distinct violated`:
#   TLA2TOOLS=/path/to/tla2tools.jar ./levels.sh n4p2 8
# Each run sets MaxDepth = d (CONSTRAINT DepthBound); depth 0 counts the initial states.
set -eu
name=$1; max=$2
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$here/../learning_switch_i4.tla" "$here/MC_learning_switch_i4.tla" "$work"/
d=0
while [ "$d" -le "$max" ]; do
  sed "s/MaxDepth = 1000/MaxDepth = $d/" "$here/MC_$name.cfg" > "$work/L.cfg"
  out=$(cd "$work" && java -XX:+UseParallelGC -Xmx4g -cp "$TLA2TOOLS" tlc2.TLC -workers 2 \
        -metadir "$work/states" -config L.cfg MC_learning_switch_i4.tla 2>&1 || true)
  rm -rf "$work/states"
  n=$(printf '%s\n' "$out" | grep -oE '[0-9,]+ distinct states found' | tail -1 | tr -d , | cut -d' ' -f1)
  v=$(printf '%s\n' "$out" | grep -c 'is violated' || true)
  echo "$d $n $v"
  d=$((d + 1))
done
