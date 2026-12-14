#!/bin/sh
# Not upstream. Distinct states TLC finds within each BFS depth 0..MAXDEPTH of
# MC_<name>.cfg, one worker, as `depth distinct violated`:
#   TLA2TOOLS=/path/to/tla2tools.jar ./levels.sh n2 13
# Each run sets MaxDepth = d in a copy of the cfg; depth 0 counts the initial
# states. MODULE selects another module with the same definitions, e.g.
# MODULE=../smt/LearningSwitchSmt.tla for the SMT comparison's copy.
set -eu
name=$1; max=$2
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$here/MC_learning_switch.tla" "$work"/
if [ -n "${MODULE:-}" ]; then
  src=$(cd "$here" && cd "$(dirname "$MODULE")" && pwd)/$(basename "$MODULE")
  mod=$(basename "$MODULE" .tla)
  cp "$src" "$work"/
  sed -i.bak "s/^EXTENDS learning_switch, TLC/EXTENDS $mod, TLC/" "$work/MC_learning_switch.tla"
else
  cp "$here/../learning_switch.tla" "$work"/
fi
d=0
while [ "$d" -le "$max" ]; do
  sed "s/MaxDepth = [0-9]*/MaxDepth = $d/" "$here/MC_$name.cfg" > "$work/L.cfg"
  out=$(cd "$work" && java -XX:+UseParallelGC -Xmx4g -cp "$TLA2TOOLS" tlc2.TLC -workers 1 \
        -metadir "$work/states" -config L.cfg MC_learning_switch.tla 2>&1 || true)
  rm -rf "$work/states"
  n=$(printf '%s\n' "$out" | grep -oE '[0-9,]+ distinct states found' | tail -1 | tr -d , | cut -d' ' -f1)
  v=$(printf '%s\n' "$out" | grep -c 'is violated' || true)
  echo "$d $n $v"
  d=$((d + 1))
done
