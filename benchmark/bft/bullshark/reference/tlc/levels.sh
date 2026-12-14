#!/bin/sh
# Not upstream. Distinct states TLC finds within each BFS depth 0..MAXDEPTH of
# MC_<name>.cfg, one worker, as `depth distinct violated`:
#   TLA2TOOLS=/path/to/tla2tools.jar TLAPM_STDLIB=/path/to/tlapm/stdlib ./levels.sh n4w1b1 3
# SPEC=/path/to/EventuallySyncBullSharkSpecifcation.tla checks another copy of the spec (the mutation check).
# Each run bounds the search with CONSTRAINT TLCGet("level") <= d; depth 0
# counts the initial states. The spec is the repaired copy (EventuallySyncBullSharkSpecifcation.tla here).
set -eu
name=$1; max=$2; module=${3:-MC_bullshark}
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "${SPEC:-$here/EventuallySyncBullSharkSpecifcation.tla}" "$work/EventuallySyncBullSharkSpecifcation.tla"
cp "$here"/../GPCOrderingSpecification.tla \
   "$here"/../SequenceOps.tla "$here/$module.tla" "$work"/
d=0
while [ "$d" -le "$max" ]; do
  printf -- '---- MODULE L_%s ----\nEXTENDS %s, TLC\nLevelBound == TLCGet("level") <= %s\n====\n' "$name" "$module" "$d" > "$work/L_$name.tla"
  { echo 'CONSTRAINT LevelBound'; cat "$here/MC_$name.cfg"; } > "$work/L_$name.cfg"
  out=$(cd "$work" && java -Xmx4g -XX:+UseParallelGC -DTLA-Library="$TLAPM_STDLIB" -cp "$TLA2TOOLS" tlc2.TLC \
        -workers 1 -metadir "$work/states" -config "L_$name.cfg" "L_$name.tla" 2>&1 || true)
  rm -rf "$work/states"
  n=$(printf '%s\n' "$out" | grep -oE '[0-9,]+ distinct states found' | tail -1 | tr -d , | cut -d' ' -f1)
  v=$(printf '%s\n' "$out" | grep -c 'is violated' || true)
  # A TLC error that is not a violation (e.g. a stack overflow) leaves a partial count: report it as an error.
  if printf '%s\n' "$out" | grep -q 'The error occurred when TLC\|Exception'; then n=error; fi
  if [ -z "$n" ] || [ "$n" = error ]; then printf '%s\n' "$out" | tail -20 >&2; fi
  echo "$d $n $v"
  d=$((d + 1))
done
