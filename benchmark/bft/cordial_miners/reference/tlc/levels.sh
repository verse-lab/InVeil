#!/bin/sh
# Not upstream. Distinct states TLC finds at each BFS depth of MC_<name>.cfg, in one run with one
# worker, as `depth new cumulative` (depth 0 counts the initial states):
#   TLA2TOOLS=/path/to/tla2tools.jar TLAPM_STDLIB=/path/to/tlapm/stdlib ./levels.sh n2 [maxdepth]
# The wrapper adds an invariant that prints TLCGet("level") once for every distinct state (TLC
# checks invariants once per new state), and, with maxdepth, the constraint
# TLCGet("level") <= maxdepth. SPEC=/path/to/CordialMinersSpecification.tla checks another copy of
# the spec (the mutation check). The last line is TLC's own total and verdict.
set -eu
name=$1; max=${2:-}; module=${3:-MC_cm}
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "${SPEC:-$here/CordialMinersSpecification.tla}" "$work/CordialMinersSpecification.tla"
cp "$here"/../GPCOrderingSpecification.tla "$here"/../SequenceOps.tla "$here"/MC_cm.tla \
   "$here/$module.tla" "$work"/ 2>/dev/null || true
printf -- '---- MODULE L_%s ----\nEXTENDS %s, TLC\nLevelPrint == PrintT(<<"LEVEL", TLCGet("level")>>)\nLevelBound == TLCGet("level") <= %s\n====\n' \
  "$name" "$module" "${max:-1000000}" > "$work/L_$name.tla"
{ echo 'CONSTRAINT LevelBound'; echo 'INVARIANT LevelPrint'; cat "$here/MC_$name.cfg"; } > "$work/L_$name.cfg"
out=$(cd "$work" && java -Xmx4g -XX:+UseParallelGC -DTLA-Library="$TLAPM_STDLIB" -cp "$TLA2TOOLS" tlc2.TLC \
      -workers 1 -metadir "$work/states" -config "L_$name.cfg" "L_$name.tla" 2>&1 || true)
printf '%s\n' "$out" | grep -oE '^<<"LEVEL", [0-9]+>>' | grep -oE '[0-9]+' | sort -n | uniq -c |
  awk -v max="${max:-1000000}" '$2 <= max {c += $1; print $2, $1, c}'
printf '%s\n' "$out" | grep -E 'distinct states found|is violated|Error|No error' | tail -3
