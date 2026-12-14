#!/bin/sh
# Guided TLC replays of two OneResultInv counterexamples on ../pbft.tla:
#   MC_pbft_cex   44 steps (uses a duplicate Byzantine view-change message)
#   MC_pbft_cex2  47 steps (distinct senders; an honest stable checkpoint)
# Usage:
#   TLA2TOOLS=/path/to/tla2tools.jar ./run.sh
# Expected:
#   MC_pbft_cex   NotDone and OneResultInv violated at pc = 44
#   MC_pbft_cex2  NotDone and OneResultInv violated at pc = 47
set -eu
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$here/../pbft.tla" "$here"/MC_pbft_cex*.tla "$here"/MC_pbft_cex*.cfg "$work"/
for trace in MC_pbft_cex MC_pbft_cex2; do
  for cfg in "${trace}_reach" "$trace"; do
    echo "== $cfg"
    out=$(cd "$work" && java -XX:+UseParallelGC -cp "$TLA2TOOLS" tlc2.TLC -workers 1 \
       -metadir "$work/states-$cfg" -config "$cfg.cfg" "$trace.tla" 2>&1 || true)
    printf '%s\n' "$out" | grep -E 'is violated|Deadlock reached' || true
    printf '%s\n' "$out" | grep -E '^/\\ pc = ' | tail -1
  done
done
