#!/bin/sh
# TLC checks for the two issues in counterexamples/README.md, on the unmodified
# ../Tenderbake.tla. Needs Java 11+ with javac (for ../Hash.java).
# Usage:
#   TLA2TOOLS=/path/to/tla2tools.jar ./run.sh
# Expected (under a minute in total):
#   MC_trace_reach  NotDone violated at pc = 26 (all 26 steps fire)
#   MC_trace        Validity violated at pc = 26
#   MC_tb_validity  Validity violated (BFS, depth 9)
#   pqc_reachable   NoCandOutside11 violated
#   pqc_round       PQCRoundIsMsgRound violated
#   pqc_fixed       NoFixedBothAcceptOutside11 violated
# pqc_never.cfg does not terminate and is not run here (see README.md).
set -eu
here=$(cd "$(dirname "$0")" && pwd)
up="$here/.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$up/Tenderbake.tla" "$up/Hash.tla" "$up/MC_safety.tla" "$here"/*.tla "$here"/*.cfg "$work"/
javac -nowarn -cp "$TLA2TOOLS" -d "$work" "$up/Hash.java"

run() { # classpath, config, module
  echo "== $2"
  out=$(cd "$work" && java -XX:+UseParallelGC -Xmx4g -cp "$1" tlc2.TLC -workers 1 \
     -metadir "$work/states-$2" -config "$2.cfg" "$3.tla" 2>&1 || true)
  printf '%s\n' "$out" | grep -E 'is violated|No error has been found|depth of the complete' || true
  printf '%s\n' "$out" | grep -E '^/\\ pc = ' | tail -1
}

# Validity on upstream's own model (MC_safety constants, upstream's Hash.java).
run "$TLA2TOOLS:$work" MC_trace_reach MC_trace
run "$TLA2TOOLS:$work" MC_trace MC_trace
# Validity found by plain BFS on a 2-process instance (Hash is the identity).
run "$TLA2TOOLS" MC_tb_validity MC_tb
# The Preendorsements check, on the same instance.
run "$TLA2TOOLS" pqc_reachable MC_pqc
run "$TLA2TOOLS" pqc_round MC_pqc
run "$TLA2TOOLS" pqc_fixed MC_pqc
