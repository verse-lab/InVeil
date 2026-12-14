#!/usr/bin/env bash
# Reproduce the counterexample to induction of I3DP's MongoLoglessDynamicRaft invariant with TLC.
# Usage: TLA2TOOLS=/path/to/tla2tools.jar ./run.sh      (needs Java 11+)
set -euo pipefail
cd "$(dirname "$0")"
JAR=${TLA2TOOLS:-$HOME/tla-tools/tla2tools.jar}
[ -f "$JAR" ] || { echo "tla2tools.jar not found: set TLA2TOOLS" >&2; exit 2; }
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
for c in cti4 cti4-only12 cti4-without12; do
  echo "== $c.cfg"
  java -XX:+UseParallelGC -cp "$JAR" tlc2.TLC -workers 1 -deadlock -metadir "$out/$c" \
    -config "$c.cfg" MLDR_CTI4.tla > "$out/$c.log" 2>&1 || true
  grep -E 'Error: Invariant|is violated|No error has been found|states generated' "$out/$c.log" || tail -5 "$out/$c.log"
done
