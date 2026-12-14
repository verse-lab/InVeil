#!/bin/sh
# Not upstream. One TLC run of MC_<name>.cfg on module <module> (default MC_bullshark), one worker:
#   TLA2TOOLS=/path/to/tla2tools.jar TLAPM_STDLIB=/path/to/tlapm/stdlib ./run.sh n2w2b1_commit [module] [TLC options]
# SPEC=/path/to/EventuallySyncBullSharkSpecifcation.tla checks another copy of the spec: EventuallySyncBullSharkSpecifcation.commit-defect.tla for the
# evidence of the commit defect (MC_defect_*.cfg), the mutant for the
# mutation check. The default is the repaired copy (EventuallySyncBullSharkSpecifcation.tla here).
# The added assumption "Nil" \notin BlockSet, violated on purpose (DagConsistency violated at depth 4):
#   ./run.sh nil_n2w1b1
set -eu
name=$1; module=${2:-MC_bullshark}
[ $# -ge 2 ] && shift 2 || shift 1
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "${SPEC:-$here/EventuallySyncBullSharkSpecifcation.tla}" "$work/EventuallySyncBullSharkSpecifcation.tla"
cp "$here"/../GPCOrderingSpecification.tla \
   "$here"/../SequenceOps.tla "$here"/MC_bullshark.tla "$here/$module.tla" "$work"/ 2>/dev/null || true
cp "$here/MC_$name.cfg" "$work/run.cfg"
cd "$work" && java -Xmx4g -XX:+UseParallelGC -DTLA-Library="$TLAPM_STDLIB" -cp "$TLA2TOOLS" tlc2.TLC \
   -workers 1 -metadir "$work/states" -config run.cfg "$@" "$module.tla"
