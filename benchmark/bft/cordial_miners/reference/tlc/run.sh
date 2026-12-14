#!/bin/sh
# Not upstream. One TLC run of MC_<name>.cfg on module <module> (default MC_cm), two workers:
#   TLA2TOOLS=/path/to/tla2tools.jar TLAPM_STDLIB=/path/to/tlapm/stdlib ./run.sh n2 [module] [TLC options]
# SPEC=/path/to/CordialMinersSpecification.tla checks another copy of the spec: the default is the
# repaired copy (CordialMinersSpecification.tla here); CordialMinersSpecification.approves-defect.tla
# is the source with the first two repairs only (the evidence for the third), and
# CordialMinersSpecification.dummy-defect.tla the source with the INSTANCE reading only (the
# evidence for the second, with module MC_verbatim).
set -eu
name=$1; module=${2:-MC_cm}
[ $# -ge 2 ] && shift 2 || shift 1
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "${SPEC:-$here/CordialMinersSpecification.tla}" "$work/CordialMinersSpecification.tla"
cp "$here"/../GPCOrderingSpecification.tla "$here"/../SequenceOps.tla \
   "$here"/MC_cm.tla "$here/$module.tla" "$work"/ 2>/dev/null || true
cp "$here/MC_$name.cfg" "$work/run.cfg"
cd "$work" && java -Xmx4g -XX:+UseParallelGC -DTLA-Library="$TLAPM_STDLIB" -cp "$TLA2TOOLS" tlc2.TLC \
   -workers 2 -metadir "$work/states" -config run.cfg "$@" "$module.tla"
