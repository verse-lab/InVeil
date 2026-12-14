#!/usr/bin/env bash
# Not upstream (see ../../PORTING_NOTES.md). Counts the reachable states of ../paxos_epr.pyv on the
# instance instance_<name>.pyv with mypyvy's enumerate-reachable-states:
#   MYPYVY_SRC=~/endive-tools/mypyvy/src MYPYVY_PY=~/endive-tools/mypyvy-venv/bin/python \
#     ./enumerate.sh n3v2r3 [model.pyv]
# Prints mypyvy's count and the number of distinct states (dedupe.py). The optional model replaces ../paxos_epr.pyv (a variant of it). enumerate-reachable-states bounds
# every sort to at most 2 elements; the instance file pins the universe itself, so the bound is
# lifted (and mypyvy's RLIMIT_AS call, which macOS rejects, disabled, as in ~/endive-tools/mypyvy-run).
set -eu
here=$(cd "$(dirname "$0")" && pwd)
name=$1; model=${2:-$here/../paxos_epr.pyv}
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
cat "$model" "$here/instance_$name.pyv" > "$work/model.pyv"
"$MYPYVY_PY" -c '
import resource, runpy, sys
import z3
resource.setrlimit = lambda *a, **k: None
sys.path.insert(0, sys.argv[1]); sys.argv = sys.argv[1:]; sys.argv[0] = "mypyvy.py"
import solver
solver.Solver._sort_cardinality_constraint = lambda self, s, n: z3.BoolVal(True)
runpy.run_path(sys.path[0] + "/mypyvy.py", run_name="__main__")
' "$MYPYVY_SRC" enumerate-reachable-states "$work/model.pyv" > "$work/out.txt"
grep -E "^(exhausted|encountered unknown)" "$work/out.txt"
# mypyvy can report a state more than once; dedupe.py counts the distinct ones.
awk '/^exhausted all transitions/{p=1;next} p' "$work/out.txt" | python3 "$here/dedupe.py"
