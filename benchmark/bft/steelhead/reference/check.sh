#!/usr/bin/env bash
set -euo pipefail

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
package=$(dirname -- "$here")
repo=$(cd -- "$package/../../.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/steelhead-compare.XXXXXX")
trap 'rm -rf -- "$work"' EXIT

archive="${1:-$work/lean-dag.tar.gz}"
if [[ $# == 0 ]]; then
  curl -fsSL https://codeload.github.com/gdanezis/lean-dag/tar.gz/4228bc5 -o "$archive"
fi
python3 - "$archive" <<'PY'
from hashlib import sha256
from pathlib import Path
import sys

expected = "934cb62bd0957841ec860360245e82ba59b451e81323ab68c3d1473720d32e51"
actual = sha256(Path(sys.argv[1]).read_bytes()).hexdigest()
if actual != expected:
    raise SystemExit(f"unexpected lean-dag archive checksum: {actual}")
PY
tar -xzf "$archive" -C "$work"
upstream="$work/lean-dag-4228bc5"

python3 - "$upstream/LeanDag/Common/Causality.lean" "$here/FastHistory.lean.inc" <<'PY'
from pathlib import Path
import sys

source, patch = map(Path, sys.argv[1:])
text = source.read_text()
marker = "/-- The causal history of `b`, as a `Finset`. -/"
if text.count(marker) != 1:
    raise SystemExit("cannot locate the pinned history definition")
source.write_text(text.replace(marker, patch.read_text() + "\n" + marker))
PY

(
  cd "$upstream"
  rg --no-filename '^import Mathlib\.' LeanDag LeanDagTest |
    cut -d ' ' -f 2 | sort -u | xargs lake exe cache get
  lake build +LeanDagTest.Steelhead.Failover +LeanDagTest.Steelhead.Counterexamples.ByzantineFloor \
    +LeanDagTest.Steelhead.Replay
  lake env lean "$here/Upstream.lean" > "$work/upstream.log" || {
    cat "$work/upstream.log"
    exit 1
  }
)
(
  cd "$repo"
  python3 - "$package" "$here" "$work/Port.lean" <<'PY_CODE'
from pathlib import Path
import sys

package, reference, output = map(Path, sys.argv[1:])
model = (package / "Steelhead.lean").read_text()
marker = "-- INVEIL_CHECK"
if model.count(marker) != 1:
    raise SystemExit("cannot locate the Steelhead support splice")
pieces = [(package / "Support.lean"), (reference / "Assumptions.lean"),
          (reference / "Veil.lean"), (reference / "Replay.lean")]
output.write_text(model.replace(marker, "\n".join(path.read_text() for path in pieces)))
PY_CODE
  lake env lean "$work/Port.lean" > "$work/veil.log" || {
    cat "$work/veil.log"
    exit 1
  }
)
rg '^steelhead: ' "$work/upstream.log" > "$work/upstream.jsonl"
rg '^steelhead: ' "$work/veil.log" > "$work/veil.jsonl"
diff -u "$work/upstream.jsonl" "$work/veil.jsonl"
rg '^Steelhead Veil replay ' "$work/veil.log"
printf 'Matched %d Steelhead observations.\n' "$(wc -l < "$work/veil.jsonl")"
