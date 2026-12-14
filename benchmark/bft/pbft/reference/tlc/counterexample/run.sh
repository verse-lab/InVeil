#!/bin/sh
# Not upstream. Guided TLC replays of two OneResultInv counterexamples on the
# verbatim upstream ../../pbft.tla and on two patched copies:
#   senders             senders.diff: NewView/AcceptNewView count distinct senders
#   senders_viewchange  senders_viewchange.diff: also AcceptViewChange's < 2*F
# Traces:
#   MC_pbft_cex   44 steps (from the inference run; uses a duplicate Byzantine
#                 view-change message)
#   MC_pbft_cex2  47 steps (distinct senders; an honest stable checkpoint)
#   TLA2TOOLS=/path/to/tla2tools.jar ./run.sh
# Expected:
#   MC_pbft_cex   upstream: OneResultInv violated at pc = 44;
#                 both patched copies: deadlock at pc = 29 (NewView(2) not enabled)
#   MC_pbft_cex2  all three: OneResultInv violated at pc = 47
set -eu
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for variant in upstream senders senders_viewchange; do
  mkdir -p "$work/$variant"
  cp "$here/../../pbft.tla" "$here"/MC_pbft_cex*.tla "$here"/MC_pbft_cex*.cfg "$work/$variant"/
  if [ "$variant" != upstream ]; then patch -s "$work/$variant/pbft.tla" "$here/$variant.diff"; fi
  for trace in MC_pbft_cex MC_pbft_cex2; do
    for cfg in "${trace}_reach" "$trace"; do
      echo "== $variant / $cfg"
      out=$(cd "$work/$variant" && java -XX:+UseParallelGC -cp "$TLA2TOOLS" tlc2.TLC -workers 1 \
         -metadir "$work/$variant/states-$cfg" -config "$cfg.cfg" "$trace.tla" 2>&1 || true)
      printf '%s\n' "$out" | grep -E 'is violated|Deadlock reached' || true
      printf '%s\n' "$out" | grep -E '^/\\ pc = ' | tail -1
    done
  done
done
