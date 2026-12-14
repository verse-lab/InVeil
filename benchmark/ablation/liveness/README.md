# LTL library experiments

These five packages are the inputs of the LTL library ablation. Each package
supplies a model with liveness targets and a fixed invariant. The models,
invariants and solver settings match the [given-invariant packages](../given_inv/)
of the same name. To find the TLA+ source, open `inference.json` in the matching
given-invariant package. See the [study settings](../../../results/ablation/ltl-library/README.md#experiment-settings)
and [results](../../../results/ablation/ltl-library/).

## Configurations

This repository as it is gives the full configuration. Each patch in
[configurations](configurations/) turns it into a reduced one. The patch pins
Veil to an `inveil-ablation/lentil-*` branch of [Veil](https://github.com/verse-lab/veil),
which takes Lentil from the matching `ablation/lentil-*` branch of
[Lentil](https://github.com/verse-lab/Lentil). It also changes the files that
differ between configurations: the agent's skills and, for the configurations
without the proof mode, `VeilHarness.lean`.

Use a Git clone. The workspace command starts from the committed files at
`HEAD`. Run it once per configuration, using a new directory for each build:

```sh
python3 scripts/ltl-workspace no-proof-mode ../inveil-ltl-no-proof-mode
python3 scripts/ltl-workspace no-theorems ../inveil-ltl-no-theorems
python3 scripts/ltl-workspace syntax-only ../inveil-ltl-syntax-only
```

The script
applies the patch and runs the [setup commands](../../../README.md#set-up-inveil).
Add `--lake-from .` to start from a copy of this checkout's `.lake`
instead of downloading Mathlib again. To check the saved proofs of the
configuration, follow the [replay instructions](../../../results/TLAPS-Bench/README.md#replay-inveil-proofs)
in the worktree.

To replay all five proofs under each reduced library, run the following
from the original checkout.

```sh
for config in no-proof-mode no-theorems syntax-only; do
  (cd "../inveil-ltl-$config" && python3 scripts/replay proofs) || break
done
```

## Rerun

To rerun an experiment, give InVeil the package and its invariant in the
worktree of the configuration. The invariant path must be absolute:

```sh
cd ../inveil-ltl-no-proof-mode
python3 scripts/infer benchmark/ablation/liveness/Peterson \
  --given-invariant "$PWD/benchmark/ablation/liveness/Peterson/given-invariants.lean" \
  --total-minutes 720 --effort max
```
