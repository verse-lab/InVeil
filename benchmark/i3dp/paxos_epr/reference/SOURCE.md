# Source

The original [Endive files](https://github.com/will62794/endive/tree/8b6f2abd1988eeb308f965813635e9871f253e2d/benchmarks) are linked upstream. The notes below describe the inputs used for the translation and development checks.

The port's source is **`paxos_epr.pyv`**, the mypyvy model of Paxos from *Paxos Made EPR*
(Padon et al., OOPSLA 2017).

- **Upstream:** [wilcoxjay/mypyvy](https://github.com/wilcoxjay/mypyvy), file
  `examples/pd/paxos_epr.pyv`, commit `12a8f5434a25587c56814d090b6ab7fa95851e71`.
- **License:** MIT; see [LICENSE.mypyvy](LICENSE.mypyvy).

| File | Upstream path | Notes |
| --- | --- | --- |
| `paxos_epr.pyv` | `examples/pd/paxos_epr.pyv` | Lines 6–81 of the upstream file: the sorts, the axioms, the initial conditions, the five transitions and the `safety` property, verbatim. Removed: the header comment (lines 1–4) and the five `invariant` declarations after `safety` (lines 83–97), which are an inductive invariant. |
| `LICENSE.mypyvy` | `LICENSE` | Verbatim. |

## Why not Endive's TLA+ translation

Endive's `benchmarks/paxos_epr.tla` (commit `8b6f2abd1988eeb308f965813635e9871f253e2d`), a TLA+
translation of this model, was the first source tried. The port uses mypyvy because TLC shows two defects in the TLA+ version:

1. `Next` calls `Decide(n,v,r,Q)` while the definition is `Decide(n,r,v,Q)`, so `Decide` never
   fires and `Safety` holds vacuously.
2. With the call fixed, no action writes `left_rnd` (the mypyvy model's `left_round`, which
   `join_round` updates), and TLC finds a 14-step violation of `Safety`.

## Excluded

The upstream file's `invariant` declarations, the rest of mypyvy's `examples/`, Ivy and SWISS
versions of this model, and Endive's `*_IndProofs.tla` contain invariants for this protocol. They are
deliberately not copied, and a port must not read them.

## Files added for the InVeil port

| File | Notes |
| --- | --- |
| `mypyvy/instance_n3v2r3.pyv`, `mypyvy/instance_n3v2r2.pyv`, `mypyvy/instance_n2v2r3.pyv` | Ours: appended to `paxos_epr.pyv` to pin the universe to a Veil instance, every element named. |
| `mypyvy/enumerate.sh` | Ours: runs mypyvy's `enumerate-reachable-states` on a pinned instance. |
| `mypyvy/dedupe.py` | Ours: counts the distinct states that `enumerate-reachable-states` prints. |
| `tlc/MC_paxos_epr.tla`, `tlc/MC_n3v2r1.cfg` | Ours: TLC reproduction of the two defects of `paxos_epr.tla` above. |
