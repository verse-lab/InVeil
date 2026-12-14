# Source

The original [Endive files](https://github.com/will62794/endive/tree/8b6f2abd1988eeb308f965813635e9871f253e2d/benchmarks) are linked upstream. The notes below describe the inputs used for the translation and development checks.

- **Upstream:** [will62794/endive](https://github.com/will62794/endive), files `benchmarks/learning_switch.tla` and `benchmarks/learning_switch.cfg`, commit `8b6f2abd1988eeb308f965813635e9871f253e2d`.
- **Authors:** William Schultz, Ian Dardik and Stavros Tripakis (Endive, *Plain and Simple Inductive Invariant Inference for Distributed Protocols in TLA+*, FMCAD 2022).
- **License:** the upstream repository has no license file.
- **Context:** The learning switch from the mypyvy examples, translated to TLA+.

| File | Upstream path | Notes |
| --- | --- | --- |
| `learning_switch.tla` | `benchmarks/learning_switch.tla` | Verbatim except: Removed a comment block inside and after `Safety`: two commented "strengthening conjuncts" and two `#invariant [help_*]` lines. They are the helper invariants of an inductive invariant. |
| `learning_switch.cfg` | `benchmarks/learning_switch.cfg` | Verbatim. |

## Excluded

Upstream also has `benchmarks/learning_switch_IndProofs.tla` (and for some protocols `*_ctis*` files) with an inductive invariant and its TLAPS proof. They are deliberately not copied, and a port must not read them or any other source of an invariant for this protocol.

## Files added for the InVeil port

| File | Role |
| --- | --- |
| `smt/LearningSwitchSmt.tla` | TLAPS side of the SMT comparison: the source definitions with tuple-pattern set filters written with projections (tlapm cannot load the source when it is extended) |
| `tlc/MC_learning_switch.tla` | TLC harness: the source plus a BFS depth bound |
| `tlc/MC_n2.cfg` | The parity instance, `Node = {n1, n2}`, no SYMMETRY or StateConstraint |
| `tlc/levels.sh` | Per-depth distinct-state counts from TLC |
