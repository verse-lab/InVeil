# Source

The original [Endive files](https://github.com/will62794/endive/tree/8b6f2abd1988eeb308f965813635e9871f253e2d/benchmarks) are linked upstream. The notes below describe the inputs used for the translation and development checks.

- **Upstream:** [will62794/endive](https://github.com/will62794/endive), files `benchmarks/learning_switch_i4.tla` and `benchmarks/learning_switch_i4.cfg`, commit `8b6f2abd1988eeb308f965813635e9871f253e2d`.
- **Authors:** William Schultz, Ian Dardik and Stavros Tripakis (Endive, *Plain and Simple Inductive Invariant Inference for Distributed Protocols in TLA+*, FMCAD 2022).
- **License:** the upstream repository has no license file.
- **Context:** The learning switch from the I4 benchmarks, translated to TLA+.

| File | Upstream path | Notes |
| --- | --- | --- |
| `learning_switch_i4.tla` | `benchmarks/learning_switch_i4.tla` | Verbatim. |
| `learning_switch_i4.cfg` | `benchmarks/learning_switch_i4.cfg` | Verbatim. |

## Excluded

Upstream also has `benchmarks/learning_switch_i4_IndProofs.tla` (and for some protocols `*_ctis*` files) with an inductive invariant and its TLAPS proof. They are deliberately not copied, and a port must not read them or any other source of an invariant for this protocol.

## Files added for the InVeil port

| File | Notes |
| --- | --- |
| `smt/learning_switch_i4_tlapm.tla` | Development-only file, omitted here. The source with its five tuple-pattern set filters rewritten for tlapm (`../PORTING_NOTES.md`, SMT comparison); otherwise verbatim. |
| `smt/Randomization.tla` | TLC's standard module `Randomization` from `tla2tools.jar` 2.19, tabs expanded so that tlapm parses it. |
| `smt/LearningSwitchI4Smt.tla` | Ours: the SMT comparison's context premise `VeilTypes`. |
| `tlc/MC_learning_switch_i4.tla` | Ours: extends the source with a BFS depth bound. |
| `tlc/MC_*.cfg` | Ours: TLC instances without `SYMMETRY`. |
| `tlc/levels.sh` | Ours: cumulative distinct states per BFS depth. |
