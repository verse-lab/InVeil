# Source

The original [Endive files](https://github.com/will62794/endive/tree/8b6f2abd1988eeb308f965813635e9871f253e2d/benchmarks) are linked upstream. The notes below describe the inputs used for the translation and development checks.

- **Upstream:** [will62794/endive](https://github.com/will62794/endive), files `benchmarks/consensus_forall.tla` and `benchmarks/consensus_forall.cfg`, commit `8b6f2abd1988eeb308f965813635e9871f253e2d`.
- **Authors:** William Schultz, Ian Dardik and Stavros Tripakis (Endive, *Plain and Simple Inductive Invariant Inference for Distributed Protocols in TLA+*, FMCAD 2022).
- **License:** the upstream repository has no license file.
- **Context:** Leader-based consensus with vote requests and quorums, from the mypyvy examples, translated to TLA+.

| File | Upstream path | Notes |
| --- | --- | --- |
| `consensus_forall.tla` | `benchmarks/consensus_forall.tla` | Verbatim. |
| `consensus_forall.cfg` | `benchmarks/consensus_forall.cfg` | Verbatim. |

## Excluded

Upstream also has `benchmarks/consensus_forall_IndProofs.tla` (and for some protocols `*_ctis*` files) with an inductive invariant and its TLAPS proof. They are deliberately not copied, and a port must not read them or any other source of an invariant for this protocol.

## Files added by the InVeil port (not upstream)

| File | Notes |
| --- | --- |
| `smt/ConsensusForallSmt.tla` | The port's added quorum assumption and the Veil sort facts, for the SMT comparison (`../smt.toml`). |
| `smt/Randomization.tla` | A stub of TLC's `Randomization` module, which tlapm does not ship, so that tlapm can load the source. |
| `tlc/MC_n3v2.cfg` | `consensus_forall.cfg` without `SYMMETRY`, for raw state counts. |
| `tlc/MC_n3v2_disjoint.cfg` | As `MC_n3v2.cfg` with non-intersecting quorums: the evidence for the added assumption. |
| `tlc/levels.sh` | Per-depth TLC counts. |
