# Source

The original [Endive files](https://github.com/will62794/endive/tree/8b6f2abd1988eeb308f965813635e9871f253e2d/benchmarks) are linked upstream. The notes below describe the inputs used for the translation and development checks.

- **Upstream:** [will62794/endive](https://github.com/will62794/endive), files `benchmarks/MongoLoglessDynamicRaft.tla` and `benchmarks/MongoLoglessDynamicRaft.cfg`, commit `8b6f2abd1988eeb308f965813635e9871f253e2d`.
- **Authors:** William Schultz, Ian Dardik and Stavros Tripakis (Endive, *Plain and Simple Inductive Invariant Inference for Distributed Protocols in TLA+*, FMCAD 2022).
- **License:** the upstream repository has no license file.
- **Context:** MongoDB's logless dynamic reconfiguration protocol for Raft (Schultz, Dardik and Tripakis), at the level of configuration state: terms, primaries and configurations, with no oplog.

| File | Upstream path | Notes |
| --- | --- | --- |
| `MongoLoglessDynamicRaft.tla` | `benchmarks/MongoLoglessDynamicRaft.tla` | Verbatim. |
| `MongoLoglessDynamicRaft.cfg` | `benchmarks/MongoLoglessDynamicRaft.cfg` | Verbatim. |

## Excluded

Upstream also has `benchmarks/MongoLoglessDynamicRaft_IndProofs.tla` (and for some protocols `*_ctis*` files) with an inductive invariant and its TLAPS proof. They are deliberately not copied, and a port must not read them or any other source of an invariant for this protocol.

## Files added for the InVeil port (not upstream)

| File | Role |
| --- | --- |
| `smt/MongoLoglessDynamicRaft_smt.tla` | Sort facts for the TLAPS side of the SMT comparison (`../smt.toml`). |
| `smt/Randomization.tla` | TLC's standard module `Randomization` (from `tla2tools.jar`) with TABs expanded, so that `tlapm` parses the source's `EXTENDS`. |
| `tlc/MC_*.cfg` | TLC instances: `MC_upstream.cfg` is the upstream cfg plus `INVARIANT Safety`; the others are parity instances without `SYMMETRY`. |
| `tlc/levels.sh` | Per-depth TLC distinct-state counts. |
