# Source

- **Upstream:** [pranavg5526/Reusable-Formal-Verification-of-DAG-based-Consensus](https://github.com/pranavg5526/Reusable-Formal-Verification-of-DAG-based-Consensus), commit `9e4c9629eb283c7c34b6ffcf7956bc72a3e26e5d`.
- **Author:** Pranav Ghorpade, 2024.
- **License:** BSD-3-Clause; see [LICENSE](LICENSE) (upstream `LICENSE`).
- **Protocol:** Cordial Miners: processes build a DAG of vertices whose parents are earlier vertices; a vertex approves the vertices it observes without equivocation, ratifies a vertex approved by vertices from `n-f` sources, and every fifth round a wave leader is decided by `n-f` ratifiers. Only the specification was read for this port.

| File | Upstream path | Notes |
| --- | --- | --- |
| `CordialMinersSpecification.tla` | `Complete Protocol Verifications/Cordial Miners Verification/CordialMinersSpecification.tla` | Verbatim (224 lines, CRLF; sha1 `98a91e99…`). The DAG construction (`ProcessFailureTn`, `AddVertexTn`, `RatifyVertexTn`), the leader-consensus instance `LeaderConsensus`, and `Safety` (`SafetyInv`, `LeaderConsistency`, `LeaderMonotonicity`). It instantiates `GPCOrderingProofs`, which is not copied (see `../PORTING_NOTES.md`). |
| `GPCOrderingSpecification.tla` | `Ordering Variations/GPC Ordering Verification/GPCOrderingSpecification.tla` | Verbatim, the same file as `benchmark/bft/dag_rider/reference/`. The leader-consensus module (`UpdateWaveTn`, `UpdateDecidedWaveTn`, `ProcessFailureTn`, its `Init` and `vars`). The port reads `INSTANCE GPCOrderingProofs` as an instance of this module. |
| `SequenceOps.tla` | [tlaplus/tlapm](https://github.com/tlaplus/tlapm) `library/SequenceOps.tla` at `c9f82aedcb46895a6f6e193a8a35d16aae2f72f1` | Verbatim, the same file as `benchmark/bft/dag_rider/reference/`. tlapm's library module that `GPCOrderingSpecification` extends; it defines `IsPrefix`. License: tlapm's BSD-2-Clause (Copyright (c) 2008 INRIA and Microsoft Corporation, (c) 2023 Linux Foundation). |
| `LICENSE` | `LICENSE` | Verbatim. |

Nothing else was copied. Parts of the modules the port does not use:

- `CordialMinersSpecification.tla`: `TypeOK`, the lemmas `ProcType`, `RoundType` and
  `NonEmptyWaves`, `Spec` (the port is `Init` and `Next`), and `Safety` itself (its three conjuncts
  are the package's goals).
- `GPCOrderingSpecification.tla`: its type operators, its own `Next`, `Spec`, `Monotonicity`,
  `Consistency` and `Safety`; the port uses only what `CordialMinersSpecification.tla` calls through
  `LeaderConsensus!` (`Init`, `vars`, `ProcessFailureTn`, `UpdateWaveTn` with `max`,
  `UpdateDecidedWaveTn`, `IsPrefix`).
- `SequenceOps.tla`: every operator but `IsPrefix`.

## Files added by the InVeil port (not upstream)

| File | Notes |
| --- | --- |
| `tlc/CordialMinersSpecification.tla` | The upstream spec with three edits, the source repairs of `../PORTING_NOTES.md` ("Repairs of the source"): `INSTANCE GPCOrderingSpecification` for `GPCOrderingProofs` (l. 73); `DummyVertex(p)` with `\|->` for `:` (l. 45); `x # u` in `Approves` (l. 109). The model and every TLC run use it, except the evidence for the last two edits. |
| `tlc/CordialMinersSpecification.approves-defect.tla` | The upstream spec with the first two edits only: the evidence for the `Approves` repair. |
| `tlc/CordialMinersSpecification.dummy-defect.tla` | The upstream spec with the `INSTANCE` edit only: the evidence for the `DummyVertex` repair. |
| `smt/CordialMinersNoRec.tla` | The repaired copy with the `RECURSIVE` operator `Observes` as a constant and its definition as an `ASSUME` (tlapm stops on `RECURSIVE`), for the SMT comparison (`../smt.toml`). |
| `smt/CordialMinersSmt.tla` | The source's `ASSUME`s named together, and the Veil sort facts, for the SMT comparison. |
| `tlc/MC_cm.tla`, `tlc/MC_vnext.tla`, `tlc/MC_verbatim.tla`, `tlc/MC_*.cfg` | The TLC harness and its instances (`../PORTING_NOTES.md`, "TLC harness"). |
| `tlc/levels.sh`, `tlc/run.sh` | Per-depth TLC counts, and single TLC runs. |
