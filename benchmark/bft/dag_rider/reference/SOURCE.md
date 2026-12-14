# Source

- **Upstream:** [pranavg5526/Reusable-Formal-Verification-of-DAG-based-Consensus](https://github.com/pranavg5526/Reusable-Formal-Verification-of-DAG-based-Consensus), commit `9e4c9629eb283c7c34b6ffcf7956bc72a3e26e5d`.
- **Author:** Pranav Ghorpade, 2024.
- **License:** BSD-3-Clause; see [LICENSE](LICENSE) (upstream `LICENSE`).
- **Protocol:** DAG-Rider (Keidar, Kokoris-Kogias, Naor, Spiegelman, PODC 2021): processes build a DAG of vertices round by round through reliable broadcast, and every fourth round decide a wave leader by a 2f+1 strong-path rule. Upstream proves the specification's safety with TLAPS; those proofs are not copied here and were not read for this port.

| File | Upstream path | Notes |
| --- | --- | --- |
| `DAGRiderSpecification.tla` | `Complete Protocol Verifications/DAG Rider Verification/DAGRiderSpecification.tla` | Verbatim (497 lines, CRLF). The DAG construction (`ProposeTn`, `NextRoundTn`, `ReceiveVertexTn`, `AddVertexTn`, `ProcessFailureTn`, `FaultyBcastTn`), the leader-consensus instance `LeaderConsensus`, and `Safety` (`DagConsistency`, `LeaderConsistency`, `LeaderMonotonicity`). It instantiates `GPCOrderingProofs`, which is not copied (see `../PORTING_NOTES.md`). |
| `GPCOrderingSpecification.tla` | `Ordering Variations/GPC Ordering Verification/GPCOrderingSpecification.tla` | Verbatim. The leader-consensus module (`UpdateWaveTn`, `UpdateDecidedWaveTn`, `ProcessFailureTn`, its `Init` and `vars`). The port reads `INSTANCE GPCOrderingProofs` as an instance of this module. |
| `SequenceOps.tla` | [tlaplus/tlapm](https://github.com/tlaplus/tlapm) `library/SequenceOps.tla` at `c9f82aedcb46895a6f6e193a8a35d16aae2f72f1` (the snapshot before tlapm 1.4.4) | Verbatim. tlapm's library module that `GPCOrderingSpecification` extends; it defines `IsPrefix`. License: tlapm's BSD-2-Clause (Copyright (c) 2008 INRIA and Microsoft Corporation, (c) 2023 Linux Foundation). |
| `LICENSE` | `LICENSE` | Verbatim. |

Nothing else was copied. Parts of the modules the port does not use:

- `DAGRiderSpecification.tla`: the type operators `StateType` and the per-variable `…Type`, `TaggedVertexSet` and `NilVertexSet` (used only by them), `AddedVertices` (used nowhere), `Spec` (the port is `Init` and `Next`), and `Safety` itself (its three conjuncts are the package's goals).
- `GPCOrderingSpecification.tla`: its type operators (`StateType`, `…Type`), its own `Next`, `Spec`, `Monotonicity`, `Consistency` and `Safety`; the port uses only what `DAGRiderSpecification.tla` calls through `LeaderConsensus!` (`Init`, `vars`, `ProcessFailureTn`, `UpdateWaveTn` with `max`, `UpdateDecidedWaveTn`, `IsPrefix`).
- `SequenceOps.tla`: every operator but `IsPrefix`.

## Files added by the InVeil port (not upstream)

| File | Notes |
| --- | --- |
| `tlc/DAGRiderSpecification.tla` | The upstream spec with four edits, the source repairs of `../PORTING_NOTES.md` ("Repairs of the source"): `INSTANCE GPCOrderingSpecification` for `GPCOrderingProofs` (l. 247); `v.strongedges` for `v.edges` (l. 378) and `v.strongedges \subseteq` for `v.edges \in` (l. 401); `\E q \in ProcessorSet` for `\E q \in ProcessorSet\{p}` in `Next` (l. 449). Every TLC run uses it, except the evidence for the last edit. |
| `smt/DagRiderNoRec.tla` | The repaired copy with the three `RECURSIVE` operators as constants and their definitions as `ASSUME`s (tlapm stops on `RECURSIVE`), for the SMT comparison (`../smt.toml`). |
| `smt/DagRiderSmt.tla` | The source's `ASSUME`s named together, and the Veil sort facts, for the SMT comparison. |
| `tlc/MC_dagrider.tla`, `tlc/MC_*.cfg` | The TLC harness and its instances (`../PORTING_NOTES.md`, "TLC harness"). |
| `tlc/MC_commit_trace.tla` | A fixed 98-step schedule on the repaired spec in which a correct process decides wave 1. |
| `tlc/DAGRiderSpecification.receive-defect.tla`, `tlc/MC_defect_trace.tla`, `tlc/MC_defect_*.cfg` | The evidence for the receive repair: the spec with the first three edits only (the first two repairs), and the runs showing that no correct process commits on it. |
| `tlc/levels.sh`, `tlc/run.sh` | Per-depth TLC counts, and single TLC runs (`-workers 1`). |
