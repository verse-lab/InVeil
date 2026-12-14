# Source

- **Upstream:** [pranavg5526/Reusable-Formal-Verification-of-DAG-based-Consensus](https://github.com/pranavg5526/Reusable-Formal-Verification-of-DAG-based-Consensus), commit `9e4c9629eb283c7c34b6ffcf7956bc72a3e26e5d`.
- **Author:** Pranav Ghorpade, 2024.
- **License:** BSD-3-Clause; see [LICENSE](LICENSE) (upstream `LICENSE`).
- **Protocol:** Bullshark, eventually synchronous version (Spiegelman, Giridharan, Sonnino, Kokoris-Kogias, CCS 2022): the DAG construction of DAG-Rider, with waves of two rounds, and a wave leader committed when more than `f` vertices of the wave's second round have a strong edge to it. Upstream proves the specification's safety with TLAPS; those proofs are not copied here and were not read for this port.

| File | Upstream path | Notes |
| --- | --- | --- |
| `EventuallySyncBullSharkSpecifcation.tla` | `Complete Protocol Verifications/Eventually Sync Bullshark Verification/EventuallySyncBullSharkSpecifcation.tla` | Verbatim (392 lines, CRLF; the file name's spelling is upstream's). The DAG construction (`ProposeTn`, `NextRoundTn`, `ReceiveVertexTn`, `AddVertexTn`, `ProcessFailureTn`, `FaultyBcastTn`), the commit rule `TryCommiting`, the leader-consensus instance `LeaderConsensus`, and `Safety` (`DagConsistency`, `LeaderConsistency`, `LeaderMonotonicity`). It instantiates `GPCOrderingProofs`, which is not copied (see `../PORTING_NOTES.md`). |
| `GPCOrderingSpecification.tla` | `Ordering Variations/GPC Ordering Verification/GPCOrderingSpecification.tla` | Verbatim, the same file as in `../../dag_rider/reference/`. The leader-consensus module (`UpdateWaveTn`, `UpdateDecidedWaveTn`, `ProcessFailureTn`, its `Init` and `vars`). The port reads `INSTANCE GPCOrderingProofs` as an instance of this module. |
| `SequenceOps.tla` | [tlaplus/tlapm](https://github.com/tlaplus/tlapm) `library/SequenceOps.tla` at `c9f82aedcb46895a6f6e193a8a35d16aae2f72f1` (the snapshot before tlapm 1.4.4) | Verbatim. tlapm's library module that `GPCOrderingSpecification` extends; it defines `IsPrefix`. License: tlapm's BSD-2-Clause (Copyright (c) 2008 INRIA and Microsoft Corporation, (c) 2023 Linux Foundation). |
| `LICENSE` | `LICENSE` | Verbatim. |

Nothing else was copied. Parts of the modules the port does not use:

- `EventuallySyncBullSharkSpecifcation.tla`: the type operators `StateType` and the per-variable `…Type`, `TaggedVertexSet` and `NilVertexSet` (used only by them), `AddedVertices` (used nowhere), the lemma `NonEmptyWaves`, `Spec` (the port is `Init` and `Next`), and `Safety` itself (its three conjuncts are the package's goals).
- `GPCOrderingSpecification.tla`: its type operators (`StateType`, `…Type`), its own `Next`, `Spec`, `Monotonicity`, `Consistency` and `Safety`; the port uses only what the Bullshark spec calls through `LeaderConsensus!` (`Init`, `vars`, `ProcessFailureTn`, `UpdateWaveTn` with `max`, `UpdateDecidedWaveTn`, `IsPrefix`).
- `SequenceOps.tla`: every operator but `IsPrefix`.

## Files added by the InVeil port (not upstream)

| File | Notes |
| --- | --- |
| `tlc/EventuallySyncBullSharkSpecifcation.tla` | The upstream spec with six edits, the four source repairs of `../PORTING_NOTES.md` ("Repairs of the source"): `INSTANCE GPCOrderingSpecification` for `GPCOrderingProofs` (l. 182); `u.strongedges` for `u.edges` (l. 260), `v.strongedges` for `v.edges` (l. 285) and `v.strongedges \subseteq` for `v.edges \in` (l. 303); `/\ UNCHANGED LeaderConsensus!vars` deleted from `NextRoundTn` (l. 272); `\E q \in ProcessorSet` for `\E q \in ProcessorSet\{p}` in `Next` (l. 347). Every TLC run uses it, except the evidence for the commit repair. |
| `tlc/EventuallySyncBullSharkSpecifcation.commit-defect.tla` | The evidence copy for the l. 272 repair: the upstream spec with every edit but that one. |
| `smt/BullsharkNoRec.tla` | The repaired copy with the three `RECURSIVE` operators as constants and their definitions as `ASSUME`s (tlapm stops on `RECURSIVE`), for the SMT comparison (`../smt.toml`). |
| `smt/BullsharkSmt.tla` | The source's `ASSUME`s named together, and the Veil sort facts, for the SMT comparison. |
| `tlc/MC_bullshark.tla`, `tlc/MC_*.cfg` | The TLC harness and its instances (`../PORTING_NOTES.md`, "TLC harness"), including the evidence runs for the receive and commit repairs (`MC_receive_*`, `MC_defect_*`). |
| `tlc/levels.sh`, `tlc/run.sh` | Per-depth TLC counts, and single TLC runs (`-workers 1`). |
