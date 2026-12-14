# Source

- **Upstream:** [heidihoward/pbft-tlaplus](https://github.com/heidihoward/pbft-tlaplus), file `pbft.tla`, commit `b051d12f9ae0e6b6247f21c0cb34f305211e27e4`.
- **Author:** Heidi Howard (2024).
- **License:** MIT; see [LICENSE](LICENSE).
- **Paper:** M. Castro, B. Liskov, *Practical Byzantine Fault Tolerance*, OSDI 1999, and Castro's thesis (MIT-LCS-TR-817).

| File | Upstream path | Notes |
| --- | --- | --- |
| `pbft.tla` | `pbft.tla` | Verbatim. Normal case, checkpoints, view change, client replies, and `Inject*` actions for Byzantine replicas (`NextByz`). Properties `SafetyInv` (`OneReplyInv /\ OneResultInv`) and `CommittedInv`. Its `Inv` is only `TypeOK /\ SafetyInv`. |

`APAIndpbft.tla` (an unfinished inductive-invariant harness for Apalache) is not included. `MCpbft.tla`/`MCpbft.cfg` (TLC model overrides with randomized `Sim*` injection) are referenced in the porting notes and were not copied.

## Files added by the InVeil port (not upstream)

| File | Notes |
| --- | --- |
| `smt/PbftSmt.tla` | Names the source's ASSUMEs, the port's added assumptions and the Veil sort facts, for the SMT comparison (`../smt.toml`). |
| `tlc/MC_pbft.tla`, `tlc/MC_n1b0t2c1.cfg`, `tlc/MC_n1b1t2c1.cfg`, `tlc/MC_n4b0t1c1.cfg`, `tlc/MC_n4b1t1c1.cfg`, `tlc/MC_n4b0t1c1v2.cfg` | A deterministic TLC harness for the whole specification (`NextByz`), with bounded `Tstamps` and `Views` and the constraint `ViewBound` on views and view-change messages. |
| `tlc/levels.sh` | Per-depth TLC counts (`-workers 1`). |
| `tlc/counterexample/` | Guided TLC replays of two `OneResultInv` counterexamples on the verbatim `pbft.tla`: 44 steps (`MC_pbft_cex.tla`) and 47 steps (`MC_pbft_cex2.tla`), each with two cfgs; `senders.diff` (`NewView`/`AcceptNewView` count distinct senders), `senders_viewchange.diff` (also `AcceptViewChange`), and `run.sh`, which replays both traces on all three. |
