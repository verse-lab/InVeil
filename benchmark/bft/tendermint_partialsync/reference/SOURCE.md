# Source

- **Upstream:** [circlefin/formal-tendermint](https://github.com/circlefin/formal-tendermint), directory `tendermint/tla/`, commit `0d8a39ee3683c6d0472a4030f6fc337648f0dce1`.
- **Author:** Hernán Vanzetto (from the modules' modification history), 2026.
- **License:** Apache-2.0; see [LICENSE](LICENSE).
- **Paper:** E. Buchman, J. Kwon, Z. Milosevic, *The latest gossip on BFT consensus*, arXiv:1807.04938 (Algorithm 1).

| File | Upstream path | Notes |
| --- | --- | --- |
| `TendermintPartialSync.tla` | `tendermint/tla/TendermintPartialSync.tla` | Verbatim. One height, all rounds, with a global clock `now`, per-validator timers, partial synchrony (`Delta`, `GST`), per-validator received sets `rcvd`, and faulty validators that activate messages (`FaultyStep`). Quorums are defined by cardinality from `f` (`|Validators| = 3f + 1`). Properties `Agreement`, `Validity` (safety) and `Termination` (liveness, under `Fairness`). It `EXTENDS TLAPS` but contains no proof. |
| `TendermintPartialSyncMC.tla`, `TendermintPartialSyncMC.cfg` | `tendermint/tla/TendermintPartialSyncMC.tla`, `.cfg` | Verbatim. Upstream's TLC model of the liveness spec `MCLiveSpec` (no `FaultyStep`, `Faulty = {}`, one value). It is not the state-count reference; see `tlc/`. |

`TendermintPartialSync` is the bottom of a refinement chain (`TendermintVoting`, `TendermintOperational`, `TendermintByzantine`, `TendermintPartialSync`). Not included, and not read for the port:

- `TendermintPartialSyncRefinement.tla` and the other `*Refinement*` modules: refinement mappings and their proofs.
- `*Termination*` modules and `*Proofs*` modules: proofs.
- `agreement.md`, `termination.md`, and the directory's `README.md`: prose about the proofs.

The spec module itself instantiates no other module, so nothing had to be removed from it. Parts of the module the port does not use:

- `Termination`, `TerminationConditions`, `EveryHonestProposesAgain`, `Fairness` and `Spec`'s fairness conjunct: the package is the safety package (`Init`, `Next`, `Agreement`, `Validity`). PORTING_NOTES.md describes how a liveness package would be set up.
- `OnPrevoteQuorumValueFirstTimeAt(p, prop)`: defined but not used by `Next`.
- `TypeOK`: not a top-level property of the source's specification (`Agreement` and `Validity` are the safety properties).
- The comments on the proofs (the timing conditions of Lemma 5, `Lemma5Timeouts`, `EmptyFrontierDeadlineOk`).

## Files added by the InVeil port (not upstream)

| File | Notes |
| --- | --- |
| `smt/TendermintPartialSyncSmt.tla` | The port's round bound, the Veil sort facts and the bounded actions, for the SMT comparison (`../smt.toml`). |
| `tlc/MC_TendermintPartialSync.tla`, `tlc/MC_*.cfg` | A deterministic TLC harness for the spec's own `Init` and `Next` (with `FaultyStep`), with `Rounds` bounded by `MaxRound`, `Nat` by `NatMax`, and the state constraints `RoundBound` and `ClockBound`. |
| `tlc/levels.sh` | Per-depth TLC counts (`-workers 1`). |
