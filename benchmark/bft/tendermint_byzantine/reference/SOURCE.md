# Source

- **Upstream:** [circlefin/formal-tendermint](https://github.com/circlefin/formal-tendermint), directory `tendermint/tla/`, commit `0d8a39ee3683c6d0472a4030f6fc337648f0dce1`.
- **Author:** Hernán Vanzetto (from the modules' modification history), 2026.
- **License:** Apache-2.0; see [LICENSE](LICENSE).
- **Paper:** E. Buchman, J. Kwon, Z. Milosevic, *The latest gossip on BFT consensus*, arXiv:1807.04938 (Algorithm 1).

| File | Upstream path | Notes |
| --- | --- | --- |
| `TendermintByzantine.tla` | `tendermint/tla/TendermintByzantine.tla` | Verbatim. One height, all rounds; honest validators run the operational algorithm, faulty ones inject any message with their own sender (`FaultyStep`). Quorums are constants with honest-intersection `ASSUME`s. Properties `Agreement` and `Validity`. It `EXTENDS TLAPS` but contains no proof. |
| `TendermintByzantineMC.tla`, `TendermintByzantineMC.cfg` | `tendermint/tla/TendermintByzantineMC.tla`, `.cfg` | Verbatim. Upstream's TLC model. It checks a restricted `MCNext` (faulty messages at round 0 only) under value symmetry, so it is not the state-count reference; see `tlc/`. |

`TendermintByzantine` is one level of a refinement chain (`TendermintVoting`, `TendermintOperational`, `TendermintByzantine`, `TendermintPartialSync`). Not included, and not read for the port:

- `TendermintByzantineRefinement.tla`: the refinement mapping onto `TendermintOperational` and its proof.
- `TendermintVotingProofs.tla`, and the other `*Refinement*` and `*Termination*` modules: proofs.
- `agreement.md`, `termination.md`, and the directory's `README.md`: prose about the proofs.

The spec module itself instantiates no other module, so nothing had to be removed from it. Its comments describe the fault model and quorum axioms; the port follows the definitions only.

## Files added by the InVeil port (not upstream)

| File | Notes |
| --- | --- |
| `smt/TendermintByzantineSmt.tla` | The port's round bound, the Veil sort facts and the bounded actions, for the SMT comparison (`../smt.toml`). |
| `tlc/MC_TendermintByzantine.tla`, `tlc/MC_n2f0r1.cfg`, `tlc/MC_n2f1r1.cfg`, `tlc/MC_n4f1r0.cfg`, `tlc/MC_n4f1r0b.cfg`, `tlc/MC_n4f1r0v1.cfg`, `tlc/MC_n4f1r1.cfg` | A deterministic TLC harness for the spec's own `Next` (the full `FaultyStep`), with `Nat` bounded by `MaxRound` and the state constraint `RoundBound`. |
| `tlc/levels.sh` | Per-depth TLC counts (`-workers 1`). |
