# Source

- **Upstream:** [nspcc-dev/dbft](https://github.com/nspcc-dev/dbft), directory `formal-models/dbft/`, commit `3baff19bed01379919535c7f1193c2e1c0e11217`.
- **Authors:** NeoSPCC (the module's modification history names anna and rik), 2022–2023.
- **License:** MIT; see [LICENSE](LICENSE) (upstream `LICENSE.md`).
- **Protocol:** dBFT 2.0, the consensus of the Neo blockchain. Upstream's `formal-models/README.md` describes the model ("Basic dBFT 2.0 model") and its variants.

| File | Upstream path | Notes |
| --- | --- | --- |
| `dbft.tla` | `formal-models/dbft/dbft.tla` | Verbatim. One block's acceptance by the nodes `RM`, sharing the message pool `msgs`; nodes in `RMFault` may become faulty and send any message, nodes in `RMDead` may die. Safety invariants `InvTwoBlocksAccepted` and `InvFaultNodesCount`, the type invariant `TypeOK`, and the liveness property `TerminationRequirement` under `WF_vars(Next)`. |
| `dbft___AllGoodModel.launch` | `formal-models/dbft/dbft___AllGoodModel.launch` | Verbatim. The TLA+ Toolbox model `AllGoodModel`: `RM = {0, 1, 2, 3}`, `RMFault = RMDead = {}`, `MaxView = 1`, specification `Spec`, state constraint `MaxViewConstraint`, invariants `TypeOK`, `InvTwoBlocksAccepted`, `InvFaultNodesCount`, property `Liveness`, deadlock checking on. Upstream has no `.cfg`. |

The directory holds no proof; nothing was excluded. Parts of the module the port does not use:

- `Fairness`, `Spec`, `TerminationRequirement` and `Liveness`: the package is the safety package (`Init`, `Next`, the two invariants). dBFT 2.0 is known upstream to violate `TerminationRequirement` (the README's liveness lock, neo-project/neo-modules#792), which the dBFT 2.1 models fix.
- `TypeOK`: a type invariant. Its content is the sorts of the Veil state, except `view \in Nat`, which the index sort `vw` gives (views `0..MaxView`).
- `RMStates`, `Messages`: used only by `TypeOK`.

## Files added by the InVeil port (not upstream)

| File | Notes |
| --- | --- |
| `smt/DbftSmt.tla` | The source's unnamed `ASSUME` named, the port's added assumption `RM = 0..N-1`, the Veil sort facts and the two view-changing actions bounded by `MaxView`, for the SMT comparison (`../smt.toml`). |
| `tlc/MC_dbft.tla`, `tlc/MC_*.cfg` | A TLC harness for the source's own `Init`, `Next` and `MaxViewConstraint`: `MC_n4v1.cfg` is the launch model's constants; the others add faulty (`RMFault`) and dead (`RMDead`) nodes or `MaxView = 2`. |
| `tlc/levels.sh` | Per-depth TLC counts (`-workers 1`). |
