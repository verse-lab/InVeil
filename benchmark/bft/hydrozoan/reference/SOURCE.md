# Source

The Hydrozoan formalisation: <https://github.com/asonnino/mysticeti>, directory `lean/`, commit
`ff467f442d23d63f7b7fb0873cdbbdadf1d47b3f`, licensed Apache-2.0 (the repository's `LICENSE`).
Lean `v4.33.0`, Mathlib `v4.33.0` (its `lean-toolchain` and `lakefile.toml`).

Nothing from the source is copied into this package: the files below are cited, not reproduced.

## Files read for the port

- `lean/Hydrozoan/Model/Faults.lean`: replicas, the hybrid fault model (`Faults`: `f`, `c`, `k`,
  `byzantine`, `crashed` and their bounds), the thresholds `p`, `q`, `qFast`, `qCert`, `qSlow`,
  `qWeak`, and the pools `Correct`, `NonByzantine`.
- `lean/Hydrozoan/Model/Block.lean`: `Block` (round, author, parents), `authorsOf`, `authors`,
  `ValidWrt`.
- `lean/Hydrozoan/Model/BlockUniverse.lean`: `BlockUniverse` (`ids`, `block`, `complete`, `valid`,
  `no_equivocation`).
- `lean/Hydrozoan/Model/View.lean`: `View` (`ids`, `subset_ids`, `complete`).
- `lean/Hydrozoan/Model/CausalHistory.lean`: `RefStep`, `Reaches`.
- `lean/Hydrozoan/Model/Slots.lean`: `Slots` (`slotRound`, `leader`, `mono`, `unbounded`, `keyed`),
  `votingRound`, `decisionRound`, `IsLeaderBlock`.
- `lean/Hydrozoan/Model/DirectRules.lean`: `blocksAt`, `IsVote`, `voteBlocks`, `IsCertificate`,
  `supporters`, `FastCommit`, `certificates`, `certifiers`, `SlowCommit`, `blames`, `SkippedLeader`,
  and their view-relative forms `supportersInView`, `FastCommitInView`, `certificatesInView`,
  `certifiersInView`, `SlowCommitInView`, `blamesInView`, `SkippedLeaderInView`.
- `lean/Hydrozoan/Model/IndirectRules.lean`: `EligibleAsAnchor`, `CertifiedIn`, `WeakLinked`.
- `lean/Hydrozoan/Model/Decided.lean`: the decision relation `Decided` (six constructors).
- `lean/Hydrozoan/SlotAgreement/Statement.lean`: `DecidedUnique`, the goal.
- `lean/Hydrozoan/PrefixAgreement/Statement.lean`, `lean/Hydrozoan/DirectSafety/Statement.lean`,
  `lean/Hydrozoan/Grounding/Statement.lean`: read to decide which claims to port
  (PORTING_NOTES.md, "Goals").
- `lean/HydrozoanTest/`: the source's witness models, read to check that its rules decide slots.
- `lean/README.md`.

`Model/Liveness.lean` and the liveness statements (`DirectLiveness`, `IndirectLiveness`,
`EventualDecision`, `ThresholdArithmetic`) are out of scope.

## Files not used

The proofs (`lean/Hydrozoan/*/Proof.lean`) and the generated helpers (`lean/Hydrozoan/Helpers/`)
were not fetched and not read. The Hydrozoan paper was not read.

[gdanezis/lean-dag](https://github.com/gdanezis/lean-dag) holds an older copy of this
formalisation (`LeanDag/Hydrozoan/`); it was not used.
