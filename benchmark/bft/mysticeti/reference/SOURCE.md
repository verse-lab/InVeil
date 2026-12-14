# Source

gdanezis/lean-dag, <https://github.com/gdanezis/lean-dag>, commit
`48aa36cc90afdf41b5cd64b92ebd5d2676a0c8fa` (the commit `48aa36c` cited by *Dugong: Composing
Uncertified DAG Consensus*, arXiv:2611.27473; the repository's HEAD on 2026-12-05), MIT license,
Lean `v4.32.2`, Mathlib `v4.32.2`. Nothing is copied from it into this package.

Definitions and statements the port reads (no proof was used):

- `LeanDag/Common/Validators.lean`: `Faults`, `quorumCard`, `Correct`.
- `LeanDag/Common/Block.lean`: `Block`, `creatorsOf`, `ValidWrt`.
- `LeanDag/Common/BlockRecord.lean`: `BlockRecord` (`ids`, `block`, `complete`, `valid`,
  `no_equivocation`), `BlockRecord.View` (`ids`, `subset_ids`, `complete`).
- `LeanDag/Common/BlockDag.lean`: `BlockUniverse`, `View`.
- `LeanDag/Common/Slots.lean`: `Slots`, `Slots.uniformSingle`.
- `LeanDag/Common/Support.lean`: `blocksAt`, `IsVote`, `votesFor`, `omissionsOf`, `heldAuthors`,
  `HoldsAtLeast`, `carriedVotes`, `CarriesVotes`, `certificatesAt`.
- `LeanDag/Common/Leader.lean`: `IsLeaderBlock`, `slotBlamers`.
- `LeanDag/Common/Causality.lean`, `CausalHistory.lean`, `History.lean`: `ReachesFrom`, `Reaches`,
  `LinkedVia`, `history`.
- `LeanDag/Common/Rules.lean`: `certCommit`, `blameSkip`, `certifiedLink`.
- `LeanDag/Common/Anchored.lean`: `EligibleAt`, `AnchoredRule`, `RungEmpty`, `Least`,
  `AnchoredRule.Decided`.
- `LeanDag/Mysticeti/Model/Rule.lean`, `Model/Validity.lean`: `votesIn`, `Certifies`,
  `certificates`, `DirectCommitIn`, `DirectSkipSlotIn`, `CertifiedIn`, `coreAnchored`, `Decided`.
- `LeanDag/Properties/Agree.lean`: `Agree`; `LeanDag/Mysticeti/Properties.lean`: `mysticetiRule`.
- For the differential test only: `LeanDag/Scheme/Model/TryDecide.lean` (`decisionAt`),
  `Scheme/Model/LeastSel.lean` (`leastSel`), `Scheme/Model/Params.lean` (`Params.mysticeti`), and
  the statements `Scheme/Equiv/Statement.lean` (`MysticetiRow`) and `Scheme/Loop/Statement.lean`
  (`Sound`, `Complete`), and lean-dag's test model `LeanDagTest/Mysticeti/Model.lean` (`U7`, `V7`).
