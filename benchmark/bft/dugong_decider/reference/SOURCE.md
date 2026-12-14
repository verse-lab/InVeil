# Source

gdanezis/lean-dag, <https://github.com/gdanezis/lean-dag>, commit
`48aa36cc90afdf41b5cd64b92ebd5d2676a0c8fa` (the commit `48aa36c` cited by *Dugong: Composing
Uncertified DAG Consensus*, arXiv:2611.27473), MIT license, Lean `v4.32.2`, Mathlib `v4.32.2`.
Nothing is copied from it into this package. The rows of Table 1 in `Support.lean` (`Params.*`) are
the table of the paper; the differential test checks them against lean-dag's `Params` rows.

Definitions and theorem statements the port reads (no proof was used):

- `LeanDag/Scheme/Sufficiency/Statement.lean`: `CoveredAgree` (the target statement).
- `LeanDag/Scheme/Model/Params.lean`: `Params`, the rows, `TwoRound`, `ThreeRound`,
  `TwoRoundCrash`, `ThreeRoundCrash`, `Covered`, `CertFits`, `Live`, `PSRow`.
- `LeanDag/Scheme/Model/Rule.lean`: `VoteSel` (`sel`, `below`, `sound`, `complete`),
  `VoteSel.Votes`, `Params.Tolerates`, `Params.voteOffset`, `IsCert`, `certsAt`, `linkCerts`,
  `blamersAt`, `schemeAnchored`.
- `LeanDag/Scheme/Model/VotedBlock.lean`: `votedBlockUpto`, `votedBlock` (the depth-first vote).
- `LeanDag/Scheme/Model/LeastSel.lean`: `slotIn`, `leastOf`, `leastSel`.
- `LeanDag/Scheme/Model/TryDecide.lean`: `candidatesIn`, `tryDirect`, `tryIndirect`, `decideSlot`,
  `scan`, `decisionAt`.
- `LeanDag/Scheme/Safety/Statement.lean`: `VotedBlockIsVote`.
- `LeanDag/Scheme/Loop/Statement.lean`: `Sound`, `Complete`, `PrefixComparable` (statements).
- `LeanDag/Common/BlockRecord.lean`: `Validity`, `BlockRecord` (`ids`, `block`, `complete`, `valid`,
  `no_equivocation`), `BlockRecord.View`, `Validity.Mechanised`, `Validity.Quorate`, `Clause`,
  `ValidAt`, `Clause.none`, `ValidAt.decidable`.
- `LeanDag/Common/Block.lean`: `Block`, `creatorsOf`, `creators`.
- `LeanDag/Common/Slots.lean`: `Slots`, `Slots.uniform`, `Slots.uniformSingle`.
- `LeanDag/Common/History.lean`, `Common/Causality.lean`: `historyUpto`, `history`,
  `historyUptoFrom`, `historyFrom`.
- `LeanDag/Common/Support.lean`: `blocksAt`, `heldAuthors`, `HoldsAtLeast`, `carriedVotes`,
  `CarriesVotes`.
- `LeanDag/Common/Leader.lean`: `IsLeaderBlock`.
- `LeanDag/Common/Anchored.lean`: `EligibleAt`, `AnchoredRule`, `RungEmpty`, `Least`,
  `AnchoredRule.Decided`.
- `LeanDag/Common/Anchored/Band.lean`: `AnchoredRule.toDagRule`.
- `LeanDag/Properties/Agree.lean`: `Agree`.
- For the differential test only: `LeanDag/Scheme/Helpers/VotedBlock.lean` (`votedBlockSel`, its
  signature), and the theorem names `Sufficiency.coveredAgree`, `Safety.votedBlockIsVote`,
  `Loop.sound`, `Loop.complete` (for `#print axioms`).

The paper's Sections 2 and 3 (Algorithm 1, the six parameters, Table 1, the safety inequalities)
were read for orientation.
