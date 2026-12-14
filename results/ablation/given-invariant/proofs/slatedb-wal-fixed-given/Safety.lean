import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.ablation.«given-invariant».proofs.«slatedb-wal-fixed-given».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem SlateDBWAL

section
open Classical SlateDBWAL
open TLA

variable (writer gcol value manifestMap walMap snapshotMap valueSeq historySeq slabel : Type)
  [Inhabited writer] [Inhabited gcol] [Inhabited value]
  [Inhabited manifestMap] [Inhabited walMap] [Inhabited snapshotMap]
  [Inhabited valueSeq] [Inhabited historySeq] [Inhabited slabel]
  [TLA.TSeq (Int × value) historySeq]
  [TLA.TSeq value valueSeq]
  [TLA.FinMap Int valueSeq snapshotMap]
  [TLA.FinMap Int ManifestReading manifestMap]
  [slabelLabels : slabel_EnumClass slabel]

local notation "OriginalSystem" => relationalTransitionSystem writer gcol value manifestMap
  walMap snapshotMap valueSeq historySeq slabel

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem SlatedbWalFixedGivenSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      TypeOK th s ∧ ValidWriters th s ∧ ConsistentMachineData th s ∧
      ManifestRepresentsCommittedLog th s ∧ NoThrow th s := by
  intro th s reached
  have inv := SlateDBWAL.HeadCorrect writer gcol value manifestMap walMap snapshotMap valueSeq historySeq slabel th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, inv.2.1, inv.2.2.1, inv.2.2.2.1, noThrow⟩

-- Check that SlatedbWalFixedGivenSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for SlateDBWAL.
#chain_audit SlatedbWalFixedGivenSafety certificate SlateDBWAL
end
