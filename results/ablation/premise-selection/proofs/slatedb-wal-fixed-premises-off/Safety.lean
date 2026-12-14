import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.ablation.«premise-selection».proofs.«slatedb-wal-fixed-premises-off».Original
import results.ablation.«premise-selection».proofs.«slatedb-wal-fixed-premises-off».V1
import results.ablation.«premise-selection».proofs.«slatedb-wal-fixed-premises-off».Steps.SlimTheory

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem SlateDBWAL_v0

section
open Classical SlateDBWAL_v0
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
theorem SlatedbWalFixedPremisesOffSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      TypeOK th s ∧ ValidWriters th s ∧ ConsistentMachineData th s ∧
      ManifestRepresentsCommittedLog th s ∧ NoThrow th s := by
  intro th s reached
  letI : SlateDBWAL_v1.slabel_EnumClass slabel := { slabelLabels with }

  -- SlimTheory takes a reachable state of SlateDBWAL_v0 to one of SlateDBWAL_v1.
  have simulation₁ := SlimTheory.simulation writer gcol value manifestMap walMap snapshotMap
    valueSeq historySeq slabel
  obtain ⟨th₁, s₁, reached₁, mapTh₁, mapState₁, coupled₁⟩ :=
    VeilChain.sim_covers simulation₁ (VeilChain.true_invariant _) th s reached

  -- Apply the head certificate and project the requested properties.
  have inv := SlateDBWAL_v1.HeadCorrect writer gcol value manifestMap walMap snapshotMap
    valueSeq historySeq slabel th₁ s₁ reached₁
  have safe₁ : SlimTheory.targetProperty writer gcol value manifestMap walMap snapshotMap
      valueSeq historySeq slabel th₁ s₁ :=
    ⟨inv.1, inv.2.1, inv.2.2.1, inv.2.2.2.1, trivial⟩

  -- Transfer safety from SlateDBWAL_v1 back to SlateDBWAL_v0.
  rw [mapTh₁, mapState₁] at safe₁
  have safe := SlimTheory.propertyTransport writer gcol value manifestMap walMap snapshotMap
    valueSeq historySeq slabel th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    ⟨safe₁, coupled₁⟩

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    ⟨safe.1, safe.2.1, safe.2.2.1, safe.2.2.2.1⟩
  exact ⟨safe.1, safe.2.1, safe.2.2.1, safe.2.2.2.1, noThrow⟩

-- Check that SlatedbWalFixedPremisesOffSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for SlateDBWAL_v1.
#chain_audit SlatedbWalFixedPremisesOffSafety certificate SlateDBWAL_v1
end
