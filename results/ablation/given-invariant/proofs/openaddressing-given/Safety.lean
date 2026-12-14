import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.ablation.«given-invariant».proofs.«openaddressing-given».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem OpenAddress

section
open Classical OpenAddress
open TLA

variable (writer pcT : Type)
  [Inhabited writer] [Inhabited pcT]
  [pcTLabels : pcT_EnumClass pcT]

local notation "OriginalSystem" => relationalTransitionSystem writer (List Int) pcT

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem OpenaddressingGivenSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      CompleteAsSafety th s ∧ Consistent th s ∧ Contains th s ∧ Duplicates th s ∧ Sorted th s ∧
      NoThrow th s := by
  intro th s reached
  have inv := OpenAddress.HeadCorrect writer pcT th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, inv.2.1, inv.2.2.1, inv.2.2.2.1, inv.2.2.2.2.1, noThrow⟩

-- Check that OpenaddressingGivenSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for OpenAddress.
#chain_audit OpenaddressingGivenSafety certificate OpenAddress
end
