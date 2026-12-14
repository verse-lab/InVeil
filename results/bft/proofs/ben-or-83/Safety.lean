import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.bft.proofs.«ben-or-83».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem BenOr83

section
open Classical BenOr83
open TLA

variable (replica val roundIdx STEP : Type)
  [Inhabited replica] [Inhabited val] [Inhabited roundIdx]
  [Inhabited STEP]
  [STEPLabels : STEP_EnumClass STEP]

local notation "OriginalSystem" => relationalTransitionSystem replica (Finset replica) val
  roundIdx STEP

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem BFTBenOr83Safety :
    ∀ th s, (OriginalSystem).reachable th s →
      AgreementInv th s ∧ NoThrow th s := by
  intro th s reached
  have inv := BenOr83.HeadCorrect replica val roundIdx STEP th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that BFTBenOr83Safety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for BenOr83.
#chain_audit BFTBenOr83Safety certificate BenOr83
end
