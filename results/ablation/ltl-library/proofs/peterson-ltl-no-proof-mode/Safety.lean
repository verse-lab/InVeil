import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.ablation.«ltl-library».proofs.«peterson-ltl-no-proof-mode».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem PetersonPeterson

section
open Classical PetersonPeterson

variable (proc pcT : Type)
  [Inhabited proc] [Inhabited pcT]
  [procLabels : proc_EnumClass proc]
  [pcTLabels : pcT_EnumClass pcT]

local notation "OriginalSystem" => relationalTransitionSystem proc pcT

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem PetersonLtlNoProofModeSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      MutualExclusion th s ∧ NoThrow th s := by
  intro th s reached
  have inv := PetersonPeterson.HeadCorrect proc pcT th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that PetersonLtlNoProofModeSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for PetersonPeterson.
#chain_audit PetersonLtlNoProofModeSafety certificate PetersonPeterson
end
