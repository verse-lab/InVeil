import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«pcr-workflows-clean-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem GlowingRaccoonClean

section
open Classical GlowingRaccoonClean

variable (teeT : Type)
  [Inhabited teeT]
  [teeTLabels : teeT_EnumClass teeT]

local notation "OriginalSystem" => relationalTransitionSystem teeT

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem PcrWorkflowsCleanChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      primerPositive th s ∧ preservationInvariant th s ∧ NoThrow th s := by
  intro th s reached
  have inv := GlowingRaccoonClean.HeadCorrect teeT th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, inv.2.1, noThrow⟩

-- Check that PcrWorkflowsCleanChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for GlowingRaccoonClean.
#chain_audit PcrWorkflowsCleanChainSafety certificate GlowingRaccoonClean
end
