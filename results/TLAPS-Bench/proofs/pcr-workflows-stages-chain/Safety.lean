import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«pcr-workflows-stages-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem GlowingRaccoonStages

section
open Classical GlowingRaccoonStages

variable (teeT stageT : Type)
  [Inhabited teeT] [Inhabited stageT]
  [teeTLabels : teeT_EnumClass teeT]
  [stageTLabels : stageT_EnumClass stageT]

local notation "OriginalSystem" => relationalTransitionSystem teeT stageT

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem PcrWorkflowsStagesChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      TypeOK th s ∧ NoThrow th s := by
  intro th s reached
  have inv := GlowingRaccoonStages.HeadCorrect teeT stageT th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that PcrWorkflowsStagesChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for GlowingRaccoonStages.
#chain_audit PcrWorkflowsStagesChainSafety certificate GlowingRaccoonStages
end
