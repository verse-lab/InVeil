import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«bakery-tlaps-example-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem BakeryBakery

section
open Classical BakeryBakery

variable (pcT proc ticket : Type)
  [Inhabited pcT] [Inhabited proc] [Inhabited ticket]
  [pcTLabels : pcT_EnumClass pcT]

local notation "OriginalSystem" => relationalTransitionSystem pcT proc ticket

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem BakeryTlapsExampleChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      MutualExclusion th s ∧ NoThrow th s := by
  intro th s reached
  have inv := BakeryBakery.HeadCorrect pcT proc ticket th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that BakeryTlapsExampleChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for BakeryBakery.
#chain_audit BakeryTlapsExampleChainSafety certificate BakeryBakery
end
