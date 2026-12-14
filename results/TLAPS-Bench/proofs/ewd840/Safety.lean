import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«ewd840».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem Ewd840Proof

section
open Classical Ewd840Proof

variable (node colorT : Type)
  [Inhabited node] [Inhabited colorT]
  [colorTLabels : colorT_EnumClass colorT]

local notation "OriginalSystem" => relationalTransitionSystem node colorT

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem Ewd840ChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      TerminationDetection th s ∧ NoThrow th s := by
  intro th s reached
  have inv := Ewd840Proof.HeadCorrect node colorT th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that Ewd840ChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for Ewd840Proof.
#chain_audit Ewd840ChainSafety certificate Ewd840Proof
end
