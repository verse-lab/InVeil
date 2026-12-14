import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«ewd998-asynchronous-detection».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem Ewd998AsyncTerminationDetection

section
open Classical Ewd998AsyncTerminationDetection

variable (node : Type)
  [Inhabited node]

local notation "OriginalSystem" => relationalTransitionSystem node

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem Ewd998AsynchronousDetectionChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      Safe th s ∧ Quiescence th s ∧ NoThrow th s := by
  intro th s reached
  have inv := Ewd998AsyncTerminationDetection.HeadCorrect node th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, inv.2, noThrow⟩

-- Check that Ewd998AsynchronousDetectionChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for Ewd998AsyncTerminationDetection.
#chain_audit Ewd998AsynchronousDetectionChainSafety certificate Ewd998AsyncTerminationDetection
end
