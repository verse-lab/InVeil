import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«ewd998».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem Ewd998EWD998

section
open Classical Ewd998EWD998

variable (node pendingState colorT : Type)
  [Inhabited node] [Inhabited pendingState] [Inhabited colorT]
  [colorTLabels : colorT_EnumClass colorT]

local notation "OriginalSystem" => relationalTransitionSystem node pendingState colorT

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem Ewd998ChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      TerminationDetection th s ∧ NoThrow th s := by
  intro th s reached
  have inv := Ewd998EWD998.HeadCorrect node pendingState colorT th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that Ewd998ChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for Ewd998EWD998.
#chain_audit Ewd998ChainSafety certificate Ewd998EWD998
end
