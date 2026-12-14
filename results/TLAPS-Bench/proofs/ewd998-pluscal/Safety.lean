import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«ewd998-pluscal».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem Ewd998EWD998PCal

section
open Classical Ewd998EWD998PCal

variable (node tokenBag colorT : Type)
  [Inhabited node] [Inhabited tokenBag] [Inhabited colorT]
  [colorTLabels : colorT_EnumClass colorT]

local notation "OriginalSystem" => relationalTransitionSystem node tokenBag colorT

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem Ewd998PluscalChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      PCalTypeOK th s ∧ NoThrow th s := by
  intro th s reached
  have inv := Ewd998EWD998PCal.HeadCorrect node tokenBag colorT th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv, noThrow⟩

-- Check that Ewd998PluscalChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for Ewd998EWD998PCal.
#chain_audit Ewd998PluscalChainSafety certificate Ewd998EWD998PCal
end
