import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«readers-writers-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem ReadersWriters

section
open Classical ReadersWriters
open TLA

variable (actor : Type)
  [Inhabited actor]

local notation "OriginalSystem" => relationalTransitionSystem actor (List (Waiter actor))

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem ReadersWritersChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      Safety th s ∧ NoThrow th s := by
  intro th s reached
  have inv := ReadersWriters.HeadCorrect actor th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that ReadersWritersChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for ReadersWriters.
#chain_audit ReadersWritersChainSafety certificate ReadersWriters
end
