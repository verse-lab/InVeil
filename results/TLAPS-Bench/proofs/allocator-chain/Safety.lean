import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«allocator-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem Allocator

section
open Classical Allocator

variable (client resource : Type)
  [Inhabited client] [Inhabited resource]

local notation "OriginalSystem" => relationalTransitionSystem client resource

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem AllocatorChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      TypeInvariant th s ∧ Mutex th s ∧ NoThrow th s := by
  intro th s reached
  have inv := Allocator.HeadCorrect client resource th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, inv.2.1, noThrow⟩

-- Check that AllocatorChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for Allocator.
#chain_audit AllocatorChainSafety certificate Allocator
end
