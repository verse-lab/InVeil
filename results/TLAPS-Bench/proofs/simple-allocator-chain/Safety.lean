import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«simple-allocator-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem SimpleAllocator

section
open Classical SimpleAllocator

variable (client resource : Type)
  [Inhabited client] [Inhabited resource]

local notation "OriginalSystem" => relationalTransitionSystem client resource

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem SimpleAllocatorChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      ResourceMutex th s ∧ NoThrow th s := by
  intro th s reached
  have inv := SimpleAllocator.HeadCorrect client resource th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that SimpleAllocatorChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for SimpleAllocator.
#chain_audit SimpleAllocatorChainSafety certificate SimpleAllocator
end
