import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«scheduling-allocator-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem SchedulingAllocator

section
open Classical SchedulingAllocator
open TLA

variable (client resource requests : Type)
  [Inhabited client] [Inhabited resource] [Inhabited requests]

local notation "OriginalSystem" => relationalTransitionSystem client resource (Finset resource)
  requests (List client)

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem SchedulingAllocatorChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      ResourceMutex th s ∧ NoThrow th s := by
  intro th s reached
  have inv := SchedulingAllocator.HeadCorrect client resource requests th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that SchedulingAllocatorChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for SchedulingAllocator.
#chain_audit SchedulingAllocatorChainSafety certificate SchedulingAllocator
end
