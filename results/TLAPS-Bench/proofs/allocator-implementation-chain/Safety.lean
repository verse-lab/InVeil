import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«allocator-implementation-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem AllocatorImplementation

section
open Classical AllocatorImplementation

variable (client resource rset requestMap msgT : Type)
  [Inhabited client] [Inhabited resource] [Inhabited rset]
  [Inhabited requestMap] [Inhabited msgT]
  [msgTLabels : msgT_EnumClass msgT]

local notation "OriginalSystem" => relationalTransitionSystem client resource rset requestMap
  msgT

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem AllocatorImplementationChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      TypeInvariant th s ∧ NoThrow th s := by
  intro th s reached
  have inv := AllocatorImplementation.HeadCorrect client resource rset requestMap msgT th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv, noThrow⟩

-- Check that AllocatorImplementationChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for AllocatorImplementation.
#chain_audit AllocatorImplementationChainSafety certificate AllocatorImplementation
end
