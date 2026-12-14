import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«misra-reachability-sequential-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem MisraReachable

section
open Classical MisraReachable

variable (node pcT : Type)
  [Inhabited node] [Inhabited pcT]
  [pcTLabels : pcT_EnumClass pcT]

local notation "OriginalSystem" => relationalTransitionSystem node pcT

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem MisraReachabilitySequentialChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      DoneMarkedReachable th s ∧ NoThrow th s := by
  intro th s reached
  have inv := MisraReachable.HeadCorrect node pcT th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that MisraReachabilitySequentialChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for MisraReachable.
#chain_audit MisraReachabilitySequentialChainSafety certificate MisraReachable
end
