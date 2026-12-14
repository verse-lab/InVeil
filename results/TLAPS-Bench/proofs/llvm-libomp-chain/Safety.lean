import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«llvm-libomp-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem libomp

section
open Classical libomp
open TLA

variable (thread task sval pcT threadStateT taskPhaseT : Type)
  [Inhabited thread] [Inhabited task] [Inhabited sval]
  [Inhabited pcT] [Inhabited threadStateT] [Inhabited taskPhaseT]
  [pcTLabels : pcT_EnumClass pcT]
  [threadStateTLabels : threadStateT_EnumClass threadStateT]
  [taskPhaseTLabels : taskPhaseT_EnumClass taskPhaseT]

local notation "OriginalSystem" => relationalTransitionSystem thread task sval (Finset task) pcT
  threadStateT taskPhaseT

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem LlvmLibompChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      ParityConsistency th s ∧ ParityRestoredAfterCancel th s ∧ ActiveTasksImplyActiveTeam th s
      ∧ NoQueuedTasksAfterDeactivation th s ∧ NoThrow th s := by
  intro th s reached
  have inv := libomp.HeadCorrect thread task sval pcT threadStateT taskPhaseT th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.2.1, inv.2.2.1, inv.2.2.2.1, inv.2.2.2.2.1, noThrow⟩

-- Check that LlvmLibompChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for libomp.
#chain_audit LlvmLibompChainSafety certificate libomp
end
