import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«two-phase-commit-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem TwoPhase

section
open Classical TwoPhase

variable (rm rmStateT tmStateT : Type)
  [Inhabited rm] [Inhabited rmStateT] [Inhabited tmStateT]
  [rmStateTLabels : rmStateT_EnumClass rmStateT]
  [tmStateTLabels : tmStateT_EnumClass tmStateT]

local notation "OriginalSystem" => relationalTransitionSystem rm rmStateT tmStateT

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem TwoPhaseCommitChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      TCConsistent th s ∧ NoThrow th s := by
  intro th s reached
  have inv := TwoPhase.HeadCorrect rm rmStateT tmStateT th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that TwoPhaseCommitChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for TwoPhase.
#chain_audit TwoPhaseCommitChainSafety certificate TwoPhase
end
