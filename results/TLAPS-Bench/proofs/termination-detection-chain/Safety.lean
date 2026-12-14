import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«termination-detection-chain».Original
import results.«TLAPS-Bench».proofs.«termination-detection-chain».V1
import results.«TLAPS-Bench».proofs.«termination-detection-chain».Steps.ActivationOrder

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem Termination_v0

section
open Classical Termination_v0

variable (proc : Type)
  [Inhabited proc]

local notation "OriginalSystem" => relationalTransitionSystem proc

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem TerminationDetectionChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      Safety th s ∧ NoThrow th s := by
  intro th s reached

  -- ActivationOrder takes a reachable state of Termination_v0 to one of Termination_v1.
  obtain ⟨th₁, s₁, reached₁, eraseTh₁, eraseState₁⟩ :=
    ActivationOrder.covers proc th s reached

  -- Apply the head certificate and project the requested properties.
  have inv := Termination_v1.HeadCorrect proc th₁ s₁ reached₁
  have safe₁ : ActivationOrder.targetProperty proc th₁ s₁ :=
    ⟨inv.1, trivial⟩

  -- Transfer safety from Termination_v1 back to Termination_v0.
  have safe := ActivationOrder.propertyTransport proc th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    ⟨th₁, s₁, eraseTh₁, eraseState₁, safe₁⟩

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    safe.1
  exact ⟨safe.1, noThrow⟩

-- Check that TerminationDetectionChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for Termination_v1.
#chain_audit TerminationDetectionChainSafety certificate Termination_v1
end
