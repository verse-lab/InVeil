import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«barriers-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem BarriersBarriers

section
open Classical BarriersBarriers
open TLA

variable (pcT proc procSet : Type)
  [Inhabited pcT] [Inhabited proc] [Inhabited procSet]
  [TLA.FinSet proc procSet]
  [pcTLabels : pcT_EnumClass pcT]

local notation "OriginalSystem" => relationalTransitionSystem pcT proc procSet

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem BarriersChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      Gate1Bounds th s ∧ Gate2Bounds th s ∧ RendezvousCount th s ∧ Gate1HasLeavingProcess th s ∧
      Gate2HasLeavingProcess th s ∧ OneGateClosed th s ∧ EarlyExcludesLate th s ∧
      LateExcludesEarly th s ∧ Gate1AtMostPhaseSize th s ∧ Gate1ClosedInEarlyPhase th s ∧ AtA4
      th s ∧ Gate2AtMostPhaseSize th s ∧ Gate2ClosedInLatePhase th s ∧ AtA10 th s ∧ FlushInv th
      s ∧ NoThrow th s := by
  intro th s reached
  have inv := BarriersBarriers.HeadCorrect pcT proc procSet th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, inv.2.1, inv.2.2.1, inv.2.2.2.1, inv.2.2.2.2.1, inv.2.2.2.2.2.1, inv.2.2.2.2.2.2.1, inv.2.2.2.2.2.2.2.1, inv.2.2.2.2.2.2.2.2.1, inv.2.2.2.2.2.2.2.2.2.1, inv.2.2.2.2.2.2.2.2.2.2.1, inv.2.2.2.2.2.2.2.2.2.2.2.1, inv.2.2.2.2.2.2.2.2.2.2.2.2.1, inv.2.2.2.2.2.2.2.2.2.2.2.2.2.1, inv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, noThrow⟩

-- Check that BarriersChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for BarriersBarriers.
#chain_audit BarriersChainSafety certificate BarriersBarriers
end
