import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«disruptor-spmc-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem DisruptorSPMC

section
open Classical DisruptorSPMC
open TLA

variable (writer reader slot pcT : Type)
  [Inhabited writer] [Inhabited reader] [Inhabited slot]
  [Inhabited pcT]
  [pcTLabels : pcT_EnumClass pcT]

local notation "OriginalSystem" => relationalTransitionSystem writer reader slot (List
  DisruptorSPMCObservation) pcT

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem DisruptorSpmcChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      TypeOk th s ∧ NoDataRaces th s ∧ NoThrow th s := by
  intro th s reached
  have inv := DisruptorSPMC.HeadCorrect writer reader slot pcT th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, inv.2.1, noThrow⟩

-- Check that DisruptorSpmcChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for DisruptorSPMC.
#chain_audit DisruptorSpmcChainSafety certificate DisruptorSPMC
end
