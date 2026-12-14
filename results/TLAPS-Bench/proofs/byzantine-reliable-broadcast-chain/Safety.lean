import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«byzantine-reliable-broadcast-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem BcastByz

section
open Classical BcastByz
open TLA

variable (proc pcT : Type)
  [Inhabited proc] [Inhabited pcT]
  [pcTLabels : pcT_EnumClass pcT]

local notation "OriginalSystem" => relationalTransitionSystem proc (Finset proc) pcT

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem ByzantineReliableBroadcastChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      FCConstraints_TypeOK_SpecNoBcast th s ∧ Unforg th s ∧ NoThrow th s := by
  intro th s reached
  have inv := BcastByz.HeadCorrect proc pcT th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, inv.2.1, noThrow⟩

-- Check that ByzantineReliableBroadcastChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for BcastByz.
#chain_audit ByzantineReliableBroadcastChainSafety certificate BcastByz
end
