import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.ablation.«ltl-library».proofs.«hybrid-reliable-broadcast-ltl-no-proof-mode».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem IvyReliableBroadcast

section
open Classical IvyReliableBroadcast

variable (node quorumA quorumB : Type)
  [Inhabited node] [Inhabited quorumA] [Inhabited quorumB]

local notation "OriginalSystem" => relationalTransitionSystem node quorumA quorumB

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem HybridReliableBroadcastLtlNoProofModeSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      Unforgeability th s ∧ NoThrow th s := by
  intro th s reached
  have inv := IvyReliableBroadcast.HeadCorrect node quorumA quorumB th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that HybridReliableBroadcastLtlNoProofModeSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for IvyReliableBroadcast.
#chain_audit HybridReliableBroadcastLtlNoProofModeSafety certificate IvyReliableBroadcast
end
