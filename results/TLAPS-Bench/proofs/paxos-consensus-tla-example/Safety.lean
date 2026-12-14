import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«paxos-consensus-tla-example».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem TlaplusPaxosConsensus

section
open Classical TlaplusPaxosConsensus

variable (value : Type)
  [Inhabited value]

local notation "OriginalSystem" => relationalTransitionSystem value

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem PaxosConsensusTlaExampleChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      Inv th s ∧ NoThrow th s := by
  intro th s reached
  have inv := TlaplusPaxosConsensus.HeadCorrect value th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv, noThrow⟩

-- Check that PaxosConsensusTlaExampleChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for TlaplusPaxosConsensus.
#chain_audit PaxosConsensusTlaExampleChainSafety certificate TlaplusPaxosConsensus
end
