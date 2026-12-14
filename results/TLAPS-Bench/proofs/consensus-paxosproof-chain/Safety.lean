import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«consensus-paxosproof-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem ConsensusPaxosProof

section
open Classical ConsensusPaxosProof

variable (value acceptor quorum ballot : Type)
  [Inhabited value] [Inhabited acceptor] [Inhabited quorum]
  [Inhabited ballot]

local notation "OriginalSystem" => relationalTransitionSystem value acceptor quorum ballot

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem ConsensusPaxosproofChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      StructOK1 th s ∧ NoThrow th s := by
  intro th s reached
  have inv := ConsensusPaxosProof.HeadCorrect value acceptor quorum ballot th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that ConsensusPaxosproofChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for ConsensusPaxosProof.
#chain_audit ConsensusPaxosproofChainSafety certificate ConsensusPaxosProof
end
