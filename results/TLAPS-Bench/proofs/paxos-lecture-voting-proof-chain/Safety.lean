import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«paxos-lecture-voting-proof-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem PaxosTuringVotingTheorems

section
open Classical PaxosTuringVotingTheorems

variable (value acceptor quorum ballot : Type)
  [Inhabited value] [Inhabited acceptor] [Inhabited quorum]
  [Inhabited ballot]

local notation "OriginalSystem" => relationalTransitionSystem value acceptor quorum ballot

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem PaxosLectureVotingProofChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      AllSafeAtZero_T th s ∧ ChoosableThm_T th s ∧ ShowsSafety_T th s ∧ NoThrow th s := by
  intro th s reached
  have inv := PaxosTuringVotingTheorems.HeadCorrect value acceptor quorum ballot th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, inv.2.1, inv.2.2.1, noThrow⟩

-- Check that PaxosLectureVotingProofChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for PaxosTuringVotingTheorems.
#chain_audit PaxosLectureVotingProofChainSafety certificate PaxosTuringVotingTheorems
end
