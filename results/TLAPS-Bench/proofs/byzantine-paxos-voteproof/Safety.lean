import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«byzantine-paxos-voteproof».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem ByzpaxosVoteProof

section
open Classical ByzpaxosVoteProof

variable (acceptor value ballot snapshot : Type)
  [Inhabited acceptor] [Inhabited value] [Inhabited ballot]
  [Inhabited snapshot]

local notation "OriginalSystem" => relationalTransitionSystem acceptor value ballot (Finset
  acceptor) snapshot

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem ByzantinePaxosVoteproofChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      VInv th s ∧ NoThrow th s := by
  intro th s reached
  have inv := ByzpaxosVoteProof.HeadCorrect acceptor value ballot snapshot th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that ByzantinePaxosVoteproofChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for ByzpaxosVoteProof.
#chain_audit ByzantinePaxosVoteproofChainSafety certificate ByzpaxosVoteProof
end
