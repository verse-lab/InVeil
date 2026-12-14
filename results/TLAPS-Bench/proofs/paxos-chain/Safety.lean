import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«paxos-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem Paxos

section
open Classical Paxos

variable (acceptor value quorum ballot : Type)
  [Inhabited acceptor] [Inhabited value] [Inhabited quorum]
  [Inhabited ballot]

local notation "OriginalSystem" => relationalTransitionSystem acceptor value quorum ballot

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem PaxosChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      Consistency th s ∧ NoThrow th s := by
  intro th s reached
  have inv := Paxos.HeadCorrect acceptor value quorum ballot th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that PaxosChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for Paxos.
#chain_audit PaxosChainSafety certificate Paxos
end
