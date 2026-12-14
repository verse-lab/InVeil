import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«paxos-history-variable-chain».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem PaxosPaxosHistVar

section
open Classical PaxosPaxosHistVar

variable (acceptor value quorum : Type)
  [Inhabited acceptor] [Inhabited value] [Inhabited quorum]

local notation "OriginalSystem" => relationalTransitionSystem acceptor value quorum

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem PaxosHistoryVariableChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      Inv th s ∧ Consistency th s ∧ NoThrow th s := by
  intro th s reached
  have inv := PaxosPaxosHistVar.HeadCorrect acceptor value quorum th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, inv.2.1, noThrow⟩

-- Check that PaxosHistoryVariableChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for PaxosPaxosHistVar.
#chain_audit PaxosHistoryVariableChainSafety certificate PaxosPaxosHistVar
end
