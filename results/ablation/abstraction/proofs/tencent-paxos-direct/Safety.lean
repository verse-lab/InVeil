import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.ablation.abstraction.proofs.«tencent-paxos-direct».Original

/-! ## Consistency on every reachable state

The proof extracts Consistency from the inductive invariant and applies
it to two chosen values.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem TencentPaxos

section
open Classical TencentPaxos

variable (participant value ballot stateRow message voteValue : Type)
  [Inhabited participant] [Inhabited value] [Inhabited ballot]
  [Inhabited stateRow] [Inhabited message] [Inhabited voteValue]

local notation "Paxos" => relationalTransitionSystem participant value ballot
  (Finset participant) stateRow message (Finset message) voteValue

/-- Chosen values agree and no action can throw from a reachable state. -/
theorem TencentConsistency :
    ∀ th s, (Paxos).reachable th s →
      (∀ v w : value, Chosen v th s → Chosen w th s → v = w) ∧ NoThrow th s := by
  intro th s reached
  have inv := TencentPaxos.TencentInductive participant value ballot stateRow message voteValue
    th s reached
  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached) inv
  exact ⟨fun v w hv hw => inv.1 v w ⟨hv, hw⟩, noThrow⟩

-- Check that TencentConsistency depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for TencentPaxos.
#chain_audit TencentConsistency certificate TencentPaxos

end
