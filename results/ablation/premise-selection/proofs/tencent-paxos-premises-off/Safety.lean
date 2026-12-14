import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.ablation.«premise-selection».proofs.«tencent-paxos-premises-off».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem TencentPaxos

section
open Classical TencentPaxos
open TLA

variable (participant value ballot stateRow message voteValue : Type)
  [Inhabited participant] [Inhabited value] [Inhabited ballot]
  [Inhabited stateRow] [Inhabited message] [Inhabited voteValue]

local notation "OriginalSystem" => relationalTransitionSystem participant value ballot (Finset
  participant) stateRow message (Finset message) voteValue

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem TencentPaxosPremisesOffSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      Consistency th s ∧ NoThrow th s := by
  intro th s reached
  have inv := TencentPaxos.HeadCorrect participant value ballot stateRow message voteValue th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that TencentPaxosPremisesOffSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for TencentPaxos.
#chain_audit TencentPaxosPremisesOffSafety certificate TencentPaxos
end
