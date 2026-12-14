import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.ablation.«given-invariant».proofs.«etcd-raft-safety-given».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem etcd_raft

section
open Classical etcd_raft
open TLA

variable (server role message commitRec electionRec messageBag commitSet electionSet : Type)
  [Inhabited server] [Inhabited role] [Inhabited message]
  [Inhabited commitRec] [Inhabited electionRec] [Inhabited messageBag]
  [Inhabited commitSet] [Inhabited electionSet]
  [TLA.BagMembership message messageBag]
  [TLA.FinSet commitRec commitSet]
  [TLA.FinSet electionRec electionSet]
  [roleLabels : role_EnumClass role]

local notation "OriginalSystem" => relationalTransitionSystem server (Finset server) (List
  Entry) role message commitRec electionRec messageBag commitSet electionSet

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem EtcdRaftSafetyGivenSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      LogInv th s ∧ MoreThanOneLeaderInv th s ∧ ElectionSafetyInv th s ∧ LogMatchingInv th s ∧
      QuorumLogInv th s ∧ MoreUpToDateCorrectInv th s ∧ LeaderCompletenessInv th s ∧
      CommittedIsDurableInv th s ∧ NoThrow th s := by
  intro th s reached
  have inv := etcd_raft.HeadCorrect server role message commitRec electionRec messageBag commitSet electionSet th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, inv.2.1, inv.2.2.1, inv.2.2.2.1, inv.2.2.2.2.1, inv.2.2.2.2.2.1, inv.2.2.2.2.2.2.1, inv.2.2.2.2.2.2.2.1, noThrow⟩

-- Check that EtcdRaftSafetyGivenSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for etcd_raft.
#chain_audit EtcdRaftSafetyGivenSafety certificate etcd_raft
end
