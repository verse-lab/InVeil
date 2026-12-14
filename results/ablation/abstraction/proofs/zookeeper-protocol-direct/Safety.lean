import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.ablation.abstraction.proofs.«zookeeper-protocol-direct».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem ZooKeeper

section
open Classical ZooKeeper
open Zab
open TLA

variable (server epoch txn message proposal proposalSet summarySet ServerState ZabState : Type)
  [Inhabited server] [Inhabited epoch] [Inhabited txn]
  [Inhabited message] [Inhabited proposal] [Inhabited proposalSet]
  [Inhabited summarySet] [Inhabited ServerState] [Inhabited ZabState]
  [TLA.FinSet proposal proposalSet]
  [ServerStateLabels : ServerState_EnumClass ServerState]
  [ZabStateLabels : ZabState_EnumClass ZabState]

local notation "OriginalSystem" => relationalTransitionSystem server (Finset server) epoch txn
  message (List txn) (List message) proposal proposalSet summarySet ServerState ZabState

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem ZookeeperProtocolDirectSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      Leadership1 th s ∧ Leadership2 th s ∧ PrefixConsistency th s ∧ Integrity th s ∧ Agreement
      th s ∧ TotalOrder th s ∧ LocalPrimaryOrder th s ∧ GlobalPrimaryOrder th s ∧
      PrimaryIntegrity th s ∧ NoThrow th s := by
  intro th s reached
  have inv := ZooKeeper.HeadCorrect server epoch txn message proposal proposalSet summarySet ServerState ZabState th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, inv.2.1, inv.2.2.1, inv.2.2.2.1, inv.2.2.2.2.1, inv.2.2.2.2.2.1, inv.2.2.2.2.2.2.1, inv.2.2.2.2.2.2.2.1, inv.2.2.2.2.2.2.2.2.1, noThrow⟩

-- Check that ZookeeperProtocolDirectSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for ZooKeeper.
#chain_audit ZookeeperProtocolDirectSafety certificate ZooKeeper
end
