import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.ablation.«premise-selection».proofs.«zookeeper-protocol-premises-off».Original
import results.ablation.«premise-selection».proofs.«zookeeper-protocol-premises-off».V1
import results.ablation.«premise-selection».proofs.«zookeeper-protocol-premises-off».Steps.AddHistory

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem ZooKeeper_v0

section
open Classical ZooKeeper_v0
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
theorem ZookeeperProtocolPremisesOffSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      Leadership1 th s ∧ Leadership2 th s ∧ PrefixConsistency th s ∧ Integrity th s ∧ Agreement
      th s ∧ TotalOrder th s ∧ LocalPrimaryOrder th s ∧ GlobalPrimaryOrder th s ∧
      PrimaryIntegrity th s ∧ NoThrow th s := by
  intro th s reached
  letI : ZooKeeper_v1.ServerState_EnumClass ServerState := { ServerStateLabels with }
  letI : ZooKeeper_v1.ZabState_EnumClass ZabState := { ZabStateLabels with }

  -- AddHistory takes a reachable state of ZooKeeper_v0 to one of ZooKeeper_v1.
  obtain ⟨th₁, s₁, reached₁, eraseTh₁, eraseState₁⟩ :=
    AddHistory.covers server (Finset server) epoch txn message (List txn) (List message)
      proposal proposalSet summarySet ServerState ZabState th s reached

  -- Apply the head certificate and project the requested properties.
  have inv := ZooKeeper_v1.HeadCorrect server epoch txn message proposal proposalSet summarySet
    ServerState ZabState th₁ s₁ reached₁
  have safe₁ : AddHistory.targetProperty server (Finset server) epoch txn message (List txn)
      (List message) proposal proposalSet summarySet ServerState ZabState th₁ s₁ :=
    ⟨inv.1, inv.2.1, inv.2.2.1, inv.2.2.2.1, inv.2.2.2.2.1, inv.2.2.2.2.2.1, inv.2.2.2.2.2.2.1, inv.2.2.2.2.2.2.2.1, inv.2.2.2.2.2.2.2.2.1, trivial⟩

  -- Transfer safety from ZooKeeper_v1 back to ZooKeeper_v0.
  have safe := AddHistory.propertyTransport server (Finset server) epoch txn message (List txn)
    (List message) proposal proposalSet summarySet ServerState ZabState th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    ⟨th₁, s₁, eraseTh₁, eraseState₁, safe₁⟩

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    ⟨safe.1, safe.2.1, safe.2.2.1, safe.2.2.2.1, safe.2.2.2.2.1, safe.2.2.2.2.2.1, safe.2.2.2.2.2.2.1, safe.2.2.2.2.2.2.2.1, safe.2.2.2.2.2.2.2.2.1⟩
  exact ⟨safe.1, safe.2.1, safe.2.2.1, safe.2.2.2.1, safe.2.2.2.2.1, safe.2.2.2.2.2.1, safe.2.2.2.2.2.2.1, safe.2.2.2.2.2.2.2.1, safe.2.2.2.2.2.2.2.2.1, noThrow⟩

-- Check that ZookeeperProtocolPremisesOffSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for ZooKeeper_v1.
#chain_audit ZookeeperProtocolPremisesOffSafety certificate ZooKeeper_v1
end
