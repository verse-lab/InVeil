import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«zookeeper-protocol-chain».Original
import results.«TLAPS-Bench».proofs.«zookeeper-protocol-chain».V1
import results.«TLAPS-Bench».proofs.«zookeeper-protocol-chain».V2
import results.«TLAPS-Bench».proofs.«zookeeper-protocol-chain».V4
import results.«TLAPS-Bench».proofs.«zookeeper-protocol-chain».Steps.QuorumLaws
import results.«TLAPS-Bench».proofs.«zookeeper-protocol-chain».Steps.GhostHistory
import results.«TLAPS-Bench».proofs.«zookeeper-protocol-chain».Steps.GhostCountsStamp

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
theorem ZookeeperProtocolChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      Leadership1 th s ∧ Leadership2 th s ∧ PrefixConsistency th s ∧ Integrity th s ∧ Agreement
      th s ∧ TotalOrder th s ∧ LocalPrimaryOrder th s ∧ GlobalPrimaryOrder th s ∧
      PrimaryIntegrity th s ∧ NoThrow th s := by
  intro th s reached
  letI : ZooKeeper_v1.ServerState_EnumClass ServerState := { ServerStateLabels with }
  letI : ZooKeeper_v1.ZabState_EnumClass ZabState := { ZabStateLabels with }
  letI : ZooKeeper_v2.ServerState_EnumClass ServerState := { ServerStateLabels with }
  letI : ZooKeeper_v2.ZabState_EnumClass ZabState := { ZabStateLabels with }
  letI : ZooKeeper_v4.ServerState_EnumClass ServerState := { ServerStateLabels with }
  letI : ZooKeeper_v4.ZabState_EnumClass ZabState := { ZabStateLabels with }

  -- QuorumLaws takes a reachable state of ZooKeeper_v0 to one of ZooKeeper_v1.
  have simulation₁ := QuorumLaws.simulation server (Finset server) epoch txn message (List txn)
    (List message) proposal proposalSet summarySet ServerState ZabState
  obtain ⟨th₁, s₁, reached₁, mapTh₁, mapState₁, coupled₁⟩ :=
    VeilChain.sim_covers simulation₁ (VeilChain.true_invariant _) th s reached

  -- GhostHistory takes a reachable state of ZooKeeper_v1 to one of ZooKeeper_v2.
  obtain ⟨th₂, s₂, reached₂, eraseTh₂, eraseState₂⟩ :=
    GhostHistory.covers server (Finset server) epoch txn message (List txn) (List message)
      proposal proposalSet summarySet ServerState ZabState th₁ s₁ reached₁

  -- GhostCountsStamp takes a reachable state of ZooKeeper_v2 to one of ZooKeeper_v4.
  obtain ⟨th₄, s₄, reached₄, eraseTh₄, eraseState₄⟩ :=
    GhostCountsStamp.covers server (Finset server) epoch txn message (List txn) (List message)
      proposal proposalSet summarySet ServerState ZabState th₂ s₂ reached₂

  -- Apply the head certificate and project the requested properties.
  have inv := ZooKeeper_v4.HeadCorrect server epoch txn message proposal proposalSet summarySet
    ServerState ZabState th₄ s₄ reached₄
  have safe₄ : GhostCountsStamp.targetProperty server (Finset server) epoch txn message (List
      txn) (List message) proposal proposalSet summarySet ServerState ZabState th₄ s₄ :=
    ⟨inv.1, inv.2.1, inv.2.2.1, inv.2.2.2.1, inv.2.2.2.2.1, inv.2.2.2.2.2.1, inv.2.2.2.2.2.2.1, inv.2.2.2.2.2.2.2.1, inv.2.2.2.2.2.2.2.2.1, trivial⟩

  -- Transfer safety from ZooKeeper_v4 back to ZooKeeper_v2.
  have safe₂ := GhostCountsStamp.propertyTransport server (Finset server) epoch txn message
    (List txn) (List message) proposal proposalSet summarySet ServerState ZabState th₂ s₂
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₂)
    ⟨th₄, s₄, eraseTh₄, eraseState₄, safe₄⟩

  -- Transfer safety from ZooKeeper_v2 back to ZooKeeper_v1.
  have safe₁ := GhostHistory.propertyTransport server (Finset server) epoch txn message (List
    txn) (List message) proposal proposalSet summarySet ServerState ZabState th₁ s₁
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₁)
    ⟨th₂, s₂, eraseTh₂, eraseState₂, safe₂⟩

  -- Transfer safety from ZooKeeper_v1 back to ZooKeeper_v0.
  rw [mapTh₁, mapState₁] at safe₁
  have safe := QuorumLaws.propertyTransport server (Finset server) epoch txn message (List txn)
    (List message) proposal proposalSet summarySet ServerState ZabState th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    ⟨safe₁, coupled₁⟩

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    ⟨safe.1, safe.2.1, safe.2.2.1, safe.2.2.2.1, safe.2.2.2.2.1, safe.2.2.2.2.2.1, safe.2.2.2.2.2.2.1, safe.2.2.2.2.2.2.2.1, safe.2.2.2.2.2.2.2.2.1⟩
  exact ⟨safe.1, safe.2.1, safe.2.2.1, safe.2.2.2.1, safe.2.2.2.2.1, safe.2.2.2.2.2.1, safe.2.2.2.2.2.2.1, safe.2.2.2.2.2.2.2.1, safe.2.2.2.2.2.2.2.2.1, noThrow⟩

-- Check that ZookeeperProtocolChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for ZooKeeper_v4.
#chain_audit ZookeeperProtocolChainSafety certificate ZooKeeper_v4
end
