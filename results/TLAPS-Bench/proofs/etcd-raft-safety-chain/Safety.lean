import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«etcd-raft-safety-chain».Original
import results.«TLAPS-Bench».proofs.«etcd-raft-safety-chain».V1
import results.«TLAPS-Bench».proofs.«etcd-raft-safety-chain».V2
import results.«TLAPS-Bench».proofs.«etcd-raft-safety-chain».V3
import results.«TLAPS-Bench».proofs.«etcd-raft-safety-chain».V5
import results.«TLAPS-Bench».proofs.«etcd-raft-safety-chain».V6
import results.«TLAPS-Bench».proofs.«etcd-raft-safety-chain».V7
import results.«TLAPS-Bench».proofs.«etcd-raft-safety-chain».Steps.MsgGhost
import results.«TLAPS-Bench».proofs.«etcd-raft-safety-chain».Steps.Simplify
import results.«TLAPS-Bench».proofs.«etcd-raft-safety-chain».Steps.MsgConfig
import results.«TLAPS-Bench».proofs.«etcd-raft-safety-chain».Steps.DropBagsConfig
import results.«TLAPS-Bench».proofs.«etcd-raft-safety-chain».Steps.QuorumPred2
import results.«TLAPS-Bench».proofs.«etcd-raft-safety-chain».Steps.DropAux
import results.«TLAPS-Bench».proofs.«etcd-raft-safety-chain».Steps.ProofGhosts

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem etcd_raft_v0

section
open Classical etcd_raft_v0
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
theorem EtcdRaftSafetyChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      LogInv th s ∧ MoreThanOneLeaderInv th s ∧ ElectionSafetyInv th s ∧ LogMatchingInv th s ∧
      QuorumLogInv th s ∧ MoreUpToDateCorrectInv th s ∧ LeaderCompletenessInv th s ∧
      CommittedIsDurableInv th s ∧ NoThrow th s := by
  intro th s reached
  letI : etcd_raft_v1.role_EnumClass role := { roleLabels with }
  letI : etcd_raft_v2.role_EnumClass role := { roleLabels with }
  letI : etcd_raft_v3.role_EnumClass role := { roleLabels with }
  letI : etcd_raft_v5.role_EnumClass role := { roleLabels with }
  letI : etcd_raft_v6.role_EnumClass role := { roleLabels with }
  letI : etcd_raft_v7.role_EnumClass role := { roleLabels with }

  -- MsgGhost takes a reachable state of etcd_raft_v0 to one of etcd_raft_v1.
  obtain ⟨th₁, s₁, reached₁, eraseTh₁, eraseState₁⟩ :=
    MsgGhost.covers server (Finset server) (List Entry) role message commitRec electionRec
      messageBag commitSet electionSet th s reached

  -- Simplify takes a reachable state of etcd_raft_v1 to one of etcd_raft_v2.
  have simulation₂ := Simplify.simulation server (Finset server) (List etcd_raft_v0.Entry) role
    message commitRec electionRec messageBag commitSet electionSet
  obtain ⟨th₂, s₂, reached₂, mapTh₂, mapState₂, coupled₂⟩ :=
    VeilChain.sim_covers simulation₂ (MsgConfig server (Finset server) (List etcd_raft_v0.Entry)
      role message commitRec electionRec messageBag commitSet electionSet) th₁ s₁ reached₁

  -- DropBagsConfig takes a reachable state of etcd_raft_v2 to one of etcd_raft_v3.
  have simulation₃ := DropBagsConfig.simulation server (Finset server) (List etcd_raft_v0.Entry)
    role message commitRec electionRec messageBag commitSet electionSet
  obtain ⟨th₃, s₃, reached₃, mapTh₃, mapState₃, coupled₃⟩ :=
    VeilChain.sim_covers simulation₃ (VeilChain.true_invariant _) th₂ s₂ reached₂

  -- QuorumPred2 takes a reachable state of etcd_raft_v3 to one of etcd_raft_v5.
  have simulation₅ := QuorumPred2.simulation server (Finset server) (List etcd_raft_v0.Entry)
    role message commitRec electionRec commitSet electionSet
  obtain ⟨th₅, s₅, reached₅, mapTh₅, mapState₅, coupled₅⟩ :=
    VeilChain.sim_covers simulation₅ (VeilChain.true_invariant _) th₃ s₃ reached₃

  -- DropAux takes a reachable state of etcd_raft_v5 to one of etcd_raft_v6.
  have simulation₆ := DropAux.simulation server (Finset server) (List etcd_raft_v0.Entry) role
    message commitRec electionRec commitSet electionSet
  obtain ⟨th₆, s₆, reached₆, mapTh₆, mapState₆, coupled₆⟩ :=
    VeilChain.sim_covers simulation₆ (VeilChain.true_invariant _) th₅ s₅ reached₅

  -- ProofGhosts takes a reachable state of etcd_raft_v6 to one of etcd_raft_v7.
  obtain ⟨th₇, s₇, reached₇, eraseTh₇, eraseState₇⟩ :=
    ProofGhosts.covers server (Finset server) (List etcd_raft_v0.Entry) role message commitRec
      electionRec commitSet electionSet th₆ s₆ reached₆

  -- Apply the head certificate and project the requested properties.
  have inv := etcd_raft_v7.HeadCorrect server role message commitRec electionRec commitSet
    electionSet th₇ s₇ reached₇
  have safe₇ : ProofGhosts.targetProperty server (Finset server) (List etcd_raft_v0.Entry) role
      message commitRec electionRec commitSet electionSet th₇ s₇ :=
    ⟨inv.1, inv.2.1, inv.2.2.1, inv.2.2.2.1, inv.2.2.2.2.1, inv.2.2.2.2.2.1, inv.2.2.2.2.2.2.1, inv.2.2.2.2.2.2.2.1, inv.2.2.2.2.2.2.2.2.1, trivial⟩

  -- Transfer safety from etcd_raft_v7 back to etcd_raft_v6.
  have safe₆ := ProofGhosts.propertyTransport server (Finset server) (List etcd_raft_v0.Entry)
    role message commitRec electionRec commitSet electionSet th₆ s₆
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₆)
    ⟨th₇, s₇, eraseTh₇, eraseState₇, safe₇⟩

  -- Transfer safety from etcd_raft_v6 back to etcd_raft_v5.
  rw [mapTh₆, mapState₆] at safe₆
  have safe₅ := DropAux.propertyTransport server (Finset server) (List etcd_raft_v0.Entry) role
    message commitRec electionRec commitSet electionSet th₅ s₅
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₅)
    ⟨safe₆, coupled₆⟩

  -- Transfer safety from etcd_raft_v5 back to etcd_raft_v3.
  rw [mapTh₅, mapState₅] at safe₅
  have safe₃ := QuorumPred2.propertyTransport server (Finset server) (List etcd_raft_v0.Entry)
    role message commitRec electionRec commitSet electionSet th₃ s₃
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₃)
    ⟨safe₅, coupled₅⟩

  -- Transfer safety from etcd_raft_v3 back to etcd_raft_v2.
  rw [mapTh₃, mapState₃] at safe₃
  have safe₂ := DropBagsConfig.propertyTransport server (Finset server) (List
    etcd_raft_v0.Entry) role message commitRec electionRec messageBag commitSet electionSet th₂
    s₂
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₂)
    ⟨safe₃, coupled₃⟩

  -- Transfer safety from etcd_raft_v2 back to etcd_raft_v1.
  rw [mapTh₂, mapState₂] at safe₂
  have safe₁ := Simplify.propertyTransport server (Finset server) (List etcd_raft_v0.Entry) role
    message commitRec electionRec messageBag commitSet electionSet th₁ s₁
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₁)
    ⟨safe₂, coupled₂⟩

  -- Transfer safety from etcd_raft_v1 back to etcd_raft_v0.
  have safe := MsgGhost.propertyTransport server (Finset server) (List Entry) role message
    commitRec electionRec messageBag commitSet electionSet th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    ⟨th₁, s₁, eraseTh₁, eraseState₁, safe₁⟩

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    ⟨safe.1, safe.2.1, safe.2.2.1, safe.2.2.2.1, safe.2.2.2.2.1, safe.2.2.2.2.2.1, safe.2.2.2.2.2.2.1, safe.2.2.2.2.2.2.2.1, safe.2.2.2.2.2.2.2.2.1⟩
  exact ⟨safe.1, safe.2.1, safe.2.2.1, safe.2.2.2.1, safe.2.2.2.2.1, safe.2.2.2.2.2.1, safe.2.2.2.2.2.2.1, safe.2.2.2.2.2.2.2.1, noThrow⟩

-- Check that EtcdRaftSafetyChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for etcd_raft_v7.
#chain_audit EtcdRaftSafetyChainSafety certificate etcd_raft_v7
end
