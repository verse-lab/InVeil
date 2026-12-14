import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«ccf-raft-chain».Original
import results.«TLAPS-Bench».proofs.«ccf-raft-chain».V1
import results.«TLAPS-Bench».proofs.«ccf-raft-chain».V2
import results.«TLAPS-Bench».proofs.«ccf-raft-chain».V3
import results.«TLAPS-Bench».proofs.«ccf-raft-chain».V4
import results.«TLAPS-Bench».proofs.«ccf-raft-chain».V6
import results.«TLAPS-Bench».proofs.«ccf-raft-chain».V7
import results.«TLAPS-Bench».proofs.«ccf-raft-chain».Steps.DeclarePrevote
import results.«TLAPS-Bench».proofs.«ccf-raft-chain».Steps.DropPrevoteBranches
import results.«TLAPS-Bench».proofs.«ccf-raft-chain».Steps.Prevote
import results.«TLAPS-Bench».proofs.«ccf-raft-chain».Steps.DeletePrevoteJoinedNewFollower
import results.«TLAPS-Bench».proofs.«ccf-raft-chain».Steps.AddNet
import results.«TLAPS-Bench».proofs.«ccf-raft-chain».Steps.QueuesAsBags2
import results.«TLAPS-Bench».proofs.«ccf-raft-chain».Steps.AddProofGhosts

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem CCF_v0

section
open Classical CCF_v0
open TLA

variable (server entry message acknowledgements lstateT prevoteT rvRespT aeReqT aeRespT : Type)
  [Inhabited server] [Inhabited entry] [Inhabited message]
  [Inhabited acknowledgements] [Inhabited lstateT] [Inhabited prevoteT]
  [Inhabited rvRespT] [Inhabited aeReqT] [Inhabited aeRespT]
  [lstateTLabels : lstateT_EnumClass lstateT]
  [prevoteTLabels : prevoteT_EnumClass prevoteT]
  [rvRespTLabels : rvRespT_EnumClass rvRespT]
  [aeReqTLabels : aeReqT_EnumClass aeReqT]
  [aeRespTLabels : aeRespT_EnumClass aeRespT]

local notation "OriginalSystem" => relationalTransitionSystem server (Finset server) entry (List
  entry) message (List message) (Finmap (fun _ : Int => Finset server)) acknowledgements lstateT
  prevoteT rvRespT aeReqT aeRespT

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem CcfRaftChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      LogInv th s ∧ CommittedLogAppendOnlyProp th s ∧ NoThrow th s := by
  intro th s reached
  letI : CCF_v1.lstateT_EnumClass lstateT := { lstateTLabels with }
  letI : CCF_v1.prevoteT_EnumClass prevoteT := { prevoteTLabels with }
  letI : CCF_v1.rvRespT_EnumClass rvRespT := { rvRespTLabels with }
  letI : CCF_v1.aeReqT_EnumClass aeReqT := { aeReqTLabels with }
  letI : CCF_v1.aeRespT_EnumClass aeRespT := { aeRespTLabels with }
  letI : CCF_v2.lstateT_EnumClass lstateT := { lstateTLabels with }
  letI : CCF_v2.prevoteT_EnumClass prevoteT := { prevoteTLabels with }
  letI : CCF_v2.rvRespT_EnumClass rvRespT := { rvRespTLabels with }
  letI : CCF_v2.aeReqT_EnumClass aeReqT := { aeReqTLabels with }
  letI : CCF_v2.aeRespT_EnumClass aeRespT := { aeRespTLabels with }
  letI : CCF_v3.lstateT_EnumClass lstateT := { lstateTLabels with }
  letI : CCF_v3.rvRespT_EnumClass rvRespT := { rvRespTLabels with }
  letI : CCF_v3.aeReqT_EnumClass aeReqT := { aeReqTLabels with }
  letI : CCF_v3.aeRespT_EnumClass aeRespT := { aeRespTLabels with }
  letI : CCF_v4.lstateT_EnumClass lstateT := { lstateTLabels with }
  letI : CCF_v4.rvRespT_EnumClass rvRespT := { rvRespTLabels with }
  letI : CCF_v4.aeReqT_EnumClass aeReqT := { aeReqTLabels with }
  letI : CCF_v4.aeRespT_EnumClass aeRespT := { aeRespTLabels with }
  letI : CCF_v6.lstateT_EnumClass lstateT := { lstateTLabels with }
  letI : CCF_v6.rvRespT_EnumClass rvRespT := { rvRespTLabels with }
  letI : CCF_v6.aeReqT_EnumClass aeReqT := { aeReqTLabels with }
  letI : CCF_v6.aeRespT_EnumClass aeRespT := { aeRespTLabels with }
  letI : CCF_v7.lstateT_EnumClass lstateT := { lstateTLabels with }
  letI : CCF_v7.rvRespT_EnumClass rvRespT := { rvRespTLabels with }
  letI : CCF_v7.aeReqT_EnumClass aeReqT := { aeReqTLabels with }
  letI : CCF_v7.aeRespT_EnumClass aeRespT := { aeRespTLabels with }

  -- DeclarePrevote takes a reachable state of CCF_v0 to one of CCF_v1.
  have simulation₁ := DeclarePrevote.simulation server (Finset server) entry (List entry)
    message (List message) (Finmap (fun _ : Int => Finset server)) acknowledgements lstateT
    prevoteT rvRespT aeReqT aeRespT
  obtain ⟨th₁, s₁, reached₁, mapTh₁, mapState₁, coupled₁⟩ :=
    VeilChain.sim_covers simulation₁ (VeilChain.true_invariant _) th s reached

  -- DropPrevoteBranches takes a reachable state of CCF_v1 to one of CCF_v2.
  have simulation₂ := DropPrevoteBranches.simulation server (Finset server) entry (List entry)
    message (List message) (Finmap (fun _ : Int => Finset server)) acknowledgements lstateT
    prevoteT rvRespT aeReqT aeRespT
  obtain ⟨th₂, s₂, reached₂, mapTh₂, mapState₂, coupled₂⟩ :=
    VeilChain.sim_covers simulation₂ (Prevote server (Finset server) entry (List entry) message
      (List message) (Finmap (fun _ : Int => Finset server)) acknowledgements lstateT prevoteT
      rvRespT aeReqT aeRespT) th₁ s₁ reached₁

  -- DeletePrevoteJoinedNewFollower takes a reachable state of CCF_v2 to one of CCF_v3.
  have simulation₃ := DeletePrevoteJoinedNewFollower.simulation server (Finset server) entry
    (List entry) message (List message) (Finmap (fun _ : Int => Finset server)) acknowledgements
    lstateT prevoteT rvRespT aeReqT aeRespT
  obtain ⟨th₃, s₃, reached₃, mapTh₃, mapState₃, coupled₃⟩ :=
    VeilChain.sim_covers simulation₃ (VeilChain.true_invariant _) th₂ s₂ reached₂

  -- AddNet takes a reachable state of CCF_v3 to one of CCF_v4.
  obtain ⟨th₄, s₄, reached₄, eraseTh₄, eraseState₄⟩ :=
    AddNet.covers server (Finset server) entry (List entry) message (List message) (Finmap (fun
      _ : Int => Finset server)) acknowledgements lstateT rvRespT aeReqT aeRespT th₃ s₃ reached₃

  -- QueuesAsBags2 takes a reachable state of CCF_v4 to one of CCF_v6.
  have simulation₆ := QueuesAsBags2.simulation server (Finset server) entry (List entry) message
    (List message) (Finmap (fun _ : Int => Finset server)) acknowledgements lstateT rvRespT
    aeReqT aeRespT
  obtain ⟨th₆, s₆, reached₆, mapTh₆, mapState₆, coupled₆⟩ :=
    VeilChain.sim_covers simulation₆ (VeilChain.true_invariant _) th₄ s₄ reached₄

  -- AddProofGhosts takes a reachable state of CCF_v6 to one of CCF_v7.
  obtain ⟨th₇, s₇, reached₇, eraseTh₇, eraseState₇⟩ :=
    AddProofGhosts.covers server (Finset server) entry (List entry) message (List message)
      (Finmap (fun _ : Int => Finset server)) acknowledgements lstateT rvRespT aeReqT aeRespT
      th₆ s₆ reached₆

  -- Apply the head certificate and project the requested properties.
  have inv := CCF_v7.HeadCorrect server entry message acknowledgements lstateT rvRespT aeReqT
    aeRespT th₇ s₇ reached₇
  have safe₇ : AddProofGhosts.targetProperty server (Finset server) entry (List entry) message
      (List message) (Finmap (fun _ : Int => Finset server)) acknowledgements lstateT rvRespT
      aeReqT aeRespT th₇ s₇ :=
    ⟨inv.1, inv.2.1, trivial⟩

  -- Transfer safety from CCF_v7 back to CCF_v6.
  have safe₆ := AddProofGhosts.propertyTransport server (Finset server) entry (List entry)
    message (List message) (Finmap (fun _ : Int => Finset server)) acknowledgements lstateT
    rvRespT aeReqT aeRespT th₆ s₆
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₆)
    ⟨th₇, s₇, eraseTh₇, eraseState₇, safe₇⟩

  -- Transfer safety from CCF_v6 back to CCF_v4.
  rw [mapTh₆, mapState₆] at safe₆
  have safe₄ := QueuesAsBags2.propertyTransport server (Finset server) entry (List entry)
    message (List message) (Finmap (fun _ : Int => Finset server)) acknowledgements lstateT
    rvRespT aeReqT aeRespT th₄ s₄
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₄)
    ⟨safe₆, coupled₆⟩

  -- Transfer safety from CCF_v4 back to CCF_v3.
  have safe₃ := AddNet.propertyTransport server (Finset server) entry (List entry) message (List
    message) (Finmap (fun _ : Int => Finset server)) acknowledgements lstateT rvRespT aeReqT
    aeRespT th₃ s₃
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₃)
    ⟨th₄, s₄, eraseTh₄, eraseState₄, safe₄⟩

  -- Transfer safety from CCF_v3 back to CCF_v2.
  rw [mapTh₃, mapState₃] at safe₃
  have safe₂ := DeletePrevoteJoinedNewFollower.propertyTransport server (Finset server) entry
    (List entry) message (List message) (Finmap (fun _ : Int => Finset server)) acknowledgements
    lstateT prevoteT rvRespT aeReqT aeRespT th₂ s₂
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₂)
    ⟨safe₃, coupled₃⟩

  -- Transfer safety from CCF_v2 back to CCF_v1.
  rw [mapTh₂, mapState₂] at safe₂
  have safe₁ := DropPrevoteBranches.propertyTransport server (Finset server) entry (List entry)
    message (List message) (Finmap (fun _ : Int => Finset server)) acknowledgements lstateT
    prevoteT rvRespT aeReqT aeRespT th₁ s₁
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₁)
    ⟨safe₂, coupled₂⟩

  -- Transfer safety from CCF_v1 back to CCF_v0.
  rw [mapTh₁, mapState₁] at safe₁
  have safe := DeclarePrevote.propertyTransport server (Finset server) entry (List entry)
    message (List message) (Finmap (fun _ : Int => Finset server)) acknowledgements lstateT
    prevoteT rvRespT aeReqT aeRespT th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    ⟨safe₁, coupled₁⟩

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    ⟨safe.1, safe.2.1⟩
  exact ⟨safe.1, safe.2.1, noThrow⟩

-- Check that CcfRaftChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for CCF_v7.
#chain_audit CcfRaftChainSafety certificate CCF_v7
end
