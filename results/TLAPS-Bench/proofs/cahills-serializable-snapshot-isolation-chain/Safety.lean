import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«cahills-serializable-snapshot-isolation-chain».Original
import results.«TLAPS-Bench».proofs.«cahills-serializable-snapshot-isolation-chain».V2
import results.«TLAPS-Bench».proofs.«cahills-serializable-snapshot-isolation-chain».V3
import results.«TLAPS-Bench».proofs.«cahills-serializable-snapshot-isolation-chain».V4
import results.«TLAPS-Bench».proofs.«cahills-serializable-snapshot-isolation-chain».V5
import results.«TLAPS-Bench».proofs.«cahills-serializable-snapshot-isolation-chain».Steps.AbstractDeadlock
import results.«TLAPS-Bench».proofs.«cahills-serializable-snapshot-isolation-chain».Steps.GhostTimestamps
import results.«TLAPS-Bench».proofs.«cahills-serializable-snapshot-isolation-chain».Steps.GuardsOverGhosts
import results.«TLAPS-Bench».proofs.«cahills-serializable-snapshot-isolation-chain».Steps.TimestampCoupling
import results.«TLAPS-Bench».proofs.«cahills-serializable-snapshot-isolation-chain».Steps.DropHistory

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem CahillSSI_v0

section
open Classical CahillSSI_v0
open CahillEvents
open TLA

variable (txn key event lockMap waitMap HistoryFilter EventKind : Type)
  [Inhabited txn] [Inhabited key] [Inhabited event]
  [Inhabited lockMap] [Inhabited waitMap] [Inhabited HistoryFilter]
  [Inhabited EventKind]
  [HistoryFilterLabels : HistoryFilter_EnumClass HistoryFilter]
  [EventKindLabels : EventKind_EnumClass EventKind]

local notation "OriginalSystem" => relationalTransitionSystem txn key event (List event) (Finset
  txn) lockMap waitMap (List txn) HistoryFilter EventKind

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem CahillsSerializableSnapshotIsolationChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      CahillSerializable th s ∧ NoThrow th s := by
  intro th s reached
  letI : CahillSSI_v2.HistoryFilter_EnumClass HistoryFilter := { HistoryFilterLabels with }
  letI : CahillSSI_v2.EventKind_EnumClass EventKind := { EventKindLabels with }
  letI : CahillSSI_v3.HistoryFilter_EnumClass HistoryFilter := { HistoryFilterLabels with }
  letI : CahillSSI_v3.EventKind_EnumClass EventKind := { EventKindLabels with }
  letI : CahillSSI_v4.HistoryFilter_EnumClass HistoryFilter := { HistoryFilterLabels with }
  letI : CahillSSI_v4.EventKind_EnumClass EventKind := { EventKindLabels with }

  -- AbstractDeadlock takes a reachable state of CahillSSI_v0 to one of CahillSSI_v2.
  have simulation₂ := AbstractDeadlock.simulation txn key event (List event) (Finset txn)
    lockMap waitMap (List txn) HistoryFilter EventKind
  obtain ⟨th₂, s₂, reached₂, mapTh₂, mapState₂, coupled₂⟩ :=
    VeilChain.sim_covers simulation₂ (VeilChain.true_invariant _) th s reached

  -- GhostTimestamps takes a reachable state of CahillSSI_v2 to one of CahillSSI_v3.
  obtain ⟨th₃, s₃, reached₃, eraseTh₃, eraseState₃⟩ :=
    GhostTimestamps.covers txn key event (List event) (Finset txn) lockMap waitMap (List txn)
      HistoryFilter EventKind th₂ s₂ reached₂

  -- GuardsOverGhosts takes a reachable state of CahillSSI_v3 to one of CahillSSI_v4.
  have simulation₄ := GuardsOverGhosts.simulation txn key event (List event) (Finset txn)
    lockMap waitMap (List txn) HistoryFilter EventKind
  obtain ⟨th₄, s₄, reached₄, mapTh₄, mapState₄, coupled₄⟩ :=
    VeilChain.sim_covers simulation₄ (TimestampCoupling txn key event (List event) (Finset txn)
      lockMap waitMap (List txn) HistoryFilter EventKind) th₃ s₃ reached₃

  -- DropHistory takes a reachable state of CahillSSI_v4 to one of CahillSSI_v5.
  have simulation₅ := DropHistory.simulation txn key event (List event) (Finset txn) lockMap
    waitMap (List txn) HistoryFilter EventKind
  obtain ⟨th₅, s₅, reached₅, mapTh₅, mapState₅, coupled₅⟩ :=
    VeilChain.sim_covers simulation₅ (VeilChain.true_invariant _) th₄ s₄ reached₄

  -- Apply the head certificate and project the requested properties.
  have inv := CahillSSI_v5.HeadCorrect txn key event lockMap waitMap th₅ s₅ reached₅
  have safe₅ : DropHistory.targetProperty txn key event (List event) (Finset txn) lockMap
      waitMap (List txn) HistoryFilter EventKind th₅ s₅ :=
    ⟨inv.1, trivial⟩

  -- Transfer safety from CahillSSI_v5 back to CahillSSI_v4.
  rw [mapTh₅, mapState₅] at safe₅
  have safe₄ := DropHistory.propertyTransport txn key event (List event) (Finset txn) lockMap
    waitMap (List txn) HistoryFilter EventKind th₄ s₄
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₄)
    ⟨safe₅, coupled₅⟩

  -- Transfer safety from CahillSSI_v4 back to CahillSSI_v3.
  rw [mapTh₄, mapState₄] at safe₄
  have safe₃ := GuardsOverGhosts.propertyTransport txn key event (List event) (Finset txn)
    lockMap waitMap (List txn) HistoryFilter EventKind th₃ s₃
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₃)
    ⟨safe₄, coupled₄⟩

  -- Transfer safety from CahillSSI_v3 back to CahillSSI_v2.
  have safe₂ := GhostTimestamps.propertyTransport txn key event (List event) (Finset txn)
    lockMap waitMap (List txn) HistoryFilter EventKind th₂ s₂
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₂)
    ⟨th₃, s₃, eraseTh₃, eraseState₃, safe₃⟩

  -- Transfer safety from CahillSSI_v2 back to CahillSSI_v0.
  rw [mapTh₂, mapState₂] at safe₂
  have safe := AbstractDeadlock.propertyTransport txn key event (List event) (Finset txn)
    lockMap waitMap (List txn) HistoryFilter EventKind th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    ⟨safe₂, coupled₂⟩

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    safe.1
  exact ⟨safe.1, noThrow⟩

-- Check that CahillsSerializableSnapshotIsolationChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for CahillSSI_v5.
#chain_audit CahillsSerializableSnapshotIsolationChainSafety certificate CahillSSI_v5
end
