import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.ablation.«given-invariant».proofs.«cahills-serializable-snapshot-isolation-given».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem CahillSSI

section
open Classical CahillSSI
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
theorem CahillsSerializableSnapshotIsolationGivenSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      CahillSerializable th s ∧ NoThrow th s := by
  intro th s reached
  have inv := CahillSSI.HeadCorrect txn key event lockMap waitMap HistoryFilter EventKind th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, noThrow⟩

-- Check that CahillsSerializableSnapshotIsolationGivenSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for CahillSSI.
#chain_audit CahillsSerializableSnapshotIsolationGivenSafety certificate CahillSSI
end
