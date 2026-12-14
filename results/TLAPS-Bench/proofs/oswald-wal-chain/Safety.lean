import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«oswald-wal-chain».Original
import results.«TLAPS-Bench».proofs.«oswald-wal-chain».V1
import results.«TLAPS-Bench».proofs.«oswald-wal-chain».Steps.AuxLog

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem OSWALD_v0

section
open Classical OSWALD_v0
open TLA

variable (writer gc value valueSeq snapshotMap chunkMap lsnSet observedMap WriterState GCState :
  Type)
  [Inhabited writer] [Inhabited gc] [Inhabited value]
  [Inhabited valueSeq] [Inhabited snapshotMap] [Inhabited chunkMap]
  [Inhabited lsnSet] [Inhabited observedMap] [Inhabited WriterState]
  [Inhabited GCState]
  [TLA.TSeq value valueSeq]
  [TLA.FinMap Int valueSeq snapshotMap]
  [TLA.FinMap Int value chunkMap]
  [TLA.FinSet Int lsnSet]
  [WriterStateLabels : WriterState_EnumClass WriterState]
  [GCStateLabels : GCState_EnumClass GCState]

local notation "OriginalSystem" => relationalTransitionSystem writer gc value valueSeq
  snapshotMap chunkMap lsnSet observedMap WriterState GCState

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem OswaldWalChainSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      TypeOK th s ∧ ConsistentWriterSnapshots th s ∧ ConsistentObservedSnapshots th s ∧ NoThrow
      th s := by
  intro th s reached
  letI : OSWALD_v1.WriterState_EnumClass WriterState := { WriterStateLabels with }
  letI : OSWALD_v1.GCState_EnumClass GCState := { GCStateLabels with }

  -- AuxLog takes a reachable state of OSWALD_v0 to one of OSWALD_v1.
  obtain ⟨th₁, s₁, reached₁, eraseTh₁, eraseState₁⟩ :=
    AuxLog.covers writer gc value valueSeq snapshotMap chunkMap lsnSet observedMap WriterState
      GCState th s reached

  -- Apply the head certificate and project the requested properties.
  have inv := OSWALD_v1.HeadCorrect writer gc value valueSeq snapshotMap chunkMap lsnSet
    observedMap WriterState GCState th₁ s₁ reached₁
  have safe₁ : AuxLog.targetProperty writer gc value valueSeq snapshotMap chunkMap lsnSet
      observedMap WriterState GCState th₁ s₁ :=
    ⟨inv.1, inv.2.1, inv.2.2.1, trivial⟩

  -- Transfer safety from OSWALD_v1 back to OSWALD_v0.
  have safe := AuxLog.propertyTransport writer gc value valueSeq snapshotMap chunkMap lsnSet
    observedMap WriterState GCState th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    ⟨th₁, s₁, eraseTh₁, eraseState₁, safe₁⟩

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    ⟨safe.1, safe.2.1, safe.2.2.1⟩
  exact ⟨safe.1, safe.2.1, safe.2.2.1, noThrow⟩

-- Check that OswaldWalChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for OSWALD_v1.
#chain_audit OswaldWalChainSafety certificate OSWALD_v1
end
