import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«slatedb-wal-fixed-chain».Original
import results.«TLAPS-Bench».proofs.«slatedb-wal-fixed-chain».V2
import results.«TLAPS-Bench».proofs.«slatedb-wal-fixed-chain».V3
import results.«TLAPS-Bench».proofs.«slatedb-wal-fixed-chain».Steps.GhostLastV2
import results.«TLAPS-Bench».proofs.«slatedb-wal-fixed-chain».Steps.ReadLast
import results.«TLAPS-Bench».proofs.«slatedb-wal-fixed-chain».Steps.LastCoupling2

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem SlateDBWAL_v0

section
open Classical SlateDBWAL_v0
open TLA

variable (writer gcol value manifestMap walMap snapshotMap valueSeq historySeq slabel : Type)
  [Inhabited writer] [Inhabited gcol] [Inhabited value]
  [Inhabited manifestMap] [Inhabited walMap] [Inhabited snapshotMap]
  [Inhabited valueSeq] [Inhabited historySeq] [Inhabited slabel]
  [TLA.TSeq (Int × value) historySeq]
  [TLA.TSeq value valueSeq]
  [TLA.FinMap Int valueSeq snapshotMap]
  [TLA.FinMap Int ManifestReading manifestMap]
  [slabelLabels : slabel_EnumClass slabel]

local notation "OriginalSystem" => relationalTransitionSystem writer gcol value manifestMap
  walMap snapshotMap valueSeq historySeq slabel

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem SlateDBSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      TypeOK th s ∧ ValidWriters th s ∧ ConsistentMachineData th s ∧
      ManifestRepresentsCommittedLog th s ∧ NoThrow th s := by
  intro th s reached
  letI : SlateDBWAL_v2.slabel_EnumClass slabel := { slabelLabels with }
  letI : SlateDBWAL_v3.slabel_EnumClass slabel := { slabelLabels with }

  -- GhostLastV2 takes a reachable state of SlateDBWAL_v0 to one of SlateDBWAL_v2.
  obtain ⟨th₂, s₂, reached₂, eraseTh₂, eraseState₂⟩ :=
    GhostLastV2.covers writer gcol value manifestMap walMap snapshotMap valueSeq historySeq
      slabel th s reached

  -- ReadLast takes a reachable state of SlateDBWAL_v2 to one of SlateDBWAL_v3.
  have simulation₃ := ReadLast.simulation writer gcol value manifestMap walMap snapshotMap
    valueSeq historySeq slabel
  obtain ⟨th₃, s₃, reached₃, mapTh₃, mapState₃, coupled₃⟩ :=
    VeilChain.sim_covers simulation₃ (LastCoupling2 writer gcol value manifestMap walMap
      snapshotMap valueSeq historySeq slabel) th₂ s₂ reached₂

  -- Apply the head certificate and project the requested properties.
  have inv := SlateDBWAL_v3.HeadCorrect writer gcol value manifestMap walMap snapshotMap
    valueSeq historySeq slabel th₃ s₃ reached₃
  have safe₃ : ReadLast.targetProperty writer gcol value manifestMap walMap snapshotMap valueSeq
      historySeq slabel th₃ s₃ :=
    ⟨inv.1, inv.2.1, inv.2.2.1, inv.2.2.2.1, trivial⟩

  -- Transfer safety from SlateDBWAL_v3 back to SlateDBWAL_v2.
  rw [mapTh₃, mapState₃] at safe₃
  have safe₂ := ReadLast.propertyTransport writer gcol value manifestMap walMap snapshotMap
    valueSeq historySeq slabel th₂ s₂
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached₂)
    ⟨safe₃, coupled₃⟩

  -- Transfer safety from SlateDBWAL_v2 back to SlateDBWAL_v0.
  have safe := GhostLastV2.propertyTransport writer gcol value manifestMap walMap snapshotMap
    valueSeq historySeq slabel th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    ⟨th₂, s₂, eraseTh₂, eraseState₂, safe₂⟩

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    ⟨safe.1, safe.2.1, safe.2.2.1, safe.2.2.2.1⟩
  exact ⟨safe.1, safe.2.1, safe.2.2.1, safe.2.2.2.1, noThrow⟩

-- Check that SlateDBSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for SlateDBWAL_v3.
#chain_audit SlateDBSafety certificate SlateDBWAL_v3
end
