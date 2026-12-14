import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.ablation.«premise-selection».proofs.«walgit-wal-premises-off».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem Walgit

section
open Classical Walgit
open WalgitData
open TLA

variable (replica value burnedSeq entryMap checkpointMap pendingSeq manifestReading rlabel :
  Type)
  [Inhabited replica] [Inhabited value] [Inhabited burnedSeq]
  [Inhabited entryMap] [Inhabited checkpointMap] [Inhabited pendingSeq]
  [Inhabited manifestReading] [Inhabited rlabel]
  [TLA.FinMap Int value entryMap]
  [TLA.TSeq value pendingSeq]
  [rlabelLabels : rlabel_EnumClass rlabel]

local notation "OriginalSystem" => relationalTransitionSystem replica value burnedSeq (Finset
  SegmentRef) entryMap checkpointMap (Finset value) pendingSeq manifestReading rlabel

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem WalgitWalPremisesOffSafety :
    ∀ th s, (OriginalSystem).reachable th s →
      TypeOK th s ∧ ValidReplicas th s ∧ ValidManifest th s ∧ ValidLogSegments th s ∧
      ReplicaStateIsCommittedPrefix th s ∧ ManifestRepresentsCommittedState th s ∧
      ConsistentReads th s ∧ NoThrow th s := by
  intro th s reached
  have inv := Walgit.HeadCorrect replica value burnedSeq entryMap checkpointMap pendingSeq manifestReading rlabel th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ reached)
    inv
  exact ⟨inv.1, inv.2.1, inv.2.2.1, inv.2.2.2.1, inv.2.2.2.2.1, inv.2.2.2.2.2.1, inv.2.2.2.2.2.2.1, noThrow⟩

-- Check that WalgitWalPremisesOffSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for Walgit.
#chain_audit WalgitWalPremisesOffSafety certificate Walgit
end
