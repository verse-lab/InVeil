import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.ablation.«premise-selection».proofs.«mongodb-distributed-transactions-premises-off».Original
import results.ablation.«premise-selection».proofs.«mongodb-distributed-transactions-premises-off».V1
import results.ablation.«premise-selection».proofs.«mongodb-distributed-transactions-premises-off».V2
import results.ablation.«premise-selection».proofs.«mongodb-distributed-transactions-premises-off».V3
import results.ablation.«premise-selection».proofs.«mongodb-distributed-transactions-premises-off».Steps.GhostHistory
import results.ablation.«premise-selection».proofs.«mongodb-distributed-transactions-premises-off».Steps.DeclareTsCoupling
import results.ablation.«premise-selection».proofs.«mongodb-distributed-transactions-premises-off».Steps.BoundPicks
import results.ablation.«premise-selection».proofs.«mongodb-distributed-transactions-premises-off».Steps.TsAllowed

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem MongoDB_v0

section
open Classical MongoDB_v0
open MongoDBData
open TLA

variable (key txid router shard operation commitStamp versionValue participantSeq request
  logEntry writeMap snapshotMap status : Type)
  [Inhabited key] [Inhabited txid] [Inhabited router]
  [Inhabited shard] [Inhabited operation] [Inhabited commitStamp]
  [Inhabited versionValue] [Inhabited participantSeq] [Inhabited request]
  [Inhabited logEntry] [Inhabited writeMap] [Inhabited snapshotMap]
  [Inhabited status]
  [TLA.FinMap key versionValue writeMap]
  [statusLabels : status_EnumClass status]

local notation "OriginalSystem" => relationalTransitionSystem key txid router shard operation
  (List operation) commitStamp (List txid) versionValue participantSeq (List shard) request
  (List request) logEntry (List logEntry) writeMap snapshotMap (Finset Int) (Finset commitStamp)
  status

/-- Every reachable state satisfies safety and no action can throw from it. -/
theorem MongodbDistributedTransactionsPremisesOffSafety :
    (∀ th s, (OriginalSystem).reachable th s → SingleWritePerKey th s) →
    ∀ th s, (OriginalSystem).reachable th s →
      SnapshotIsolation th s ∧ NoThrow th s := by
  intro hTrusted th s hr
  have hT : ∀ t x, (OriginalSystem).reachable t x → SingleWritePerKey t x ∧ True :=
    fun t x h => ⟨hTrusted t x h, trivial⟩
  have reached := VeilChain.reachable_restrict_of_invariant hT hr
  letI : MongoDB_v1.status_EnumClass status := { statusLabels with }
  letI : MongoDB_v2.status_EnumClass status := { statusLabels with }
  letI : MongoDB_v3.status_EnumClass status := { statusLabels with }

  -- GhostHistory takes a reachable state of MongoDB_v0 to one of MongoDB_v1.
  obtain ⟨th₁, s₁, reached₁, eraseTh₁, eraseState₁⟩ :=
    VeilChain.ghost_covers_restrict _ _ (GhostHistory.ghost_theory key txid router shard
      operation (List operation) commitStamp (List txid) versionValue participantSeq (List
      shard) request (List request) logEntry (List logEntry) writeMap snapshotMap (Finset Int)
      (Finset commitStamp) status) (GhostHistory.ghost_init key txid router shard operation
      (List operation) commitStamp (List txid) versionValue participantSeq (List shard) request
      (List request) logEntry (List logEntry) writeMap snapshotMap (Finset Int) (Finset
      commitStamp) status) (GhostHistory.ghost_step key txid router shard operation (List
      operation) commitStamp (List txid) versionValue participantSeq (List shard) request (List
      request) logEntry (List logEntry) writeMap snapshotMap (Finset Int) (Finset commitStamp)
      status) (GhostHistory.trusted key txid router shard operation (List operation) commitStamp
      (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List
      logEntry) writeMap snapshotMap (Finset Int) (Finset commitStamp) status) th s reached

  -- DeclareTsCoupling takes a reachable state of MongoDB_v1 to one of MongoDB_v2.
  have simulation₂ := VeilChain.Simulation.restrict (DeclareTsCoupling.simulation key txid
    router shard operation (List operation) commitStamp (List txid) versionValue participantSeq
    (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap (Finset
    Int) (Finset commitStamp) status) (DeclareTsCoupling.trusted key txid router shard operation
    (List operation) commitStamp (List txid) versionValue participantSeq (List shard) request
    (List request) logEntry (List logEntry) writeMap snapshotMap (Finset Int) (Finset
    commitStamp) status)
  obtain ⟨th₂, s₂, reached₂, mapTh₂, mapState₂, coupled₂⟩ :=
    VeilChain.sim_covers simulation₂ (VeilChain.invariant_restrict (VeilChain.true_invariant _))
      th₁ s₁ reached₁

  -- BoundPicks takes a reachable state of MongoDB_v2 to one of MongoDB_v3.
  have simulation₃ := VeilChain.Simulation.restrict (BoundPicks.simulation key txid router shard
    operation (List operation) commitStamp (List txid) versionValue participantSeq (List shard)
    request (List request) logEntry (List logEntry) writeMap snapshotMap (Finset Int) (Finset
    commitStamp) status) (BoundPicks.trusted key txid router shard operation (List operation)
    commitStamp (List txid) versionValue participantSeq (List shard) request (List request)
    logEntry (List logEntry) writeMap snapshotMap (Finset Int) (Finset commitStamp) status)
  obtain ⟨th₃, s₃, reached₃, mapTh₃, mapState₃, coupled₃⟩ :=
    VeilChain.sim_covers simulation₃ (VeilChain.invariant_restrict (TsAllowed key txid router
      shard operation (List operation) commitStamp (List txid) versionValue participantSeq (List
      shard) request (List request) logEntry (List logEntry) writeMap snapshotMap (Finset Int)
      (Finset commitStamp) status)) th₂ s₂ reached₂

  -- Apply the head certificate and project the requested properties.
  have inv := MongoDB_v3.HeadCorrect key txid router shard operation commitStamp versionValue
    participantSeq request logEntry writeMap snapshotMap status th₃ s₃ reached₃
  have safe₃ : BoundPicks.targetProperty key txid router shard operation (List operation)
      commitStamp (List txid) versionValue participantSeq (List shard) request (List request)
      logEntry (List logEntry) writeMap snapshotMap (Finset Int) (Finset commitStamp) status th₃
      s₃ :=
    ⟨inv.2.2.2.2.1, trivial⟩

  -- Transfer safety from MongoDB_v3 back to MongoDB_v2.
  rw [mapTh₃, mapState₃] at safe₃
  have safe₂ := BoundPicks.propertyTransport key txid router shard operation (List operation)
    commitStamp (List txid) versionValue participantSeq (List shard) request (List request)
    logEntry (List logEntry) writeMap snapshotMap (Finset Int) (Finset commitStamp) status th₂
    s₂
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ (VeilChain.reachable_of_restrict reached₂))
    (VeilChain.restrict_reachable reached₂)
    ⟨safe₃, coupled₃⟩

  -- Transfer safety from MongoDB_v2 back to MongoDB_v1.
  rw [mapTh₂, mapState₂] at safe₂
  have safe₁ := DeclareTsCoupling.propertyTransport key txid router shard operation (List
    operation) commitStamp (List txid) versionValue participantSeq (List shard) request (List
    request) logEntry (List logEntry) writeMap snapshotMap (Finset Int) (Finset commitStamp)
    status th₁ s₁
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ (VeilChain.reachable_of_restrict reached₁))
    (VeilChain.restrict_reachable reached₁)
    ⟨safe₂, coupled₂⟩

  -- Transfer safety from MongoDB_v1 back to MongoDB_v0.
  have safe := GhostHistory.propertyTransport key txid router shard operation (List operation)
    commitStamp (List txid) versionValue participantSeq (List shard) request (List request)
    logEntry (List logEntry) writeMap snapshotMap (Finset Int) (Finset commitStamp) status th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ (VeilChain.reachable_of_restrict reached))
    (VeilChain.restrict_reachable reached)
    ⟨th₁, s₁, eraseTh₁, eraseState₁, safe₁⟩

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ hr)
    ⟨(hTrusted th s hr), safe.1⟩
  exact ⟨safe.1, noThrow⟩

-- Check that MongodbDistributedTransactionsPremisesOffSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for MongoDB_v3.
#chain_audit MongodbDistributedTransactionsPremisesOffSafety certificate MongoDB_v3
end
