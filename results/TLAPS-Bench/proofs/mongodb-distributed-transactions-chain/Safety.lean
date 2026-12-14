import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.«TLAPS-Bench».proofs.«mongodb-distributed-transactions-chain».Original
import results.«TLAPS-Bench».proofs.«mongodb-distributed-transactions-chain».V1
import results.«TLAPS-Bench».proofs.«mongodb-distributed-transactions-chain».Steps.AddHistory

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
theorem MongodbDistributedTransactionsChainSafety :
    (∀ th s, (OriginalSystem).reachable th s → SingleWritePerKey th s) →
    ∀ th s, (OriginalSystem).reachable th s →
      SnapshotIsolation th s ∧ NoThrow th s := by
  intro hTrusted th s hr
  have hT : ∀ t x, (OriginalSystem).reachable t x → SingleWritePerKey t x ∧ True :=
    fun t x h => ⟨hTrusted t x h, trivial⟩
  have reached := VeilChain.reachable_restrict_of_invariant hT hr
  letI : MongoDB_v1.status_EnumClass status := { statusLabels with }

  -- AddHistory takes a reachable state of MongoDB_v0 to one of MongoDB_v1.
  obtain ⟨th₁, s₁, reached₁, eraseTh₁, eraseState₁⟩ :=
    VeilChain.ghost_covers_restrict _ _ (AddHistory.ghost_theory key txid router shard operation
      (List operation) commitStamp (List txid) versionValue participantSeq (List shard) request
      (List request) logEntry (List logEntry) writeMap snapshotMap (Finset Int) (Finset
      commitStamp) status) (AddHistory.ghost_init key txid router shard operation (List
      operation) commitStamp (List txid) versionValue participantSeq (List shard) request (List
      request) logEntry (List logEntry) writeMap snapshotMap (Finset Int) (Finset commitStamp)
      status) (AddHistory.ghost_step key txid router shard operation (List operation)
      commitStamp (List txid) versionValue participantSeq (List shard) request (List request)
      logEntry (List logEntry) writeMap snapshotMap (Finset Int) (Finset commitStamp) status)
      (AddHistory.trusted key txid router shard operation (List operation) commitStamp (List
      txid) versionValue participantSeq (List shard) request (List request) logEntry (List
      logEntry) writeMap snapshotMap (Finset Int) (Finset commitStamp) status) th s reached

  -- Apply the head certificate and project the requested properties.
  have inv := MongoDB_v1.HeadCorrect key txid router shard operation commitStamp versionValue
    participantSeq request logEntry writeMap snapshotMap status th₁ s₁ reached₁
  have safe₁ : AddHistory.targetProperty key txid router shard operation (List operation)
      commitStamp (List txid) versionValue participantSeq (List shard) request (List request)
      logEntry (List logEntry) writeMap snapshotMap (Finset Int) (Finset commitStamp) status th₁
      s₁ :=
    ⟨inv.2.1, trivial⟩

  -- Transfer safety from MongoDB_v1 back to MongoDB_v0.
  have safe := AddHistory.propertyTransport key txid router shard operation (List operation)
    commitStamp (List txid) versionValue participantSeq (List shard) request (List request)
    logEntry (List logEntry) writeMap snapshotMap (Finset Int) (Finset commitStamp) status th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ (VeilChain.reachable_of_restrict reached))
    (VeilChain.restrict_reachable reached)
    ⟨th₁, s₁, eraseTh₁, eraseState₁, safe₁⟩

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ hr)
    ⟨(hTrusted th s hr), safe.1⟩
  exact ⟨safe.1, noThrow⟩

-- Check that MongodbDistributedTransactionsChainSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for MongoDB_v1.
#chain_audit MongodbDistributedTransactionsChainSafety certificate MongoDB_v1
end
