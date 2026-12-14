import VeilChain
import VeilChain.NoThrow
import VeilRefinement
import results.ablation.«given-invariant».proofs.«mongodb-distributed-transactions-given».Original

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option veil.smt.trust false

-- Check every original action and combine the results into NoThrow th s.
#gen_no_throw_theorem MongoDB

section
open Classical MongoDB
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
theorem MongodbDistributedTransactionsGivenSafety :
    (∀ th s, (OriginalSystem).reachable th s → SingleWritePerKey th s) →
    ∀ th s, (OriginalSystem).reachable th s →
      SnapshotIsolation th s ∧ NoThrow th s := by
  intro hTrusted th s hr
  have hT : ∀ t x, (OriginalSystem).reachable t x → SingleWritePerKey t x ∧ True :=
    fun t x h => ⟨hTrusted t x h, trivial⟩
  have reached := VeilChain.reachable_restrict_of_invariant hT hr
  have inv := MongoDB.HeadCorrect key txid router shard operation commitStamp versionValue participantSeq request logEntry writeMap snapshotMap status th s reached

  have noThrow := noThrow_of_invariants th s
    (Veil.RelationalTransitionSystem.reachable_assumptions _ _ _ hr)
    inv
  exact ⟨inv.2.1, noThrow⟩

-- Check that MongodbDistributedTransactionsGivenSafety depends only on Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and the verification conditions
-- discharged via lean-smt and registered as axioms for MongoDB.
#chain_audit MongodbDistributedTransactionsGivenSafety certificate MongoDB
end
