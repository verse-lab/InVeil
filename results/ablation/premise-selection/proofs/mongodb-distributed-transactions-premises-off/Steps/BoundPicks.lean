import VeilChain
import VeilChain.Leaf
import VeilRefinement
import results.ablation.«premise-selection».proofs.«mongodb-distributed-transactions-premises-off».V2
import results.ablation.«premise-selection».proofs.«mongodb-distributed-transactions-premises-off».V3
import VeilChain.Audit
import Mathlib.Util.TermReduce
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.MinMax
import Mathlib.Data.Set.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Order.Int.LeastGreatest

section
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
set_option veil.smt.trust false
set_option linter.unusedVariables false
open Classical Veil TLA MongoDBData

namespace Step_3

@[chain_leaf]
theorem ShardTxnPrepare.path0.«guard.4»
    (key : Type)
    [inst : Inhabited key]
    (txid : Type)
    [inst_1 : Inhabited txid]
    (router : Type)
    [inst_2 : Inhabited router]
    (shard : Type)
    [inst_3 : Inhabited shard]
    (operation : Type)
    [inst_4 : Inhabited operation]
    (opSeq : Type)
    [inst_5 : Inhabited opSeq]
    (commitStamp : Type)
    [inst_6 : Inhabited commitStamp]
    (txnOrder : Type)
    [inst_7 : Inhabited txnOrder]
    (versionValue : Type)
    [inst_8 : Inhabited versionValue]
    (participantSeq : Type)
    [inst_9 : Inhabited participantSeq]
    (shardSeq : Type)
    [inst_10 : Inhabited shardSeq]
    (request : Type)
    [inst_11 : Inhabited request]
    (requestSeq : Type)
    [inst_12 : Inhabited requestSeq]
    (logEntry : Type)
    [inst_13 : Inhabited logEntry]
    (logSeq : Type)
    [inst_14 : Inhabited logSeq]
    (writeMap : Type)
    [inst_15 : Inhabited writeMap]
    (snapshotMap : Type)
    [inst_16 : Inhabited snapshotMap]
    (timestampSet : Type)
    [inst_17 : Inhabited timestampSet]
    (stampSet : Type)
    [inst_18 : Inhabited stampSet]
    (status : Type)
    [inst_19 : Inhabited status]
    [timestamps : TLA.FinSet ℤ timestampSet]
    [stamps : TLA.FinSet commitStamp stampSet]
    [timestampMembers : TLA.FinSetMembers ℤ timestampSet]
    [stampMembers : TLA.FinSetMembers commitStamp stampSet]
    [writes : TLA.FinMap key versionValue writeMap]
    [sq : TLA.TSeq shard shardSeq]
    [rq : TLA.TSeq request requestSeq]
    [lq : TLA.TSeq logEntry logSeq]
    [oq : TLA.TSeq operation opSeq]
    [tq : TLA.TSeq txid txnOrder]
    [status_Enum : MongoDB_v2.status_EnumClass status]
    (s : shard)
    (tid : txid)
    (x : shard)
    (x_1 : ℤ)
    (x_2 : ℤ)
    (hguard10 : x_1 + 1 > x_2)
    (noVersion : versionValue)
    (participantsEmpty : participantSeq)
    (participantsLen : participantSeq → ℤ)
    (participantShard : participantSeq → ℤ → shard)
    (participantOps : participantSeq → ℤ → MongoDBData.OpSet)
    (hasParticipant : participantSeq → shard → Bool)
    (updateParticipants : participantSeq → shard → MongoDBData.ReqOp → participantSeq)
    (participantShards : participantSeq → shardSeq)
    (hasShard : shardSeq → shard → Bool)
    (makeRequest : key → MongoDBData.ReqOp → shard → Bool → Bool → ℤ → request)
    (makeCoordRequest : shard → shardSeq → request)
    (isCoordEntry : request → Bool)
    (reqKey : request → key)
    (reqOp : request → MongoDBData.ReqOp)
    (reqShard : request → shard)
    (reqCoord : request → Bool)
    (reqStart : request → Bool)
    (reqReadTs : request → ℤ)
    (reqParticipants : request → shardSeq)
    (makePrepare : ℤ → txid → logEntry)
    (makeCommit : writeMap → ℤ → txid → logEntry)
    (makeDurableCommit : writeMap → ℤ → txid → ℤ → logEntry)
    (logKind : logEntry → MongoDBData.LogKind)
    (logTs : logEntry → ℤ)
    (logTxn : logEntry → txid)
    (logData : logEntry → writeMap)
    (logDurableTs : logEntry → ℤ)
    (snapshotEmpty : snapshotMap)
    (readSnapshot : logSeq → ℤ → snapshotMap)
    (snapshotAt : snapshotMap → key → versionValue)
    (snapshotHasWrite : snapshotMap → key → Bool)
    (snapshotPut : snapshotMap → key → versionValue → snapshotMap)
    (snapshotWrites : snapshotMap → writeMap)
    (logReadPrefix : logSeq → key → ℤ → ℤ → versionValue)
    (noCommitStamp : commitStamp)
    (stampValue : commitStamp → ℤ)
    (allowedTimestamps : timestampSet)
    (emptyMaxChoice : ℤ)
    (maxCommittedTimestamp : logSeq → ℤ)
    (participants_length_nonneg : ∀ (p : participantSeq), 0 ≤ participantsLen p)
    (participants_empty_length : participantsLen participantsEmpty = 0)
    (participants_extensional : ∀ (p q : participantSeq), participantsLen p = participantsLen q → (∀ (i : ℤ),
      1 ≤ i → i ≤ participantsLen p → participantShard p i = participantShard q i ∧ participantOps p i =
      participantOps q i) → p = q)
    (has_participant : ∀ (p : participantSeq) (s : shard), hasParticipant p s = Bool.true ↔ ∃ i, 1 ≤ i ∧ i ≤
      participantsLen p ∧ participantShard p i = s)
    (participants_update_length : ∀ (p : participantSeq) (s : shard) (o : MongoDBData.ReqOp), participantsLen (updateParticipants p s o) = participantsLen p + if hasParticipant p s = Bool.true then 0 else 1)
    (participants_update_shard : ∀ (p : participantSeq) (s : shard) (o : MongoDBData.ReqOp) (i : ℤ), 1 ≤ i → i
      ≤ participantsLen p → participantShard (updateParticipants p s o) i = participantShard p i)
    (participants_update_last : ∀ (p : participantSeq) (s : shard) (o : MongoDBData.ReqOp), ¬hasParticipant p
      s = Bool.true → participantShard (updateParticipants p s o) (participantsLen p + 1) = s ∧ participantOps
      (updateParticipants p s o) (participantsLen p + 1) = MongoDBData.OpSet.singleton o)
    (participant_shards_length : ∀ (p : participantSeq), TLA.TSeq.len (participantShards p) = participantsLen
      p)
    (participant_shards_entry : ∀ (p : participantSeq) (i : ℤ), 1 ≤ i → i ≤ participantsLen p → TLA.TSeq.nth
      (participantShards p) i = participantShard p i)
    (shards_length_nonneg : ∀ (s : shardSeq), 0 ≤ TLA.TSeq.len s)
    (shards_empty_length : TLA.TSeq.len (σ := shardSeq) TLA.TSeq.empty = 0)
    (shards_extensional : ∀ (s t : shardSeq), TLA.TSeq.len s = TLA.TSeq.len t → (∀ (i : ℤ), 1 ≤ i → i ≤
      TLA.TSeq.len s → TLA.TSeq.nth s i = TLA.TSeq.nth t i) → s = t)
    (shards_append_length : ∀ (s : shardSeq) (x : shard), TLA.TSeq.len (TLA.TSeq.append s x) = TLA.TSeq.len s
      + 1)
    (shards_append_before : ∀ (s : shardSeq) (x : shard) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth
      (TLA.TSeq.append s x) i = TLA.TSeq.nth s i)
    (shards_append_last : ∀ (s : shardSeq) (x : shard), TLA.TSeq.nth (TLA.TSeq.append s x) (TLA.TSeq.len s +
      1) = x)
    (has_shard : ∀ (s : shardSeq) (x : shard), hasShard s x = Bool.true ↔ ∃ i, 1 ≤ i ∧ i ≤ TLA.TSeq.len s ∧
      TLA.TSeq.nth s i = x)
    (request_fields : ∀ (k : key) (o : MongoDBData.ReqOp) (s : shard) (c f : Bool) (ts : ℤ), ¬isCoordEntry
      (makeRequest k o s c f ts) = Bool.true ∧ reqKey (makeRequest k o s c f ts) = k ∧ reqOp (makeRequest k o
      s c f ts) = o ∧ reqShard (makeRequest k o s c f ts) = s ∧ reqCoord (makeRequest k o s c f ts) = c ∧
      reqStart (makeRequest k o s c f ts) = f ∧ reqReadTs (makeRequest k o s c f ts) = ts)
    (coord_request_fields : ∀ (s : shard) (p : shardSeq), isCoordEntry (makeCoordRequest s p) = Bool.true ∧
      reqOp (makeCoordRequest s p) = MongoDBData.ReqOp.coordCommit ∧ reqShard (makeCoordRequest s p) = s ∧
      reqParticipants (makeCoordRequest s p) = p)
    (request_eta : ∀ (e : request), (¬isCoordEntry e = Bool.true → makeRequest (reqKey e) (reqOp e) (reqShard
      e) (reqCoord e) (reqStart e) (reqReadTs e) = e) ∧ (isCoordEntry e = Bool.true → makeCoordRequest
      (reqShard e) (reqParticipants e) = e))
    (requests_length_nonneg : ∀ (s : requestSeq), 0 ≤ TLA.TSeq.len s)
    (requests_empty_length : TLA.TSeq.len (σ := requestSeq) TLA.TSeq.empty = 0)
    (requests_extensional : ∀ (s t : requestSeq), TLA.TSeq.len s = TLA.TSeq.len t → (∀ (i : ℤ), 1 ≤ i → i ≤
      TLA.TSeq.len s → TLA.TSeq.nth s i = TLA.TSeq.nth t i) → s = t)
    (requests_append_length : ∀ (s : requestSeq) (x : request), TLA.TSeq.len (TLA.TSeq.append s x) =
      TLA.TSeq.len s + 1)
    (requests_append_before : ∀ (s : requestSeq) (x : request) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s →
      TLA.TSeq.nth (TLA.TSeq.append s x) i = TLA.TSeq.nth s i)
    (requests_append_last : ∀ (s : requestSeq) (x : request), TLA.TSeq.nth (TLA.TSeq.append s x) (TLA.TSeq.len
      s + 1) = x)
    (requests_tail_length : ∀ (s : requestSeq), 0 < TLA.TSeq.len s → TLA.TSeq.len (TLA.TSeq.tail s) =
      TLA.TSeq.len s - 1)
    (requests_tail_entry : ∀ (s : requestSeq) (i : ℤ), 1 ≤ i → i < TLA.TSeq.len s → TLA.TSeq.nth
      (TLA.TSeq.tail s) i = TLA.TSeq.nth s (i + 1))
    (prepare_fields : ∀ (ts : ℤ) (t : txid), logKind (makePrepare ts t) = MongoDBData.LogKind.prepare ∧ logTs
      (makePrepare ts t) = ts ∧ logTxn (makePrepare ts t) = t)
    (commit_fields : ∀ (d : writeMap) (ts : ℤ) (t : txid), logKind (makeCommit d ts t) =
      MongoDBData.LogKind.commit ∧ logTs (makeCommit d ts t) = ts ∧ logTxn (makeCommit d ts t) = t ∧ logData
      (makeCommit d ts t) = d)
    (durable_commit_fields : ∀ (d : writeMap) (ts : ℤ) (t : txid) (durable : ℤ), logKind (makeDurableCommit d
      ts t durable) = MongoDBData.LogKind.commitDurable ∧ logTs (makeDurableCommit d ts t durable) = ts ∧
      logTxn (makeDurableCommit d ts t durable) = t ∧ logData (makeDurableCommit d ts t durable) = d ∧
      logDurableTs (makeDurableCommit d ts t durable) = durable)
    (log_entry_eta : ∀ (e : logEntry), (logKind e = MongoDBData.LogKind.prepare → makePrepare (logTs e)
      (logTxn e) = e) ∧ (logKind e = MongoDBData.LogKind.commit → makeCommit (logData e) (logTs e) (logTxn e)
      = e) ∧ (logKind e = MongoDBData.LogKind.commitDurable → makeDurableCommit (logData e) (logTs e) (logTxn
      e) (logDurableTs e) = e))
    (log_length_nonneg : ∀ (s : logSeq), 0 ≤ TLA.TSeq.len s)
    (log_empty_length : TLA.TSeq.len (σ := logSeq) TLA.TSeq.empty = 0)
    (log_extensional : ∀ (s t : logSeq), TLA.TSeq.len s = TLA.TSeq.len t → (∀ (i : ℤ), 1 ≤ i → i ≤
      TLA.TSeq.len s → TLA.TSeq.nth s i = TLA.TSeq.nth t i) → s = t)
    (log_append_length : ∀ (s : logSeq) (x : logEntry), TLA.TSeq.len (TLA.TSeq.append s x) = TLA.TSeq.len s +
      1)
    (log_append_before : ∀ (s : logSeq) (x : logEntry) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth
      (TLA.TSeq.append s x) i = TLA.TSeq.nth s i)
    (log_append_last : ∀ (s : logSeq) (x : logEntry), TLA.TSeq.nth (TLA.TSeq.append s x) (TLA.TSeq.len s + 1)
      = x)
    (snapshot_extensional : ∀ (a b : snapshotMap), (∀ (k : key), snapshotHasWrite a k = Bool.true ↔
      snapshotHasWrite b k = Bool.true) → (∀ (k : key), snapshotAt a k = snapshotAt b k) → a = b)
    (snapshot_empty : ∀ (k : key), ¬snapshotHasWrite snapshotEmpty k = Bool.true ∧ snapshotAt snapshotEmpty k
      = noVersion)
    (snapshot_read : ∀ (l : logSeq) (ts : ℤ) (k : key), ¬snapshotHasWrite (readSnapshot l ts) k = Bool.true ∧
      snapshotAt (readSnapshot l ts) k = logReadPrefix l k ts (TLA.TSeq.len l))
    (snapshot_put_domain : ∀ (m : snapshotMap) (k j : key) (v : versionValue), snapshotHasWrite (snapshotPut m
      k v) j = Bool.true ↔ j = k ∨ snapshotHasWrite m j = Bool.true)
    (snapshot_writes_domain : ∀ (m : snapshotMap) (k : key), TLA.FinMap.has k (snapshotWrites m) = Bool.true ↔
      snapshotHasWrite m k = Bool.true)
    (snapshot_writes_value : ∀ (m : snapshotMap) (k : key), snapshotHasWrite m k = Bool.true →
      TLA.FinMap.lookup (snapshotWrites m) k = snapshotAt m k)
    (log_read_zero : ∀ (l : logSeq) (k : key) (ts : ℤ), logReadPrefix l k ts 0 = noVersion)
    (log_read_hit : ∀ (l : logSeq) (k : key) (ts i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len l → logKind (TLA.TSeq.nth l
      i) ≠ MongoDBData.LogKind.prepare ∧ TLA.FinMap.has k (logData (TLA.TSeq.nth l i)) = Bool.true ∧ logTs
      (TLA.TSeq.nth l i) ≤ ts → logReadPrefix l k ts i = TLA.FinMap.lookup (logData (TLA.TSeq.nth l i)) k)
    (log_read_miss : ∀ (l : logSeq) (k : key) (ts i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len l → ¬(logKind (TLA.TSeq.nth
      l i) ≠ MongoDBData.LogKind.prepare ∧ TLA.FinMap.has k (logData (TLA.TSeq.nth l i)) = Bool.true ∧ logTs
      (TLA.TSeq.nth l i) ≤ ts) → logReadPrefix l k ts i = logReadPrefix l k ts (i - 1))
    (timestamps_natural : ∀ (ts : ℤ), TLA.FinSet.mem ts allowedTimestamps = Bool.true → 0 ≤ ts)
    (op_length_nonneg : ∀ (s : opSeq), 0 ≤ TLA.TSeq.len s)
    (op_empty_length : TLA.TSeq.len (σ := opSeq) TLA.TSeq.empty = 0)
    (op_extensional : ∀ (s t : opSeq), TLA.TSeq.len s = TLA.TSeq.len t → (∀ (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len
      s → TLA.TSeq.nth s i = TLA.TSeq.nth t i) → s = t)
    (op_append_length : ∀ (s : opSeq) (x : operation), TLA.TSeq.len (TLA.TSeq.append s x) = TLA.TSeq.len s +
      1)
    (op_append_before : ∀ (s : opSeq) (x : operation) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth
      (TLA.TSeq.append s x) i = TLA.TSeq.nth s i)
    (op_append_last : ∀ (s : opSeq) (x : operation), TLA.TSeq.nth (TLA.TSeq.append s x) (TLA.TSeq.len s + 1) =
      x)
    (op_concat_length : ∀ (s t : opSeq), TLA.TSeq.len (TLA.TSeq.concat s t) = TLA.TSeq.len s + TLA.TSeq.len t)
    (op_concat_left : ∀ (s t : opSeq) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth (TLA.TSeq.concat s t)
      i = TLA.TSeq.nth s i)
    (op_concat_right : ∀ (s t : opSeq) (i : ℤ), TLA.TSeq.len s < i → i ≤ TLA.TSeq.len s + TLA.TSeq.len t →
      TLA.TSeq.nth (TLA.TSeq.concat s t) i = TLA.TSeq.nth t (i - TLA.TSeq.len s))
    (order_length_nonneg : ∀ (s : txnOrder), 0 ≤ TLA.TSeq.len s)
    (order_empty_length : TLA.TSeq.len (σ := txnOrder) TLA.TSeq.empty = 0)
    (order_extensional : ∀ (s t : txnOrder), TLA.TSeq.len s = TLA.TSeq.len t → (∀ (i : ℤ), 1 ≤ i → i ≤
      TLA.TSeq.len s → TLA.TSeq.nth s i = TLA.TSeq.nth t i) → s = t)
    (order_append_length : ∀ (s : txnOrder) (x : txid), TLA.TSeq.len (TLA.TSeq.append s x) = TLA.TSeq.len s +
      1)
    (order_append_before : ∀ (s : txnOrder) (x : txid) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth
      (TLA.TSeq.append s x) i = TLA.TSeq.nth s i)
    (order_append_last : ∀ (s : txnOrder) (x : txid), TLA.TSeq.nth (TLA.TSeq.append s x) (TLA.TSeq.len s + 1)
      = x)
    (max_committed_timestamp : ∀ (entries : logSeq), ((∃ i, 1 ≤ i ∧ i ≤ TLA.TSeq.len entries ∧ logKind
      (TLA.TSeq.nth entries i) ≠ MongoDBData.LogKind.prepare ∧ logTs (TLA.TSeq.nth entries i) =
      maxCommittedTimestamp entries) ∧ ∀ (x : ℤ), (∃ i, 1 ≤ i ∧ i ≤ TLA.TSeq.len entries ∧ logKind
      (TLA.TSeq.nth entries i) ≠ MongoDBData.LogKind.prepare ∧ logTs (TLA.TSeq.nth entries i) = x) → x ≤
      maxCommittedTimestamp entries) ∨ (¬∃ x i, 1 ≤ i ∧ i ≤ TLA.TSeq.len entries ∧ logKind (TLA.TSeq.nth
      entries i) ≠ MongoDBData.LogKind.prepare ∧ logTs (TLA.TSeq.nth entries i) = x) ∧ maxCommittedTimestamp
      entries = emptyMaxChoice)
    (rTxnReadTs : router → txid → commitStamp)
    (shardTxnReqs : shard → txid → requestSeq)
    (shardTxns : shard → txid → Bool)
    (shardPreparedTxns : shard → txid → Bool)
    (aborted : shard → txid → Bool)
    (msgsPrepare : shard → txid → shard → Bool)
    (log : shard → logSeq)
    (snapActive : shard → txid → Bool)
    (snapAborted : shard → txid → Bool)
    (snapPrepared : shard → txid → Bool)
    (snapTs : shard → txid → ℤ)
    (stableTs : shard → ℤ)
    (hguard0 : msgsPrepare s tid x = Bool.true)
    (hguard1 : shardTxns s tid = Bool.true)
    (hguard2 : ¬shardPreparedTxns s tid = Bool.true)
    (hguard3 : ¬aborted s tid = Bool.true)
    (hguard5 : x_1 + 1 > stableTs s)
    (hguard6 : snapActive s tid = Bool.true)
    (hguard7 : ¬snapPrepared s tid = Bool.true)
    (hguard8 : ¬snapAborted s tid = Bool.true)
    (router_ts_allowed : ∀ (R : router) (T : txid), rTxnReadTs R T ≠ noCommitStamp → TLA.FinSet.mem
      (stampValue (rTxnReadTs R T)) allowedTimestamps = Bool.true)
    (req_ts_allowed : ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I → I ≤ TLA.TSeq.len (shardTxnReqs S T) →
      ¬isCoordEntry (TLA.TSeq.nth (shardTxnReqs S T) I) = Bool.true → TLA.FinSet.mem (reqReadTs (TLA.TSeq.nth
      (shardTxnReqs S T) I)) allowedTimestamps = Bool.true)
    (active_ts_allowed : ∀ (S : shard) (T : txid), snapActive S T = Bool.true → TLA.FinSet.mem (snapTs S T)
      allowedTimestamps = Bool.true)
    (participants_update_ops : ∀ (p : participantSeq) (s : shard) (o : MongoDBData.ReqOp) (i : ℤ), 1 ≤ i → i ≤ participantsLen p → participantOps (updateParticipants p s o) i = if participantShard p i = s then (participantOps p i).insert o else participantOps p i)
    (snapshot_put_value : ∀ (m : snapshotMap) (k j : key) (v : versionValue), snapshotAt (snapshotPut m k v) j = if j = k then v else snapshotAt m j)
    (enum_ne_0 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.write)
    (enum_ne_1 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.coordCommit)
    (enum_ne_2 : MongoDBData.ReqOp.write ≠ MongoDBData.ReqOp.coordCommit)
    (enum_ne_3 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commit)
    (enum_ne_4 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commitDurable)
    (enum_ne_5 : MongoDBData.LogKind.commit ≠ MongoDBData.LogKind.commitDurable)
    (lam0 : ℤ → Prop)
    (hguard4 : MongoDBData.IsTimestampMaximum lam0 emptyMaxChoice x_1)
    (lam0_pt : ∀ (ts : ℤ), lam0 ts = ((∃ i, 1 ≤ i ∧ i ≤ TLA.TSeq.len (log s) ∧ logTs (TLA.TSeq.nth (log s) i)
      = ts) ∨ ∃ t, (if snapActive s t = Bool.true then snapTs s t else 0) = ts))
    (lam1 : ℤ → Prop)
    (hguard9 : MongoDBData.IsTimestampMaximum lam1 emptyMaxChoice x_2)
    (lam1_pt : ∀ (ts : ℤ), lam1 ts = ∃ t, (if snapActive s t = Bool.true then snapTs s t else 0) = ts) :
    (∀ (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len (log s) → logTs (TLA.TSeq.nth (log s) i) ≤ x_1) ∧ ∀ (t : txid),
      snapActive s t = Bool.true → snapTs s t ≤ x_1 := by
  unfold MongoDBData.IsTimestampMaximum at hguard4
  have hlist : ∀ (l : List ℤ), ∃ B : ℤ, ∀ a ∈ l, a ≤ B := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨B, hB⟩ := ih
      exact ⟨max a B, by
        intro x hx
        rcases List.mem_cons.mp hx with h | h
        · subst h; exact le_max_left _ _
        · exact le_trans (hB x h) (le_max_right _ _)⟩
  have hallowed : ∃ Bs : ℤ, ∀ x : ℤ, FinSet.mem x allowedTimestamps = true → x ≤ Bs := by
    obtain ⟨B, hB⟩ := hlist ((timestampMembers.enumerate allowedTimestamps).allValues.map Subtype.val)
    refine ⟨B, fun x hx => hB x ?_⟩
    exact List.mem_map.mpr ⟨⟨x, hx⟩, (timestampMembers.enumerate allowedTimestamps).complete ⟨x, hx⟩, rfl⟩
  have hlog : ∀ n : ℕ, ∃ B : ℤ, ∀ i : ℤ, 1 ≤ i → i ≤ (n : ℤ) → logTs (TSeq.nth (log s) i) ≤ B := by
    intro n
    induction n with
    | zero => exact ⟨0, fun i h1 h2 => by omega⟩
    | succ n ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨max B (logTs (TSeq.nth (log s) ((n : ℤ) + 1))), fun i h1 h2 => ?_⟩
      by_cases h : i ≤ (n : ℤ)
      · exact le_trans (hB i h1 h) (le_max_left _ _)
      · have : i = (n : ℤ) + 1 := by push_cast at h2; omega
        subst this; exact le_max_right _ _
  have hbound : ∃ B : ℤ, ∀ y, lam0 y → y ≤ B := by
    obtain ⟨Bs, hBs⟩ := hallowed
    obtain ⟨Bl, hBl⟩ := hlog (TSeq.len (log s)).toNat
    refine ⟨max (max Bs 0) Bl, fun y hy => ?_⟩
    rw [lam0_pt] at hy
    rcases hy with ⟨i, h1, h2, h3⟩ | ⟨t, h3⟩
    · have := hBl i h1 (by have := log_length_nonneg (log s); omega)
      rw [h3] at this
      omega
    · rw [← h3]
      by_cases ha : snapActive s t = true
      · rw [if_pos ha]
        have := hBs _ (active_ts_allowed s t ha)
        omega
      · rw [if_neg ha]
        omega
  have hmax : (∃ x, lam0 x) → ∃ x, lam0 x ∧ ∀ y, lam0 y → y ≤ x := by
    classical
    intro hex
    exact Int.exists_greatest_of_bdd hbound hex
  have hsub : ∀ ts, lam0 ts → ts ≤ x_1 := by
    intro ts hts
    rcases hguard4 with ⟨_, h⟩ | ⟨hno, _⟩
    · exact h ts hts
    · exact absurd (hmax ⟨ts, hts⟩) hno
  constructor
  · intro i h1 h2
    apply hsub
    rw [lam0_pt]
    exact Or.inl ⟨i, h1, h2, rfl⟩
  · intro t ht
    apply hsub
    rw [lam0_pt]
    exact Or.inr ⟨t, by simp [ht]⟩

@[chain_leaf]
theorem ShardTxnCommit.path0.«guard.1»
    (key : Type)
    [inst : Inhabited key]
    (txid : Type)
    [inst_1 : Inhabited txid]
    (router : Type)
    [inst_2 : Inhabited router]
    (shard : Type)
    [inst_3 : Inhabited shard]
    (operation : Type)
    [inst_4 : Inhabited operation]
    (opSeq : Type)
    [inst_5 : Inhabited opSeq]
    (commitStamp : Type)
    [inst_6 : Inhabited commitStamp]
    (txnOrder : Type)
    [inst_7 : Inhabited txnOrder]
    (versionValue : Type)
    [inst_8 : Inhabited versionValue]
    (participantSeq : Type)
    [inst_9 : Inhabited participantSeq]
    (shardSeq : Type)
    [inst_10 : Inhabited shardSeq]
    (request : Type)
    [inst_11 : Inhabited request]
    (requestSeq : Type)
    [inst_12 : Inhabited requestSeq]
    (logEntry : Type)
    [inst_13 : Inhabited logEntry]
    (logSeq : Type)
    [inst_14 : Inhabited logSeq]
    (writeMap : Type)
    [inst_15 : Inhabited writeMap]
    (snapshotMap : Type)
    [inst_16 : Inhabited snapshotMap]
    (timestampSet : Type)
    [inst_17 : Inhabited timestampSet]
    (stampSet : Type)
    [inst_18 : Inhabited stampSet]
    (status : Type)
    [inst_19 : Inhabited status]
    [timestamps : TLA.FinSet ℤ timestampSet]
    [stamps : TLA.FinSet commitStamp stampSet]
    [timestampMembers : TLA.FinSetMembers ℤ timestampSet]
    [stampMembers : TLA.FinSetMembers commitStamp stampSet]
    [writes : TLA.FinMap key versionValue writeMap]
    [sq : TLA.TSeq shard shardSeq]
    [rq : TLA.TSeq request requestSeq]
    [lq : TLA.TSeq logEntry logSeq]
    [oq : TLA.TSeq operation opSeq]
    [tq : TLA.TSeq txid txnOrder]
    [status_Enum : MongoDB_v2.status_EnumClass status]
    (s : shard)
    (tid : txid)
    (x_1 : ℤ)
    (noVersion : versionValue)
    (participantsEmpty : participantSeq)
    (participantsLen : participantSeq → ℤ)
    (participantShard : participantSeq → ℤ → shard)
    (participantOps : participantSeq → ℤ → MongoDBData.OpSet)
    (hasParticipant : participantSeq → shard → Bool)
    (updateParticipants : participantSeq → shard → MongoDBData.ReqOp → participantSeq)
    (participantShards : participantSeq → shardSeq)
    (hasShard : shardSeq → shard → Bool)
    (makeRequest : key → MongoDBData.ReqOp → shard → Bool → Bool → ℤ → request)
    (makeCoordRequest : shard → shardSeq → request)
    (isCoordEntry : request → Bool)
    (reqKey : request → key)
    (reqOp : request → MongoDBData.ReqOp)
    (reqShard : request → shard)
    (reqCoord : request → Bool)
    (reqStart : request → Bool)
    (reqReadTs : request → ℤ)
    (reqParticipants : request → shardSeq)
    (makePrepare : ℤ → txid → logEntry)
    (makeCommit : writeMap → ℤ → txid → logEntry)
    (makeDurableCommit : writeMap → ℤ → txid → ℤ → logEntry)
    (logKind : logEntry → MongoDBData.LogKind)
    (logTs : logEntry → ℤ)
    (logTxn : logEntry → txid)
    (logData : logEntry → writeMap)
    (logDurableTs : logEntry → ℤ)
    (snapshotEmpty : snapshotMap)
    (readSnapshot : logSeq → ℤ → snapshotMap)
    (snapshotAt : snapshotMap → key → versionValue)
    (snapshotHasWrite : snapshotMap → key → Bool)
    (snapshotPut : snapshotMap → key → versionValue → snapshotMap)
    (snapshotWrites : snapshotMap → writeMap)
    (logReadPrefix : logSeq → key → ℤ → ℤ → versionValue)
    (makeOperation : MongoDBData.OpKind → key → versionValue → operation)
    (operationKind : operation → MongoDBData.OpKind)
    (operationKey : operation → key)
    (operationValue : operation → versionValue)
    (noCommitStamp : commitStamp)
    (stampValue : commitStamp → ℤ)
    (allowedTimestamps : timestampSet)
    (emptyMaxChoice : ℤ)
    (maxCommittedTimestamp : logSeq → ℤ)
    (participants_length_nonneg : ∀ (p : participantSeq), 0 ≤ participantsLen p)
    (participants_empty_length : participantsLen participantsEmpty = 0)
    (participants_extensional : ∀ (p q : participantSeq), participantsLen p = participantsLen q → (∀ (i : ℤ),
      1 ≤ i → i ≤ participantsLen p → participantShard p i = participantShard q i ∧ participantOps p i =
      participantOps q i) → p = q)
    (has_participant : ∀ (p : participantSeq) (s : shard), hasParticipant p s = Bool.true ↔ ∃ i, 1 ≤ i ∧ i ≤
      participantsLen p ∧ participantShard p i = s)
    (participants_update_length : ∀ (p : participantSeq) (s : shard) (o : MongoDBData.ReqOp), participantsLen (updateParticipants p s o) = participantsLen p + if hasParticipant p s = Bool.true then 0 else 1)
    (participants_update_shard : ∀ (p : participantSeq) (s : shard) (o : MongoDBData.ReqOp) (i : ℤ), 1 ≤ i → i
      ≤ participantsLen p → participantShard (updateParticipants p s o) i = participantShard p i)
    (participants_update_last : ∀ (p : participantSeq) (s : shard) (o : MongoDBData.ReqOp), ¬hasParticipant p
      s = Bool.true → participantShard (updateParticipants p s o) (participantsLen p + 1) = s ∧ participantOps
      (updateParticipants p s o) (participantsLen p + 1) = MongoDBData.OpSet.singleton o)
    (participant_shards_length : ∀ (p : participantSeq), TLA.TSeq.len (participantShards p) = participantsLen
      p)
    (participant_shards_entry : ∀ (p : participantSeq) (i : ℤ), 1 ≤ i → i ≤ participantsLen p → TLA.TSeq.nth
      (participantShards p) i = participantShard p i)
    (shards_length_nonneg : ∀ (s : shardSeq), 0 ≤ TLA.TSeq.len s)
    (shards_empty_length : TLA.TSeq.len (σ := shardSeq) TLA.TSeq.empty = 0)
    (shards_extensional : ∀ (s t : shardSeq), TLA.TSeq.len s = TLA.TSeq.len t → (∀ (i : ℤ), 1 ≤ i → i ≤
      TLA.TSeq.len s → TLA.TSeq.nth s i = TLA.TSeq.nth t i) → s = t)
    (shards_append_length : ∀ (s : shardSeq) (x : shard), TLA.TSeq.len (TLA.TSeq.append s x) = TLA.TSeq.len s
      + 1)
    (shards_append_before : ∀ (s : shardSeq) (x : shard) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth
      (TLA.TSeq.append s x) i = TLA.TSeq.nth s i)
    (shards_append_last : ∀ (s : shardSeq) (x : shard), TLA.TSeq.nth (TLA.TSeq.append s x) (TLA.TSeq.len s +
      1) = x)
    (has_shard : ∀ (s : shardSeq) (x : shard), hasShard s x = Bool.true ↔ ∃ i, 1 ≤ i ∧ i ≤ TLA.TSeq.len s ∧
      TLA.TSeq.nth s i = x)
    (request_fields : ∀ (k : key) (o : MongoDBData.ReqOp) (s : shard) (c f : Bool) (ts : ℤ), ¬isCoordEntry
      (makeRequest k o s c f ts) = Bool.true ∧ reqKey (makeRequest k o s c f ts) = k ∧ reqOp (makeRequest k o
      s c f ts) = o ∧ reqShard (makeRequest k o s c f ts) = s ∧ reqCoord (makeRequest k o s c f ts) = c ∧
      reqStart (makeRequest k o s c f ts) = f ∧ reqReadTs (makeRequest k o s c f ts) = ts)
    (coord_request_fields : ∀ (s : shard) (p : shardSeq), isCoordEntry (makeCoordRequest s p) = Bool.true ∧
      reqOp (makeCoordRequest s p) = MongoDBData.ReqOp.coordCommit ∧ reqShard (makeCoordRequest s p) = s ∧
      reqParticipants (makeCoordRequest s p) = p)
    (request_eta : ∀ (e : request), (¬isCoordEntry e = Bool.true → makeRequest (reqKey e) (reqOp e) (reqShard
      e) (reqCoord e) (reqStart e) (reqReadTs e) = e) ∧ (isCoordEntry e = Bool.true → makeCoordRequest
      (reqShard e) (reqParticipants e) = e))
    (requests_length_nonneg : ∀ (s : requestSeq), 0 ≤ TLA.TSeq.len s)
    (requests_empty_length : TLA.TSeq.len (σ := requestSeq) TLA.TSeq.empty = 0)
    (requests_extensional : ∀ (s t : requestSeq), TLA.TSeq.len s = TLA.TSeq.len t → (∀ (i : ℤ), 1 ≤ i → i ≤
      TLA.TSeq.len s → TLA.TSeq.nth s i = TLA.TSeq.nth t i) → s = t)
    (requests_append_length : ∀ (s : requestSeq) (x : request), TLA.TSeq.len (TLA.TSeq.append s x) =
      TLA.TSeq.len s + 1)
    (requests_append_before : ∀ (s : requestSeq) (x : request) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s →
      TLA.TSeq.nth (TLA.TSeq.append s x) i = TLA.TSeq.nth s i)
    (requests_append_last : ∀ (s : requestSeq) (x : request), TLA.TSeq.nth (TLA.TSeq.append s x) (TLA.TSeq.len
      s + 1) = x)
    (requests_tail_length : ∀ (s : requestSeq), 0 < TLA.TSeq.len s → TLA.TSeq.len (TLA.TSeq.tail s) =
      TLA.TSeq.len s - 1)
    (requests_tail_entry : ∀ (s : requestSeq) (i : ℤ), 1 ≤ i → i < TLA.TSeq.len s → TLA.TSeq.nth
      (TLA.TSeq.tail s) i = TLA.TSeq.nth s (i + 1))
    (prepare_fields : ∀ (ts : ℤ) (t : txid), logKind (makePrepare ts t) = MongoDBData.LogKind.prepare ∧ logTs
      (makePrepare ts t) = ts ∧ logTxn (makePrepare ts t) = t)
    (commit_fields : ∀ (d : writeMap) (ts : ℤ) (t : txid), logKind (makeCommit d ts t) =
      MongoDBData.LogKind.commit ∧ logTs (makeCommit d ts t) = ts ∧ logTxn (makeCommit d ts t) = t ∧ logData
      (makeCommit d ts t) = d)
    (durable_commit_fields : ∀ (d : writeMap) (ts : ℤ) (t : txid) (durable : ℤ), logKind (makeDurableCommit d
      ts t durable) = MongoDBData.LogKind.commitDurable ∧ logTs (makeDurableCommit d ts t durable) = ts ∧
      logTxn (makeDurableCommit d ts t durable) = t ∧ logData (makeDurableCommit d ts t durable) = d ∧
      logDurableTs (makeDurableCommit d ts t durable) = durable)
    (log_entry_eta : ∀ (e : logEntry), (logKind e = MongoDBData.LogKind.prepare → makePrepare (logTs e)
      (logTxn e) = e) ∧ (logKind e = MongoDBData.LogKind.commit → makeCommit (logData e) (logTs e) (logTxn e)
      = e) ∧ (logKind e = MongoDBData.LogKind.commitDurable → makeDurableCommit (logData e) (logTs e) (logTxn
      e) (logDurableTs e) = e))
    (log_length_nonneg : ∀ (s : logSeq), 0 ≤ TLA.TSeq.len s)
    (log_empty_length : TLA.TSeq.len (σ := logSeq) TLA.TSeq.empty = 0)
    (log_extensional : ∀ (s t : logSeq), TLA.TSeq.len s = TLA.TSeq.len t → (∀ (i : ℤ), 1 ≤ i → i ≤
      TLA.TSeq.len s → TLA.TSeq.nth s i = TLA.TSeq.nth t i) → s = t)
    (log_append_length : ∀ (s : logSeq) (x : logEntry), TLA.TSeq.len (TLA.TSeq.append s x) = TLA.TSeq.len s +
      1)
    (log_append_before : ∀ (s : logSeq) (x : logEntry) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth
      (TLA.TSeq.append s x) i = TLA.TSeq.nth s i)
    (log_append_last : ∀ (s : logSeq) (x : logEntry), TLA.TSeq.nth (TLA.TSeq.append s x) (TLA.TSeq.len s + 1)
      = x)
    (snapshot_extensional : ∀ (a b : snapshotMap), (∀ (k : key), snapshotHasWrite a k = Bool.true ↔
      snapshotHasWrite b k = Bool.true) → (∀ (k : key), snapshotAt a k = snapshotAt b k) → a = b)
    (snapshot_empty : ∀ (k : key), ¬snapshotHasWrite snapshotEmpty k = Bool.true ∧ snapshotAt snapshotEmpty k
      = noVersion)
    (snapshot_read : ∀ (l : logSeq) (ts : ℤ) (k : key), ¬snapshotHasWrite (readSnapshot l ts) k = Bool.true ∧
      snapshotAt (readSnapshot l ts) k = logReadPrefix l k ts (TLA.TSeq.len l))
    (snapshot_put_domain : ∀ (m : snapshotMap) (k j : key) (v : versionValue), snapshotHasWrite (snapshotPut m
      k v) j = Bool.true ↔ j = k ∨ snapshotHasWrite m j = Bool.true)
    (snapshot_writes_domain : ∀ (m : snapshotMap) (k : key), TLA.FinMap.has k (snapshotWrites m) = Bool.true ↔
      snapshotHasWrite m k = Bool.true)
    (snapshot_writes_value : ∀ (m : snapshotMap) (k : key), snapshotHasWrite m k = Bool.true →
      TLA.FinMap.lookup (snapshotWrites m) k = snapshotAt m k)
    (log_read_zero : ∀ (l : logSeq) (k : key) (ts : ℤ), logReadPrefix l k ts 0 = noVersion)
    (log_read_hit : ∀ (l : logSeq) (k : key) (ts i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len l → logKind (TLA.TSeq.nth l
      i) ≠ MongoDBData.LogKind.prepare ∧ TLA.FinMap.has k (logData (TLA.TSeq.nth l i)) = Bool.true ∧ logTs
      (TLA.TSeq.nth l i) ≤ ts → logReadPrefix l k ts i = TLA.FinMap.lookup (logData (TLA.TSeq.nth l i)) k)
    (log_read_miss : ∀ (l : logSeq) (k : key) (ts i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len l → ¬(logKind (TLA.TSeq.nth
      l i) ≠ MongoDBData.LogKind.prepare ∧ TLA.FinMap.has k (logData (TLA.TSeq.nth l i)) = Bool.true ∧ logTs
      (TLA.TSeq.nth l i) ≤ ts) → logReadPrefix l k ts i = logReadPrefix l k ts (i - 1))
    (timestamps_natural : ∀ (ts : ℤ), TLA.FinSet.mem ts allowedTimestamps = Bool.true → 0 ≤ ts)
    (operation_fields : ∀ (k : MongoDBData.OpKind) (x : key) (v : versionValue), operationKind (makeOperation
      k x v) = k ∧ operationKey (makeOperation k x v) = x ∧ operationValue (makeOperation k x v) = v)
    (operation_eta : ∀ (o : operation), makeOperation (operationKind o) (operationKey o) (operationValue o) =
      o)
    (op_length_nonneg : ∀ (s : opSeq), 0 ≤ TLA.TSeq.len s)
    (op_empty_length : TLA.TSeq.len (σ := opSeq) TLA.TSeq.empty = 0)
    (op_extensional : ∀ (s t : opSeq), TLA.TSeq.len s = TLA.TSeq.len t → (∀ (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len
      s → TLA.TSeq.nth s i = TLA.TSeq.nth t i) → s = t)
    (op_append_length : ∀ (s : opSeq) (x : operation), TLA.TSeq.len (TLA.TSeq.append s x) = TLA.TSeq.len s +
      1)
    (op_append_before : ∀ (s : opSeq) (x : operation) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth
      (TLA.TSeq.append s x) i = TLA.TSeq.nth s i)
    (op_append_last : ∀ (s : opSeq) (x : operation), TLA.TSeq.nth (TLA.TSeq.append s x) (TLA.TSeq.len s + 1) =
      x)
    (op_concat_length : ∀ (s t : opSeq), TLA.TSeq.len (TLA.TSeq.concat s t) = TLA.TSeq.len s + TLA.TSeq.len t)
    (op_concat_left : ∀ (s t : opSeq) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth (TLA.TSeq.concat s t)
      i = TLA.TSeq.nth s i)
    (op_concat_right : ∀ (s t : opSeq) (i : ℤ), TLA.TSeq.len s < i → i ≤ TLA.TSeq.len s + TLA.TSeq.len t →
      TLA.TSeq.nth (TLA.TSeq.concat s t) i = TLA.TSeq.nth t (i - TLA.TSeq.len s))
    (order_length_nonneg : ∀ (s : txnOrder), 0 ≤ TLA.TSeq.len s)
    (order_empty_length : TLA.TSeq.len (σ := txnOrder) TLA.TSeq.empty = 0)
    (order_extensional : ∀ (s t : txnOrder), TLA.TSeq.len s = TLA.TSeq.len t → (∀ (i : ℤ), 1 ≤ i → i ≤
      TLA.TSeq.len s → TLA.TSeq.nth s i = TLA.TSeq.nth t i) → s = t)
    (order_append_length : ∀ (s : txnOrder) (x : txid), TLA.TSeq.len (TLA.TSeq.append s x) = TLA.TSeq.len s +
      1)
    (order_append_before : ∀ (s : txnOrder) (x : txid) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth
      (TLA.TSeq.append s x) i = TLA.TSeq.nth s i)
    (order_append_last : ∀ (s : txnOrder) (x : txid), TLA.TSeq.nth (TLA.TSeq.append s x) (TLA.TSeq.len s + 1)
      = x)
    (max_committed_timestamp : ∀ (entries : logSeq), ((∃ i, 1 ≤ i ∧ i ≤ TLA.TSeq.len entries ∧ logKind
      (TLA.TSeq.nth entries i) ≠ MongoDBData.LogKind.prepare ∧ logTs (TLA.TSeq.nth entries i) =
      maxCommittedTimestamp entries) ∧ ∀ (x : ℤ), (∃ i, 1 ≤ i ∧ i ≤ TLA.TSeq.len entries ∧ logKind
      (TLA.TSeq.nth entries i) ≠ MongoDBData.LogKind.prepare ∧ logTs (TLA.TSeq.nth entries i) = x) → x ≤
      maxCommittedTimestamp entries) ∨ (¬∃ x i, 1 ≤ i ∧ i ≤ TLA.TSeq.len entries ∧ logKind (TLA.TSeq.nth
      entries i) ≠ MongoDBData.LogKind.prepare ∧ logTs (TLA.TSeq.nth entries i) = x) ∧ maxCommittedTimestamp
      entries = emptyMaxChoice)
    (rTxnReadTs : router → txid → commitStamp)
    (shardTxnReqs : shard → txid → requestSeq)
    (shardTxns : shard → txid → Bool)
    (shardOps : shard → txid → opSeq)
    (ops : txid → opSeq)
    (log : shard → logSeq)
    (snapActive : shard → txid → Bool)
    (snapCommitted : shard → txid → Bool)
    (snapAborted : shard → txid → Bool)
    (snapPrepared : shard → txid → Bool)
    (snapTs : shard → txid → ℤ)
    (stableTs : shard → ℤ)
    (hguard0 : shardTxns s tid = Bool.true)
    (hguard2 : x_1 + 1 > stableTs s)
    (hguard3 : snapActive s tid = Bool.true)
    (hguard4 : snapActive s tid = Bool.true → ¬snapPrepared s tid = Bool.true)
    (hguard5 : ¬snapAborted s tid = Bool.true)
    (router_ts_allowed : ∀ (R : router) (T : txid), rTxnReadTs R T ≠ noCommitStamp → TLA.FinSet.mem
      (stampValue (rTxnReadTs R T)) allowedTimestamps = Bool.true)
    (req_ts_allowed : ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I → I ≤ TLA.TSeq.len (shardTxnReqs S T) →
      ¬isCoordEntry (TLA.TSeq.nth (shardTxnReqs S T) I) = Bool.true → TLA.FinSet.mem (reqReadTs (TLA.TSeq.nth
      (shardTxnReqs S T) I)) allowedTimestamps = Bool.true)
    (active_ts_allowed : ∀ (S : shard) (T : txid), snapActive S T = Bool.true → TLA.FinSet.mem (snapTs S T)
      allowedTimestamps = Bool.true)
    (participants_update_ops : ∀ (p : participantSeq) (s : shard) (o : MongoDBData.ReqOp) (i : ℤ), 1 ≤ i → i ≤ participantsLen p → participantOps (updateParticipants p s o) i = if participantShard p i = s then (participantOps p i).insert o else participantOps p i)
    (snapshot_put_value : ∀ (m : snapshotMap) (k j : key) (v : versionValue), snapshotAt (snapshotPut m k v) j = if j = k then v else snapshotAt m j)
    (hcond2 : ∃ t, tid = t ∨ snapCommitted s t = Bool.true)
    (hguard7 : ∀ (t : txid) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len (if tid = t then TLA.TSeq.concat (ops tid)
      (shardOps s tid) else ops t) → ∀ (j : ℤ), 1 ≤ j → j ≤ TLA.TSeq.len (if tid = t then TLA.TSeq.concat (ops
      tid) (shardOps s tid) else ops t) → operationKind (TLA.TSeq.nth (if tid = t then TLA.TSeq.concat (ops
      tid) (shardOps s tid) else ops t) i) = MongoDBData.OpKind.write ∧ operationKind (TLA.TSeq.nth (if tid =
      t then TLA.TSeq.concat (ops tid) (shardOps s tid) else ops t) j) = MongoDBData.OpKind.write ∧
      operationKey (TLA.TSeq.nth (if tid = t then TLA.TSeq.concat (ops tid) (shardOps s tid) else ops t) i) =
      operationKey (TLA.TSeq.nth (if tid = t then TLA.TSeq.concat (ops tid) (shardOps s tid) else ops t) j) →
      i = j)
    (hcond1_0 : TLA.TSeq.len (ops tid) = 0)
    (hcond1_1 : 0 < TLA.TSeq.len (shardOps s tid))
    (enum_ne_0 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.write)
    (enum_ne_1 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.coordCommit)
    (enum_ne_2 : MongoDBData.ReqOp.write ≠ MongoDBData.ReqOp.coordCommit)
    (enum_ne_3 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commit)
    (enum_ne_4 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commitDurable)
    (enum_ne_5 : MongoDBData.LogKind.commit ≠ MongoDBData.LogKind.commitDurable)
    (enum_ne_6 : MongoDBData.OpKind.read ≠ MongoDBData.OpKind.write)
    (lam0 : ℤ → Prop)
    (hguard1 : MongoDBData.IsTimestampMaximum lam0 emptyMaxChoice x_1)
    (hguard6 : Exists lam0 → x_1 + 1 > x_1)
    (lam0_pt : ∀ (ts : ℤ), lam0 ts = ((∃ i, 1 ≤ i ∧ i ≤ TLA.TSeq.len (log s) ∧ logTs (TLA.TSeq.nth (log s) i)
      = ts) ∨ ∃ t, (if snapActive s t = Bool.true then snapTs s t else 0) = ts)) :
    (∀ (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len (log s) → logTs (TLA.TSeq.nth (log s) i) ≤ x_1) ∧ ∀ (t : txid),
      snapActive s t = Bool.true → snapTs s t ≤ x_1 := by
  unfold MongoDBData.IsTimestampMaximum at hguard1
  have hlist : ∀ (l : List ℤ), ∃ B : ℤ, ∀ a ∈ l, a ≤ B := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨B, hB⟩ := ih
      exact ⟨max a B, by
        intro x hx
        rcases List.mem_cons.mp hx with h | h
        · subst h; exact le_max_left _ _
        · exact le_trans (hB x h) (le_max_right _ _)⟩
  have hallowed : ∃ Bs : ℤ, ∀ x : ℤ, FinSet.mem x allowedTimestamps = true → x ≤ Bs := by
    obtain ⟨B, hB⟩ := hlist ((timestampMembers.enumerate allowedTimestamps).allValues.map Subtype.val)
    refine ⟨B, fun x hx => hB x ?_⟩
    exact List.mem_map.mpr ⟨⟨x, hx⟩, (timestampMembers.enumerate allowedTimestamps).complete ⟨x, hx⟩, rfl⟩
  have hlog : ∀ n : ℕ, ∃ B : ℤ, ∀ i : ℤ, 1 ≤ i → i ≤ (n : ℤ) → logTs (TSeq.nth (log s) i) ≤ B := by
    intro n
    induction n with
    | zero => exact ⟨0, fun i h1 h2 => by omega⟩
    | succ n ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨max B (logTs (TSeq.nth (log s) ((n : ℤ) + 1))), fun i h1 h2 => ?_⟩
      by_cases h : i ≤ (n : ℤ)
      · exact le_trans (hB i h1 h) (le_max_left _ _)
      · have : i = (n : ℤ) + 1 := by push_cast at h2; omega
        subst this; exact le_max_right _ _
  have hbound : ∃ B : ℤ, ∀ y, lam0 y → y ≤ B := by
    obtain ⟨Bs, hBs⟩ := hallowed
    obtain ⟨Bl, hBl⟩ := hlog (TSeq.len (log s)).toNat
    refine ⟨max (max Bs 0) Bl, fun y hy => ?_⟩
    rw [lam0_pt] at hy
    rcases hy with ⟨i, h1, h2, h3⟩ | ⟨t, h3⟩
    · have := hBl i h1 (by have := log_length_nonneg (log s); omega)
      rw [h3] at this
      omega
    · rw [← h3]
      by_cases ha : snapActive s t = true
      · rw [if_pos ha]
        have := hBs _ (active_ts_allowed s t ha)
        omega
      · rw [if_neg ha]
        omega
  have hmax : (∃ x, lam0 x) → ∃ x, lam0 x ∧ ∀ y, lam0 y → y ≤ x := by
    classical
    intro hex
    exact Int.exists_greatest_of_bdd hbound hex
  have hsub : ∀ ts, lam0 ts → ts ≤ x_1 := by
    intro ts hts
    rcases hguard1 with ⟨_, h⟩ | ⟨hno, _⟩
    · exact h ts hts
    · exact absurd (hmax ⟨ts, hts⟩) hno
  constructor
  · intro i h1 h2
    apply hsub
    rw [lam0_pt]
    exact Or.inl ⟨i, h1, h2, rfl⟩
  · intro t ht
    apply hsub
    rw [lam0_pt]
    exact Or.inr ⟨t, by simp [ht]⟩

@[chain_leaf]
theorem ShardTxnCommit.path2.«guard.1»
    (key : Type)
    [inst : Inhabited key]
    (txid : Type)
    [inst_1 : Inhabited txid]
    (router : Type)
    [inst_2 : Inhabited router]
    (shard : Type)
    [inst_3 : Inhabited shard]
    (operation : Type)
    [inst_4 : Inhabited operation]
    (opSeq : Type)
    [inst_5 : Inhabited opSeq]
    (commitStamp : Type)
    [inst_6 : Inhabited commitStamp]
    (txnOrder : Type)
    [inst_7 : Inhabited txnOrder]
    (versionValue : Type)
    [inst_8 : Inhabited versionValue]
    (participantSeq : Type)
    [inst_9 : Inhabited participantSeq]
    (shardSeq : Type)
    [inst_10 : Inhabited shardSeq]
    (request : Type)
    [inst_11 : Inhabited request]
    (requestSeq : Type)
    [inst_12 : Inhabited requestSeq]
    (logEntry : Type)
    [inst_13 : Inhabited logEntry]
    (logSeq : Type)
    [inst_14 : Inhabited logSeq]
    (writeMap : Type)
    [inst_15 : Inhabited writeMap]
    (snapshotMap : Type)
    [inst_16 : Inhabited snapshotMap]
    (timestampSet : Type)
    [inst_17 : Inhabited timestampSet]
    (stampSet : Type)
    [inst_18 : Inhabited stampSet]
    (status : Type)
    [inst_19 : Inhabited status]
    [timestamps : TLA.FinSet ℤ timestampSet]
    [stamps : TLA.FinSet commitStamp stampSet]
    [timestampMembers : TLA.FinSetMembers ℤ timestampSet]
    [stampMembers : TLA.FinSetMembers commitStamp stampSet]
    [writes : TLA.FinMap key versionValue writeMap]
    [sq : TLA.TSeq shard shardSeq]
    [rq : TLA.TSeq request requestSeq]
    [lq : TLA.TSeq logEntry logSeq]
    [oq : TLA.TSeq operation opSeq]
    [tq : TLA.TSeq txid txnOrder]
    [status_Enum : MongoDB_v2.status_EnumClass status]
    (s : shard)
    (tid : txid)
    (x_1 : ℤ)
    (noVersion : versionValue)
    (participantsEmpty : participantSeq)
    (participantsLen : participantSeq → ℤ)
    (participantShard : participantSeq → ℤ → shard)
    (participantOps : participantSeq → ℤ → MongoDBData.OpSet)
    (hasParticipant : participantSeq → shard → Bool)
    (updateParticipants : participantSeq → shard → MongoDBData.ReqOp → participantSeq)
    (participantShards : participantSeq → shardSeq)
    (hasShard : shardSeq → shard → Bool)
    (makeRequest : key → MongoDBData.ReqOp → shard → Bool → Bool → ℤ → request)
    (makeCoordRequest : shard → shardSeq → request)
    (isCoordEntry : request → Bool)
    (reqKey : request → key)
    (reqOp : request → MongoDBData.ReqOp)
    (reqShard : request → shard)
    (reqCoord : request → Bool)
    (reqStart : request → Bool)
    (reqReadTs : request → ℤ)
    (reqParticipants : request → shardSeq)
    (makePrepare : ℤ → txid → logEntry)
    (makeCommit : writeMap → ℤ → txid → logEntry)
    (makeDurableCommit : writeMap → ℤ → txid → ℤ → logEntry)
    (logKind : logEntry → MongoDBData.LogKind)
    (logTs : logEntry → ℤ)
    (logTxn : logEntry → txid)
    (logData : logEntry → writeMap)
    (logDurableTs : logEntry → ℤ)
    (snapshotEmpty : snapshotMap)
    (readSnapshot : logSeq → ℤ → snapshotMap)
    (snapshotAt : snapshotMap → key → versionValue)
    (snapshotHasWrite : snapshotMap → key → Bool)
    (snapshotPut : snapshotMap → key → versionValue → snapshotMap)
    (snapshotWrites : snapshotMap → writeMap)
    (logReadPrefix : logSeq → key → ℤ → ℤ → versionValue)
    (makeOperation : MongoDBData.OpKind → key → versionValue → operation)
    (operationKind : operation → MongoDBData.OpKind)
    (operationKey : operation → key)
    (operationValue : operation → versionValue)
    (noCommitStamp : commitStamp)
    (stampValue : commitStamp → ℤ)
    (allowedTimestamps : timestampSet)
    (emptyMaxChoice : ℤ)
    (maxCommittedTimestamp : logSeq → ℤ)
    (participants_length_nonneg : ∀ (p : participantSeq), 0 ≤ participantsLen p)
    (participants_empty_length : participantsLen participantsEmpty = 0)
    (participants_extensional : ∀ (p q : participantSeq), participantsLen p = participantsLen q → (∀ (i : ℤ),
      1 ≤ i → i ≤ participantsLen p → participantShard p i = participantShard q i ∧ participantOps p i =
      participantOps q i) → p = q)
    (has_participant : ∀ (p : participantSeq) (s : shard), hasParticipant p s = Bool.true ↔ ∃ i, 1 ≤ i ∧ i ≤
      participantsLen p ∧ participantShard p i = s)
    (participants_update_length : ∀ (p : participantSeq) (s : shard) (o : MongoDBData.ReqOp), participantsLen (updateParticipants p s o) = participantsLen p + if hasParticipant p s = Bool.true then 0 else 1)
    (participants_update_shard : ∀ (p : participantSeq) (s : shard) (o : MongoDBData.ReqOp) (i : ℤ), 1 ≤ i → i
      ≤ participantsLen p → participantShard (updateParticipants p s o) i = participantShard p i)
    (participants_update_last : ∀ (p : participantSeq) (s : shard) (o : MongoDBData.ReqOp), ¬hasParticipant p
      s = Bool.true → participantShard (updateParticipants p s o) (participantsLen p + 1) = s ∧ participantOps
      (updateParticipants p s o) (participantsLen p + 1) = MongoDBData.OpSet.singleton o)
    (participant_shards_length : ∀ (p : participantSeq), TLA.TSeq.len (participantShards p) = participantsLen
      p)
    (participant_shards_entry : ∀ (p : participantSeq) (i : ℤ), 1 ≤ i → i ≤ participantsLen p → TLA.TSeq.nth
      (participantShards p) i = participantShard p i)
    (shards_length_nonneg : ∀ (s : shardSeq), 0 ≤ TLA.TSeq.len s)
    (shards_empty_length : TLA.TSeq.len (σ := shardSeq) TLA.TSeq.empty = 0)
    (shards_extensional : ∀ (s t : shardSeq), TLA.TSeq.len s = TLA.TSeq.len t → (∀ (i : ℤ), 1 ≤ i → i ≤
      TLA.TSeq.len s → TLA.TSeq.nth s i = TLA.TSeq.nth t i) → s = t)
    (shards_append_length : ∀ (s : shardSeq) (x : shard), TLA.TSeq.len (TLA.TSeq.append s x) = TLA.TSeq.len s
      + 1)
    (shards_append_before : ∀ (s : shardSeq) (x : shard) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth
      (TLA.TSeq.append s x) i = TLA.TSeq.nth s i)
    (shards_append_last : ∀ (s : shardSeq) (x : shard), TLA.TSeq.nth (TLA.TSeq.append s x) (TLA.TSeq.len s +
      1) = x)
    (has_shard : ∀ (s : shardSeq) (x : shard), hasShard s x = Bool.true ↔ ∃ i, 1 ≤ i ∧ i ≤ TLA.TSeq.len s ∧
      TLA.TSeq.nth s i = x)
    (request_fields : ∀ (k : key) (o : MongoDBData.ReqOp) (s : shard) (c f : Bool) (ts : ℤ), ¬isCoordEntry
      (makeRequest k o s c f ts) = Bool.true ∧ reqKey (makeRequest k o s c f ts) = k ∧ reqOp (makeRequest k o
      s c f ts) = o ∧ reqShard (makeRequest k o s c f ts) = s ∧ reqCoord (makeRequest k o s c f ts) = c ∧
      reqStart (makeRequest k o s c f ts) = f ∧ reqReadTs (makeRequest k o s c f ts) = ts)
    (coord_request_fields : ∀ (s : shard) (p : shardSeq), isCoordEntry (makeCoordRequest s p) = Bool.true ∧
      reqOp (makeCoordRequest s p) = MongoDBData.ReqOp.coordCommit ∧ reqShard (makeCoordRequest s p) = s ∧
      reqParticipants (makeCoordRequest s p) = p)
    (request_eta : ∀ (e : request), (¬isCoordEntry e = Bool.true → makeRequest (reqKey e) (reqOp e) (reqShard
      e) (reqCoord e) (reqStart e) (reqReadTs e) = e) ∧ (isCoordEntry e = Bool.true → makeCoordRequest
      (reqShard e) (reqParticipants e) = e))
    (requests_length_nonneg : ∀ (s : requestSeq), 0 ≤ TLA.TSeq.len s)
    (requests_empty_length : TLA.TSeq.len (σ := requestSeq) TLA.TSeq.empty = 0)
    (requests_extensional : ∀ (s t : requestSeq), TLA.TSeq.len s = TLA.TSeq.len t → (∀ (i : ℤ), 1 ≤ i → i ≤
      TLA.TSeq.len s → TLA.TSeq.nth s i = TLA.TSeq.nth t i) → s = t)
    (requests_append_length : ∀ (s : requestSeq) (x : request), TLA.TSeq.len (TLA.TSeq.append s x) =
      TLA.TSeq.len s + 1)
    (requests_append_before : ∀ (s : requestSeq) (x : request) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s →
      TLA.TSeq.nth (TLA.TSeq.append s x) i = TLA.TSeq.nth s i)
    (requests_append_last : ∀ (s : requestSeq) (x : request), TLA.TSeq.nth (TLA.TSeq.append s x) (TLA.TSeq.len
      s + 1) = x)
    (requests_tail_length : ∀ (s : requestSeq), 0 < TLA.TSeq.len s → TLA.TSeq.len (TLA.TSeq.tail s) =
      TLA.TSeq.len s - 1)
    (requests_tail_entry : ∀ (s : requestSeq) (i : ℤ), 1 ≤ i → i < TLA.TSeq.len s → TLA.TSeq.nth
      (TLA.TSeq.tail s) i = TLA.TSeq.nth s (i + 1))
    (prepare_fields : ∀ (ts : ℤ) (t : txid), logKind (makePrepare ts t) = MongoDBData.LogKind.prepare ∧ logTs
      (makePrepare ts t) = ts ∧ logTxn (makePrepare ts t) = t)
    (commit_fields : ∀ (d : writeMap) (ts : ℤ) (t : txid), logKind (makeCommit d ts t) =
      MongoDBData.LogKind.commit ∧ logTs (makeCommit d ts t) = ts ∧ logTxn (makeCommit d ts t) = t ∧ logData
      (makeCommit d ts t) = d)
    (durable_commit_fields : ∀ (d : writeMap) (ts : ℤ) (t : txid) (durable : ℤ), logKind (makeDurableCommit d
      ts t durable) = MongoDBData.LogKind.commitDurable ∧ logTs (makeDurableCommit d ts t durable) = ts ∧
      logTxn (makeDurableCommit d ts t durable) = t ∧ logData (makeDurableCommit d ts t durable) = d ∧
      logDurableTs (makeDurableCommit d ts t durable) = durable)
    (log_entry_eta : ∀ (e : logEntry), (logKind e = MongoDBData.LogKind.prepare → makePrepare (logTs e)
      (logTxn e) = e) ∧ (logKind e = MongoDBData.LogKind.commit → makeCommit (logData e) (logTs e) (logTxn e)
      = e) ∧ (logKind e = MongoDBData.LogKind.commitDurable → makeDurableCommit (logData e) (logTs e) (logTxn
      e) (logDurableTs e) = e))
    (log_length_nonneg : ∀ (s : logSeq), 0 ≤ TLA.TSeq.len s)
    (log_empty_length : TLA.TSeq.len (σ := logSeq) TLA.TSeq.empty = 0)
    (log_extensional : ∀ (s t : logSeq), TLA.TSeq.len s = TLA.TSeq.len t → (∀ (i : ℤ), 1 ≤ i → i ≤
      TLA.TSeq.len s → TLA.TSeq.nth s i = TLA.TSeq.nth t i) → s = t)
    (log_append_length : ∀ (s : logSeq) (x : logEntry), TLA.TSeq.len (TLA.TSeq.append s x) = TLA.TSeq.len s +
      1)
    (log_append_before : ∀ (s : logSeq) (x : logEntry) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth
      (TLA.TSeq.append s x) i = TLA.TSeq.nth s i)
    (log_append_last : ∀ (s : logSeq) (x : logEntry), TLA.TSeq.nth (TLA.TSeq.append s x) (TLA.TSeq.len s + 1)
      = x)
    (snapshot_extensional : ∀ (a b : snapshotMap), (∀ (k : key), snapshotHasWrite a k = Bool.true ↔
      snapshotHasWrite b k = Bool.true) → (∀ (k : key), snapshotAt a k = snapshotAt b k) → a = b)
    (snapshot_empty : ∀ (k : key), ¬snapshotHasWrite snapshotEmpty k = Bool.true ∧ snapshotAt snapshotEmpty k
      = noVersion)
    (snapshot_read : ∀ (l : logSeq) (ts : ℤ) (k : key), ¬snapshotHasWrite (readSnapshot l ts) k = Bool.true ∧
      snapshotAt (readSnapshot l ts) k = logReadPrefix l k ts (TLA.TSeq.len l))
    (snapshot_put_domain : ∀ (m : snapshotMap) (k j : key) (v : versionValue), snapshotHasWrite (snapshotPut m
      k v) j = Bool.true ↔ j = k ∨ snapshotHasWrite m j = Bool.true)
    (snapshot_writes_domain : ∀ (m : snapshotMap) (k : key), TLA.FinMap.has k (snapshotWrites m) = Bool.true ↔
      snapshotHasWrite m k = Bool.true)
    (snapshot_writes_value : ∀ (m : snapshotMap) (k : key), snapshotHasWrite m k = Bool.true →
      TLA.FinMap.lookup (snapshotWrites m) k = snapshotAt m k)
    (log_read_zero : ∀ (l : logSeq) (k : key) (ts : ℤ), logReadPrefix l k ts 0 = noVersion)
    (log_read_hit : ∀ (l : logSeq) (k : key) (ts i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len l → logKind (TLA.TSeq.nth l
      i) ≠ MongoDBData.LogKind.prepare ∧ TLA.FinMap.has k (logData (TLA.TSeq.nth l i)) = Bool.true ∧ logTs
      (TLA.TSeq.nth l i) ≤ ts → logReadPrefix l k ts i = TLA.FinMap.lookup (logData (TLA.TSeq.nth l i)) k)
    (log_read_miss : ∀ (l : logSeq) (k : key) (ts i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len l → ¬(logKind (TLA.TSeq.nth
      l i) ≠ MongoDBData.LogKind.prepare ∧ TLA.FinMap.has k (logData (TLA.TSeq.nth l i)) = Bool.true ∧ logTs
      (TLA.TSeq.nth l i) ≤ ts) → logReadPrefix l k ts i = logReadPrefix l k ts (i - 1))
    (timestamps_natural : ∀ (ts : ℤ), TLA.FinSet.mem ts allowedTimestamps = Bool.true → 0 ≤ ts)
    (operation_fields : ∀ (k : MongoDBData.OpKind) (x : key) (v : versionValue), operationKind (makeOperation
      k x v) = k ∧ operationKey (makeOperation k x v) = x ∧ operationValue (makeOperation k x v) = v)
    (operation_eta : ∀ (o : operation), makeOperation (operationKind o) (operationKey o) (operationValue o) =
      o)
    (op_length_nonneg : ∀ (s : opSeq), 0 ≤ TLA.TSeq.len s)
    (op_empty_length : TLA.TSeq.len (σ := opSeq) TLA.TSeq.empty = 0)
    (op_extensional : ∀ (s t : opSeq), TLA.TSeq.len s = TLA.TSeq.len t → (∀ (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len
      s → TLA.TSeq.nth s i = TLA.TSeq.nth t i) → s = t)
    (op_append_length : ∀ (s : opSeq) (x : operation), TLA.TSeq.len (TLA.TSeq.append s x) = TLA.TSeq.len s +
      1)
    (op_append_before : ∀ (s : opSeq) (x : operation) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth
      (TLA.TSeq.append s x) i = TLA.TSeq.nth s i)
    (op_append_last : ∀ (s : opSeq) (x : operation), TLA.TSeq.nth (TLA.TSeq.append s x) (TLA.TSeq.len s + 1) =
      x)
    (op_concat_length : ∀ (s t : opSeq), TLA.TSeq.len (TLA.TSeq.concat s t) = TLA.TSeq.len s + TLA.TSeq.len t)
    (op_concat_left : ∀ (s t : opSeq) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth (TLA.TSeq.concat s t)
      i = TLA.TSeq.nth s i)
    (op_concat_right : ∀ (s t : opSeq) (i : ℤ), TLA.TSeq.len s < i → i ≤ TLA.TSeq.len s + TLA.TSeq.len t →
      TLA.TSeq.nth (TLA.TSeq.concat s t) i = TLA.TSeq.nth t (i - TLA.TSeq.len s))
    (order_length_nonneg : ∀ (s : txnOrder), 0 ≤ TLA.TSeq.len s)
    (order_empty_length : TLA.TSeq.len (σ := txnOrder) TLA.TSeq.empty = 0)
    (order_extensional : ∀ (s t : txnOrder), TLA.TSeq.len s = TLA.TSeq.len t → (∀ (i : ℤ), 1 ≤ i → i ≤
      TLA.TSeq.len s → TLA.TSeq.nth s i = TLA.TSeq.nth t i) → s = t)
    (order_append_length : ∀ (s : txnOrder) (x : txid), TLA.TSeq.len (TLA.TSeq.append s x) = TLA.TSeq.len s +
      1)
    (order_append_before : ∀ (s : txnOrder) (x : txid) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth
      (TLA.TSeq.append s x) i = TLA.TSeq.nth s i)
    (order_append_last : ∀ (s : txnOrder) (x : txid), TLA.TSeq.nth (TLA.TSeq.append s x) (TLA.TSeq.len s + 1)
      = x)
    (max_committed_timestamp : ∀ (entries : logSeq), ((∃ i, 1 ≤ i ∧ i ≤ TLA.TSeq.len entries ∧ logKind
      (TLA.TSeq.nth entries i) ≠ MongoDBData.LogKind.prepare ∧ logTs (TLA.TSeq.nth entries i) =
      maxCommittedTimestamp entries) ∧ ∀ (x : ℤ), (∃ i, 1 ≤ i ∧ i ≤ TLA.TSeq.len entries ∧ logKind
      (TLA.TSeq.nth entries i) ≠ MongoDBData.LogKind.prepare ∧ logTs (TLA.TSeq.nth entries i) = x) → x ≤
      maxCommittedTimestamp entries) ∨ (¬∃ x i, 1 ≤ i ∧ i ≤ TLA.TSeq.len entries ∧ logKind (TLA.TSeq.nth
      entries i) ≠ MongoDBData.LogKind.prepare ∧ logTs (TLA.TSeq.nth entries i) = x) ∧ maxCommittedTimestamp
      entries = emptyMaxChoice)
    (rTxnReadTs : router → txid → commitStamp)
    (shardTxnReqs : shard → txid → requestSeq)
    (shardTxns : shard → txid → Bool)
    (shardOps : shard → txid → opSeq)
    (ops : txid → opSeq)
    (log : shard → logSeq)
    (snapActive : shard → txid → Bool)
    (snapCommitted : shard → txid → Bool)
    (snapAborted : shard → txid → Bool)
    (snapPrepared : shard → txid → Bool)
    (snapTs : shard → txid → ℤ)
    (stableTs : shard → ℤ)
    (hguard0 : shardTxns s tid = Bool.true)
    (hguard2 : x_1 + 1 > stableTs s)
    (hguard3 : snapActive s tid = Bool.true)
    (hguard4 : snapActive s tid = Bool.true → ¬snapPrepared s tid = Bool.true)
    (hguard5 : ¬snapAborted s tid = Bool.true)
    (hcond1 : ¬(TLA.TSeq.len (ops tid) = 0 ∧ 0 < TLA.TSeq.len (shardOps s tid)))
    (router_ts_allowed : ∀ (R : router) (T : txid), rTxnReadTs R T ≠ noCommitStamp → TLA.FinSet.mem
      (stampValue (rTxnReadTs R T)) allowedTimestamps = Bool.true)
    (req_ts_allowed : ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I → I ≤ TLA.TSeq.len (shardTxnReqs S T) →
      ¬isCoordEntry (TLA.TSeq.nth (shardTxnReqs S T) I) = Bool.true → TLA.FinSet.mem (reqReadTs (TLA.TSeq.nth
      (shardTxnReqs S T) I)) allowedTimestamps = Bool.true)
    (active_ts_allowed : ∀ (S : shard) (T : txid), snapActive S T = Bool.true → TLA.FinSet.mem (snapTs S T)
      allowedTimestamps = Bool.true)
    (participants_update_ops : ∀ (p : participantSeq) (s : shard) (o : MongoDBData.ReqOp) (i : ℤ), 1 ≤ i → i ≤ participantsLen p → participantOps (updateParticipants p s o) i = if participantShard p i = s then (participantOps p i).insert o else participantOps p i)
    (snapshot_put_value : ∀ (m : snapshotMap) (k j : key) (v : versionValue), snapshotAt (snapshotPut m k v) j = if j = k then v else snapshotAt m j)
    (hcond2 : ∃ t, tid = t ∨ snapCommitted s t = Bool.true)
    (hguard7 : ∀ (t : txid) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len (if tid = t then TLA.TSeq.concat (ops tid)
      (shardOps s tid) else ops t) → ∀ (j : ℤ), 1 ≤ j → j ≤ TLA.TSeq.len (if tid = t then TLA.TSeq.concat (ops
      tid) (shardOps s tid) else ops t) → operationKind (TLA.TSeq.nth (if tid = t then TLA.TSeq.concat (ops
      tid) (shardOps s tid) else ops t) i) = MongoDBData.OpKind.write ∧ operationKind (TLA.TSeq.nth (if tid =
      t then TLA.TSeq.concat (ops tid) (shardOps s tid) else ops t) j) = MongoDBData.OpKind.write ∧
      operationKey (TLA.TSeq.nth (if tid = t then TLA.TSeq.concat (ops tid) (shardOps s tid) else ops t) i) =
      operationKey (TLA.TSeq.nth (if tid = t then TLA.TSeq.concat (ops tid) (shardOps s tid) else ops t) j) →
      i = j)
    (enum_ne_0 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.write)
    (enum_ne_1 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.coordCommit)
    (enum_ne_2 : MongoDBData.ReqOp.write ≠ MongoDBData.ReqOp.coordCommit)
    (enum_ne_3 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commit)
    (enum_ne_4 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commitDurable)
    (enum_ne_5 : MongoDBData.LogKind.commit ≠ MongoDBData.LogKind.commitDurable)
    (enum_ne_6 : MongoDBData.OpKind.read ≠ MongoDBData.OpKind.write)
    (lam0 : ℤ → Prop)
    (hguard1 : MongoDBData.IsTimestampMaximum lam0 emptyMaxChoice x_1)
    (hguard6 : Exists lam0 → x_1 + 1 > x_1)
    (lam0_pt : ∀ (ts : ℤ), lam0 ts = ((∃ i, 1 ≤ i ∧ i ≤ TLA.TSeq.len (log s) ∧ logTs (TLA.TSeq.nth (log s) i)
      = ts) ∨ ∃ t, (if snapActive s t = Bool.true then snapTs s t else 0) = ts)) :
    (∀ (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len (log s) → logTs (TLA.TSeq.nth (log s) i) ≤ x_1) ∧ ∀ (t : txid),
      snapActive s t = Bool.true → snapTs s t ≤ x_1 := by
  unfold MongoDBData.IsTimestampMaximum at hguard1
  have hlist : ∀ (l : List ℤ), ∃ B : ℤ, ∀ a ∈ l, a ≤ B := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨B, hB⟩ := ih
      exact ⟨max a B, by
        intro x hx
        rcases List.mem_cons.mp hx with h | h
        · subst h; exact le_max_left _ _
        · exact le_trans (hB x h) (le_max_right _ _)⟩
  have hallowed : ∃ Bs : ℤ, ∀ x : ℤ, FinSet.mem x allowedTimestamps = true → x ≤ Bs := by
    obtain ⟨B, hB⟩ := hlist ((timestampMembers.enumerate allowedTimestamps).allValues.map Subtype.val)
    refine ⟨B, fun x hx => hB x ?_⟩
    exact List.mem_map.mpr ⟨⟨x, hx⟩, (timestampMembers.enumerate allowedTimestamps).complete ⟨x, hx⟩, rfl⟩
  have hlog : ∀ n : ℕ, ∃ B : ℤ, ∀ i : ℤ, 1 ≤ i → i ≤ (n : ℤ) → logTs (TSeq.nth (log s) i) ≤ B := by
    intro n
    induction n with
    | zero => exact ⟨0, fun i h1 h2 => by omega⟩
    | succ n ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨max B (logTs (TSeq.nth (log s) ((n : ℤ) + 1))), fun i h1 h2 => ?_⟩
      by_cases h : i ≤ (n : ℤ)
      · exact le_trans (hB i h1 h) (le_max_left _ _)
      · have : i = (n : ℤ) + 1 := by push_cast at h2; omega
        subst this; exact le_max_right _ _
  have hbound : ∃ B : ℤ, ∀ y, lam0 y → y ≤ B := by
    obtain ⟨Bs, hBs⟩ := hallowed
    obtain ⟨Bl, hBl⟩ := hlog (TSeq.len (log s)).toNat
    refine ⟨max (max Bs 0) Bl, fun y hy => ?_⟩
    rw [lam0_pt] at hy
    rcases hy with ⟨i, h1, h2, h3⟩ | ⟨t, h3⟩
    · have := hBl i h1 (by have := log_length_nonneg (log s); omega)
      rw [h3] at this
      omega
    · rw [← h3]
      by_cases ha : snapActive s t = true
      · rw [if_pos ha]
        have := hBs _ (active_ts_allowed s t ha)
        omega
      · rw [if_neg ha]
        omega
  have hmax : (∃ x, lam0 x) → ∃ x, lam0 x ∧ ∀ y, lam0 y → y ≤ x := by
    classical
    intro hex
    exact Int.exists_greatest_of_bdd hbound hex
  have hsub : ∀ ts, lam0 ts → ts ≤ x_1 := by
    intro ts hts
    rcases hguard1 with ⟨_, h⟩ | ⟨hno, _⟩
    · exact h ts hts
    · exact absurd (hmax ⟨ts, hts⟩) hno
  constructor
  · intro i h1 h2
    apply hsub
    rw [lam0_pt]
    exact Or.inl ⟨i, h1, h2, rfl⟩
  · intro t ht
    apply hsub
    rw [lam0_pt]
    exact Or.inr ⟨t, by simp [ht]⟩
end Step_3
open Step_3

set_option chain.relativeProofNames true in
open MongoDBData in
open TLA in
#chain_step BoundPicks : MongoDB_v2 => MongoDB_v3
  preserve [SnapshotIsolation] from [SnapshotIsolation]
  kind modify_action
  state_map s => {
      rtxn := s.rtxn,
      rTxnReadTs := s.rTxnReadTs,
      rInCommit := s.rInCommit,
      rParticipants := s.rParticipants,
      rCatalog := s.rCatalog,
      shardTxnReqs := s.shardTxnReqs,
      shardTxns := s.shardTxns,
      shardPreparedTxns := s.shardPreparedTxns,
      coordVotes := s.coordVotes,
      aborted := s.aborted,
      coordSelf := s.coordSelf,
      coordParticipants := s.coordParticipants,
      coordCommitting := s.coordCommitting,
      msgsPrepare := s.msgsPrepare,
      voteMessages := s.voteMessages,
      msgsAbort := s.msgsAbort,
      commitMessages := s.commitMessages,
      shardOps := s.shardOps,
      ops := s.ops,
      catalog := s.catalog,
      log := s.log,
      commitIndex := s.commitIndex,
      snapActive := s.snapActive,
      snapCommitted := s.snapCommitted,
      snapAborted := s.snapAborted,
      snapPrepared := s.snapPrepared,
      snapTs := s.snapTs,
      snapPrepareTs := s.snapPrepareTs,
      snapValues := s.snapValues,
      snapReadSet := s.snapReadSet,
      txnStatus := s.txnStatus,
      stableTs := s.stableTs,
      oldestTs := s.oldestTs,
      allDurableTs := s.allDurableTs,
      gRt := s.gRt,
      gCt := s.gCt,
      gDone := s.gDone,
      gOff := s.gOff }
  theory_map th => {
      noVersion := th.noVersion,
      txnVersion := th.txnVersion,
      participantsEmpty := th.participantsEmpty,
      participantsLen := th.participantsLen,
      participantShard := th.participantShard,
      participantOps := th.participantOps,
      hasParticipant := th.hasParticipant,
      updateParticipants := th.updateParticipants,
      participantShards := th.participantShards,
      hasShard := th.hasShard,
      makeRequest := th.makeRequest,
      makeCoordRequest := th.makeCoordRequest,
      isCoordEntry := th.isCoordEntry,
      reqKey := th.reqKey,
      reqOp := th.reqOp,
      reqShard := th.reqShard,
      reqCoord := th.reqCoord,
      reqStart := th.reqStart,
      reqReadTs := th.reqReadTs,
      reqParticipants := th.reqParticipants,
      makePrepare := th.makePrepare,
      makeCommit := th.makeCommit,
      makeDurableCommit := th.makeDurableCommit,
      logKind := th.logKind,
      logTs := th.logTs,
      logTxn := th.logTxn,
      logData := th.logData,
      logDurableTs := th.logDurableTs,
      snapshotEmpty := th.snapshotEmpty,
      readSnapshot := th.readSnapshot,
      snapshotAt := th.snapshotAt,
      snapshotHasWrite := th.snapshotHasWrite,
      snapshotPut := th.snapshotPut,
      snapshotWrites := th.snapshotWrites,
      logReadPrefix := th.logReadPrefix,
      makeOperation := th.makeOperation,
      operationKind := th.operationKind,
      operationKey := th.operationKey,
      operationValue := th.operationValue,
      noCommitStamp := th.noCommitStamp,
      timestamped := th.timestamped,
      stampValue := th.stampValue,
      allowedTimestamps := th.allowedTimestamps,
      noValueTs := th.noValueTs,
      emptyMaxChoice := th.emptyMaxChoice,
      maxCommittedTimestamp := th.maxCommittedTimestamp }
  coupled_by [router_ts_allowed, req_ts_allowed, active_ts_allowed]
  action_map
    RouterTxnStart r tid => RouterTxnStart r tid
    RouterTxnOp r s tid k op => RouterTxnOp r s tid k op
    RouterTxnCoordinateCommit r s tid op => RouterTxnCoordinateCommit r s tid op
    RouterTxnCommitReadOnly r s tid => RouterTxnCommitReadOnly r s tid
    RouterTxnCommitSingleShard r s tid => RouterTxnCommitSingleShard r s tid
    ShardTxnStart s tid => ShardTxnStart s tid
    ShardTxnRead s tid k => ShardTxnRead s tid k
    ShardTxnWrite s tid k => ShardTxnWrite s tid k
    ShardTxnCoordinateCommit s tid _k => ShardTxnCoordinateCommit s tid _k
    ShardTxnCoordinatorRecvCommitVote s tid frm _k => ShardTxnCoordinatorRecvCommitVote s tid frm _k
    ShardTxnCoordinatorDecideCommit s tid _k => ShardTxnCoordinatorDecideCommit s tid _k
    ShardTxnPrepare s tid _k => ShardTxnPrepare s tid _k
    ShardTxnCommit s tid _k => ShardTxnCommit s tid _k
    ShardTxnAbort s tid _k => ShardTxnAbort s tid _k

end
