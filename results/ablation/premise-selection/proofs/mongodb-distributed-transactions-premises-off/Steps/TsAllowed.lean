import VeilChain
import VeilChain.Leaf
import VeilRefinement
import results.ablation.«premise-selection».proofs.«mongodb-distributed-transactions-premises-off».V2
import VeilChain.Audit

section
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
set_option veil.smt.trust false
set_option linter.unusedVariables false
open Classical Veil

namespace MongoDB_v2_coupling_TsAllowed

@[chain_leaf]
theorem ShardTxnAbort.path0.req_ts_allowed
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
    (p0 : shard)
    (p1 : txid)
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
    (timestamped : ℤ → commitStamp)
    (stampValue : commitStamp → ℤ)
    (allowedTimestamps : timestampSet)
    (emptyMaxChoice : ℤ)
    (maxCommittedTimestamp : logSeq → ℤ)
    (timestamps_empty : ∀ (x : ℤ), ¬TLA.FinSet.mem (κ := timestampSet) x TLA.FinSet.empty = Bool.true)
    (timestamps_insert : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) = Bool.true
      ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (timestamps_remove : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) = Bool.true
      ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
    (stamps_empty : ∀ (x : commitStamp), ¬TLA.FinSet.mem (κ := stampSet) x TLA.FinSet.empty = Bool.true)
    (stamps_insert : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) =
      Bool.true ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (stamps_remove : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) =
      Bool.true ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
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
    (stamp_cases : ∀ (c : commitStamp), c = noCommitStamp ∨ ∃ n, timestamped n = c)
    (stamp_disjoint : ∀ (n : ℤ), timestamped n ≠ noCommitStamp)
    (stamp_reads : ∀ (n : ℤ), stampValue (timestamped n) = n)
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
    (snapActive : shard → txid → Bool)
    (snapTs : shard → txid → ℤ)
    (hguard0 : shardTxns p0 p1 = Bool.true)
    (hguard1 : snapActive p0 p1 = Bool.true)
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
    (enum_ne_5 : MongoDBData.LogKind.commit ≠ MongoDBData.LogKind.commitDurable) :
    ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I → I ≤ TLA.TSeq.len (if p0 = S ∧ p1 = T then TLA.TSeq.empty else
      shardTxnReqs S T) → ¬isCoordEntry (TLA.TSeq.nth (if p0 = S ∧ p1 = T then TLA.TSeq.empty else
      shardTxnReqs S T) I) = Bool.true → TLA.FinSet.mem (reqReadTs (TLA.TSeq.nth (if p0 = S ∧ p1 = T then
      TLA.TSeq.empty else shardTxnReqs S T) I)) allowedTimestamps = Bool.true := by
  intro S T I h1 h2 h3
  by_cases h : p0 = S ∧ p1 = T
  · exfalso
    rw [if_pos h, requests_empty_length] at h2
    omega
  · rw [if_neg h] at h2 h3 ⊢
    exact req_ts_allowed S T I h1 h2 h3

@[chain_leaf]
theorem ShardTxnCommit.path0.req_ts_allowed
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
    (p0 : shard)
    (p1 : txid)
    (x : commitStamp)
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
    (timestamped : ℤ → commitStamp)
    (stampValue : commitStamp → ℤ)
    (allowedTimestamps : timestampSet)
    (emptyMaxChoice : ℤ)
    (maxCommittedTimestamp : logSeq → ℤ)
    (timestamps_empty : ∀ (x : ℤ), ¬TLA.FinSet.mem (κ := timestampSet) x TLA.FinSet.empty = Bool.true)
    (timestamps_insert : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) = Bool.true
      ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (timestamps_remove : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) = Bool.true
      ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
    (stamps_empty : ∀ (x : commitStamp), ¬TLA.FinSet.mem (κ := stampSet) x TLA.FinSet.empty = Bool.true)
    (stamps_insert : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) =
      Bool.true ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (stamps_remove : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) =
      Bool.true ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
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
    (stamp_cases : ∀ (c : commitStamp), c = noCommitStamp ∨ ∃ n, timestamped n = c)
    (stamp_disjoint : ∀ (n : ℤ), timestamped n ≠ noCommitStamp)
    (stamp_reads : ∀ (n : ℤ), stampValue (timestamped n) = n)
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
    (hcond0 : x = noCommitStamp)
    (rTxnReadTs : router → txid → commitStamp)
    (shardTxnReqs : shard → txid → requestSeq)
    (shardTxns : shard → txid → Bool)
    (commitMessages : shard → txid → stampSet)
    (shardOps : shard → txid → opSeq)
    (ops : txid → opSeq)
    (log : shard → logSeq)
    (snapActive : shard → txid → Bool)
    (snapCommitted : shard → txid → Bool)
    (snapAborted : shard → txid → Bool)
    (snapPrepared : shard → txid → Bool)
    (snapTs : shard → txid → ℤ)
    (stableTs : shard → ℤ)
    (hguard0 : shardTxns p0 p1 = Bool.true)
    (hguard1 : TLA.FinSet.mem x (commitMessages p0 p1) = Bool.true)
    (hguard3 : x_1 + 1 > stableTs p0)
    (hguard4 : snapActive p0 p1 = Bool.true)
    (hguard5 : snapActive p0 p1 = Bool.true → ¬snapPrepared p0 p1 = Bool.true)
    (hguard6 : ¬snapAborted p0 p1 = Bool.true)
    (hcond2 : ∃ t, ¬p1 = t → snapCommitted p0 t = Bool.true)
    (router_ts_allowed : ∀ (R : router) (T : txid), rTxnReadTs R T ≠ noCommitStamp → TLA.FinSet.mem
      (stampValue (rTxnReadTs R T)) allowedTimestamps = Bool.true)
    (req_ts_allowed : ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I → I ≤ TLA.TSeq.len (shardTxnReqs S T) →
      ¬isCoordEntry (TLA.TSeq.nth (shardTxnReqs S T) I) = Bool.true → TLA.FinSet.mem (reqReadTs (TLA.TSeq.nth
      (shardTxnReqs S T) I)) allowedTimestamps = Bool.true)
    (active_ts_allowed : ∀ (S : shard) (T : txid), snapActive S T = Bool.true → TLA.FinSet.mem (snapTs S T)
      allowedTimestamps = Bool.true)
    (participants_update_ops : ∀ (p : participantSeq) (s : shard) (o : MongoDBData.ReqOp) (i : ℤ), 1 ≤ i → i ≤ participantsLen p → participantOps (updateParticipants p s o) i = if participantShard p i = s then (participantOps p i).insert o else participantOps p i)
    (snapshot_put_value : ∀ (m : snapshotMap) (k j : key) (v : versionValue), snapshotAt (snapshotPut m k v) j = if j = k then v else snapshotAt m j)
    (hguard8 : ∀ (t : txid) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len (if p1 = t then TLA.TSeq.concat (ops p1)
      (shardOps p0 p1) else ops t) → ∀ (j : ℤ), 1 ≤ j → j ≤ TLA.TSeq.len (if p1 = t then TLA.TSeq.concat (ops
      p1) (shardOps p0 p1) else ops t) → operationKind (TLA.TSeq.nth (if p1 = t then TLA.TSeq.concat (ops p1)
      (shardOps p0 p1) else ops t) i) = MongoDBData.OpKind.write ∧ operationKind (TLA.TSeq.nth (if p1 = t then
      TLA.TSeq.concat (ops p1) (shardOps p0 p1) else ops t) j) = MongoDBData.OpKind.write ∧ operationKey
      (TLA.TSeq.nth (if p1 = t then TLA.TSeq.concat (ops p1) (shardOps p0 p1) else ops t) i) = operationKey
      (TLA.TSeq.nth (if p1 = t then TLA.TSeq.concat (ops p1) (shardOps p0 p1) else ops t) j) → i = j)
    (hcond1_0 : TLA.TSeq.len (ops p1) = 0)
    (hcond1_1 : 0 < TLA.TSeq.len (shardOps p0 p1))
    (enum_ne_0 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.write)
    (enum_ne_1 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.coordCommit)
    (enum_ne_2 : MongoDBData.ReqOp.write ≠ MongoDBData.ReqOp.coordCommit)
    (enum_ne_3 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commit)
    (enum_ne_4 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commitDurable)
    (enum_ne_5 : MongoDBData.LogKind.commit ≠ MongoDBData.LogKind.commitDurable)
    (enum_ne_6 : MongoDBData.OpKind.read ≠ MongoDBData.OpKind.write)
    (lam0 : ℤ → Prop)
    (hguard2 : MongoDBData.IsTimestampMaximum lam0 emptyMaxChoice x_1)
    (hguard7 : Exists lam0 → x_1 + 1 > x_1)
    (lam0_pt : ∀ (ts : ℤ), lam0 ts = ((∃ i, 1 ≤ i ∧ i ≤ TLA.TSeq.len (log p0) ∧ logTs (TLA.TSeq.nth (log p0)
      i) = ts) ∨ ∃ t, (if snapActive p0 t = Bool.true then snapTs p0 t else 0) = ts)) :
    ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I → I ≤ TLA.TSeq.len (if p0 = S ∧ p1 = T then TLA.TSeq.empty else
      shardTxnReqs S T) → ¬isCoordEntry (TLA.TSeq.nth (if p0 = S ∧ p1 = T then TLA.TSeq.empty else
      shardTxnReqs S T) I) = Bool.true → TLA.FinSet.mem (reqReadTs (TLA.TSeq.nth (if p0 = S ∧ p1 = T then
      TLA.TSeq.empty else shardTxnReqs S T) I)) allowedTimestamps = Bool.true := by
  intro S T I h1 h2 h3
  by_cases h : p0 = S ∧ p1 = T
  · exfalso
    rw [if_pos h, requests_empty_length] at h2
    omega
  · rw [if_neg h] at h2 h3 ⊢
    exact req_ts_allowed S T I h1 h2 h3

@[chain_leaf]
theorem ShardTxnCommit.path2.req_ts_allowed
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
    (p0 : shard)
    (p1 : txid)
    (x : commitStamp)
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
    (timestamped : ℤ → commitStamp)
    (stampValue : commitStamp → ℤ)
    (allowedTimestamps : timestampSet)
    (emptyMaxChoice : ℤ)
    (maxCommittedTimestamp : logSeq → ℤ)
    (timestamps_empty : ∀ (x : ℤ), ¬TLA.FinSet.mem (κ := timestampSet) x TLA.FinSet.empty = Bool.true)
    (timestamps_insert : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) = Bool.true
      ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (timestamps_remove : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) = Bool.true
      ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
    (stamps_empty : ∀ (x : commitStamp), ¬TLA.FinSet.mem (κ := stampSet) x TLA.FinSet.empty = Bool.true)
    (stamps_insert : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) =
      Bool.true ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (stamps_remove : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) =
      Bool.true ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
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
    (stamp_cases : ∀ (c : commitStamp), c = noCommitStamp ∨ ∃ n, timestamped n = c)
    (stamp_disjoint : ∀ (n : ℤ), timestamped n ≠ noCommitStamp)
    (stamp_reads : ∀ (n : ℤ), stampValue (timestamped n) = n)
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
    (hcond0 : x = noCommitStamp)
    (rTxnReadTs : router → txid → commitStamp)
    (shardTxnReqs : shard → txid → requestSeq)
    (shardTxns : shard → txid → Bool)
    (commitMessages : shard → txid → stampSet)
    (shardOps : shard → txid → opSeq)
    (ops : txid → opSeq)
    (log : shard → logSeq)
    (snapActive : shard → txid → Bool)
    (snapCommitted : shard → txid → Bool)
    (snapAborted : shard → txid → Bool)
    (snapPrepared : shard → txid → Bool)
    (snapTs : shard → txid → ℤ)
    (stableTs : shard → ℤ)
    (hguard0 : shardTxns p0 p1 = Bool.true)
    (hguard1 : TLA.FinSet.mem x (commitMessages p0 p1) = Bool.true)
    (hguard3 : x_1 + 1 > stableTs p0)
    (hguard4 : snapActive p0 p1 = Bool.true)
    (hguard5 : snapActive p0 p1 = Bool.true → ¬snapPrepared p0 p1 = Bool.true)
    (hguard6 : ¬snapAborted p0 p1 = Bool.true)
    (hcond1 : ¬(TLA.TSeq.len (ops p1) = 0 ∧ 0 < TLA.TSeq.len (shardOps p0 p1)))
    (hcond2 : ∃ t, ¬p1 = t → snapCommitted p0 t = Bool.true)
    (router_ts_allowed : ∀ (R : router) (T : txid), rTxnReadTs R T ≠ noCommitStamp → TLA.FinSet.mem
      (stampValue (rTxnReadTs R T)) allowedTimestamps = Bool.true)
    (req_ts_allowed : ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I → I ≤ TLA.TSeq.len (shardTxnReqs S T) →
      ¬isCoordEntry (TLA.TSeq.nth (shardTxnReqs S T) I) = Bool.true → TLA.FinSet.mem (reqReadTs (TLA.TSeq.nth
      (shardTxnReqs S T) I)) allowedTimestamps = Bool.true)
    (active_ts_allowed : ∀ (S : shard) (T : txid), snapActive S T = Bool.true → TLA.FinSet.mem (snapTs S T)
      allowedTimestamps = Bool.true)
    (participants_update_ops : ∀ (p : participantSeq) (s : shard) (o : MongoDBData.ReqOp) (i : ℤ), 1 ≤ i → i ≤ participantsLen p → participantOps (updateParticipants p s o) i = if participantShard p i = s then (participantOps p i).insert o else participantOps p i)
    (snapshot_put_value : ∀ (m : snapshotMap) (k j : key) (v : versionValue), snapshotAt (snapshotPut m k v) j = if j = k then v else snapshotAt m j)
    (hguard8 : ∀ (t : txid) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len (if p1 = t then TLA.TSeq.concat (ops p1)
      (shardOps p0 p1) else ops t) → ∀ (j : ℤ), 1 ≤ j → j ≤ TLA.TSeq.len (if p1 = t then TLA.TSeq.concat (ops
      p1) (shardOps p0 p1) else ops t) → operationKind (TLA.TSeq.nth (if p1 = t then TLA.TSeq.concat (ops p1)
      (shardOps p0 p1) else ops t) i) = MongoDBData.OpKind.write ∧ operationKind (TLA.TSeq.nth (if p1 = t then
      TLA.TSeq.concat (ops p1) (shardOps p0 p1) else ops t) j) = MongoDBData.OpKind.write ∧ operationKey
      (TLA.TSeq.nth (if p1 = t then TLA.TSeq.concat (ops p1) (shardOps p0 p1) else ops t) i) = operationKey
      (TLA.TSeq.nth (if p1 = t then TLA.TSeq.concat (ops p1) (shardOps p0 p1) else ops t) j) → i = j)
    (enum_ne_0 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.write)
    (enum_ne_1 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.coordCommit)
    (enum_ne_2 : MongoDBData.ReqOp.write ≠ MongoDBData.ReqOp.coordCommit)
    (enum_ne_3 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commit)
    (enum_ne_4 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commitDurable)
    (enum_ne_5 : MongoDBData.LogKind.commit ≠ MongoDBData.LogKind.commitDurable)
    (enum_ne_6 : MongoDBData.OpKind.read ≠ MongoDBData.OpKind.write)
    (lam0 : ℤ → Prop)
    (hguard2 : MongoDBData.IsTimestampMaximum lam0 emptyMaxChoice x_1)
    (hguard7 : Exists lam0 → x_1 + 1 > x_1)
    (lam0_pt : ∀ (ts : ℤ), lam0 ts = ((∃ i, 1 ≤ i ∧ i ≤ TLA.TSeq.len (log p0) ∧ logTs (TLA.TSeq.nth (log p0)
      i) = ts) ∨ ∃ t, (if snapActive p0 t = Bool.true then snapTs p0 t else 0) = ts)) :
    ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I → I ≤ TLA.TSeq.len (if p0 = S ∧ p1 = T then TLA.TSeq.empty else
      shardTxnReqs S T) → ¬isCoordEntry (TLA.TSeq.nth (if p0 = S ∧ p1 = T then TLA.TSeq.empty else
      shardTxnReqs S T) I) = Bool.true → TLA.FinSet.mem (reqReadTs (TLA.TSeq.nth (if p0 = S ∧ p1 = T then
      TLA.TSeq.empty else shardTxnReqs S T) I)) allowedTimestamps = Bool.true := by
  intro S T I h1 h2 h3
  by_cases h : p0 = S ∧ p1 = T
  · exfalso
    rw [if_pos h, requests_empty_length] at h2
    omega
  · rw [if_neg h] at h2 h3 ⊢
    exact req_ts_allowed S T I h1 h2 h3

@[chain_leaf]
theorem ShardTxnCommit.path4.req_ts_allowed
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
    (p0 : shard)
    (p1 : txid)
    (x : commitStamp)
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
    (timestamped : ℤ → commitStamp)
    (stampValue : commitStamp → ℤ)
    (allowedTimestamps : timestampSet)
    (emptyMaxChoice : ℤ)
    (maxCommittedTimestamp : logSeq → ℤ)
    (timestamps_empty : ∀ (x : ℤ), ¬TLA.FinSet.mem (κ := timestampSet) x TLA.FinSet.empty = Bool.true)
    (timestamps_insert : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) = Bool.true
      ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (timestamps_remove : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) = Bool.true
      ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
    (stamps_empty : ∀ (x : commitStamp), ¬TLA.FinSet.mem (κ := stampSet) x TLA.FinSet.empty = Bool.true)
    (stamps_insert : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) =
      Bool.true ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (stamps_remove : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) =
      Bool.true ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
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
    (stamp_cases : ∀ (c : commitStamp), c = noCommitStamp ∨ ∃ n, timestamped n = c)
    (stamp_disjoint : ∀ (n : ℤ), timestamped n ≠ noCommitStamp)
    (stamp_reads : ∀ (n : ℤ), stampValue (timestamped n) = n)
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
    (hcond0 : ¬x = noCommitStamp)
    (rTxnReadTs : router → txid → commitStamp)
    (shardTxnReqs : shard → txid → requestSeq)
    (shardTxns : shard → txid → Bool)
    (commitMessages : shard → txid → stampSet)
    (shardOps : shard → txid → opSeq)
    (ops : txid → opSeq)
    (snapActive : shard → txid → Bool)
    (snapCommitted : shard → txid → Bool)
    (snapAborted : shard → txid → Bool)
    (snapPrepared : shard → txid → Bool)
    (snapTs : shard → txid → ℤ)
    (snapPrepareTs : shard → txid → ℤ)
    (stableTs : shard → ℤ)
    (hguard0 : shardTxns p0 p1 = Bool.true)
    (hguard1 : TLA.FinSet.mem x (commitMessages p0 p1) = Bool.true)
    (hguard3 : snapActive p0 p1 = Bool.true)
    (hguard4 : snapActive p0 p1 = Bool.true)
    (hguard5 : snapPrepared p0 p1 = Bool.true)
    (hguard6 : ¬snapAborted p0 p1 = Bool.true)
    (hcond2 : ∃ t, ¬p1 = t → snapCommitted p0 t = Bool.true)
    (hguard2 : stampValue x > stableTs p0)
    (hguard7 : stampValue x ≥ snapPrepareTs p0 p1)
    (router_ts_allowed : ∀ (R : router) (T : txid), rTxnReadTs R T ≠ noCommitStamp → TLA.FinSet.mem
      (stampValue (rTxnReadTs R T)) allowedTimestamps = Bool.true)
    (req_ts_allowed : ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I → I ≤ TLA.TSeq.len (shardTxnReqs S T) →
      ¬isCoordEntry (TLA.TSeq.nth (shardTxnReqs S T) I) = Bool.true → TLA.FinSet.mem (reqReadTs (TLA.TSeq.nth
      (shardTxnReqs S T) I)) allowedTimestamps = Bool.true)
    (active_ts_allowed : ∀ (S : shard) (T : txid), snapActive S T = Bool.true → TLA.FinSet.mem (snapTs S T)
      allowedTimestamps = Bool.true)
    (participants_update_ops : ∀ (p : participantSeq) (s : shard) (o : MongoDBData.ReqOp) (i : ℤ), 1 ≤ i → i ≤ participantsLen p → participantOps (updateParticipants p s o) i = if participantShard p i = s then (participantOps p i).insert o else participantOps p i)
    (snapshot_put_value : ∀ (m : snapshotMap) (k j : key) (v : versionValue), snapshotAt (snapshotPut m k v) j = if j = k then v else snapshotAt m j)
    (hguard8 : ∀ (t : txid) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len (if p1 = t then TLA.TSeq.concat (ops p1)
      (shardOps p0 p1) else ops t) → ∀ (j : ℤ), 1 ≤ j → j ≤ TLA.TSeq.len (if p1 = t then TLA.TSeq.concat (ops
      p1) (shardOps p0 p1) else ops t) → operationKind (TLA.TSeq.nth (if p1 = t then TLA.TSeq.concat (ops p1)
      (shardOps p0 p1) else ops t) i) = MongoDBData.OpKind.write ∧ operationKind (TLA.TSeq.nth (if p1 = t then
      TLA.TSeq.concat (ops p1) (shardOps p0 p1) else ops t) j) = MongoDBData.OpKind.write ∧ operationKey
      (TLA.TSeq.nth (if p1 = t then TLA.TSeq.concat (ops p1) (shardOps p0 p1) else ops t) i) = operationKey
      (TLA.TSeq.nth (if p1 = t then TLA.TSeq.concat (ops p1) (shardOps p0 p1) else ops t) j) → i = j)
    (hcond1_0 : TLA.TSeq.len (ops p1) = 0)
    (hcond1_1 : 0 < TLA.TSeq.len (shardOps p0 p1))
    (enum_ne_0 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.write)
    (enum_ne_1 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.coordCommit)
    (enum_ne_2 : MongoDBData.ReqOp.write ≠ MongoDBData.ReqOp.coordCommit)
    (enum_ne_3 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commit)
    (enum_ne_4 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commitDurable)
    (enum_ne_5 : MongoDBData.LogKind.commit ≠ MongoDBData.LogKind.commitDurable)
    (enum_ne_6 : MongoDBData.OpKind.read ≠ MongoDBData.OpKind.write) :
    ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I → I ≤ TLA.TSeq.len (if p0 = S ∧ p1 = T then TLA.TSeq.empty else
      shardTxnReqs S T) → ¬isCoordEntry (TLA.TSeq.nth (if p0 = S ∧ p1 = T then TLA.TSeq.empty else
      shardTxnReqs S T) I) = Bool.true → TLA.FinSet.mem (reqReadTs (TLA.TSeq.nth (if p0 = S ∧ p1 = T then
      TLA.TSeq.empty else shardTxnReqs S T) I)) allowedTimestamps = Bool.true := by
  intro S T I h1 h2 h3
  by_cases h : p0 = S ∧ p1 = T
  · exfalso
    rw [if_pos h, requests_empty_length] at h2
    omega
  · rw [if_neg h] at h2 h3 ⊢
    exact req_ts_allowed S T I h1 h2 h3

@[chain_leaf]
theorem ShardTxnCommit.path6.req_ts_allowed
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
    (p0 : shard)
    (p1 : txid)
    (x : commitStamp)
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
    (timestamped : ℤ → commitStamp)
    (stampValue : commitStamp → ℤ)
    (allowedTimestamps : timestampSet)
    (emptyMaxChoice : ℤ)
    (maxCommittedTimestamp : logSeq → ℤ)
    (timestamps_empty : ∀ (x : ℤ), ¬TLA.FinSet.mem (κ := timestampSet) x TLA.FinSet.empty = Bool.true)
    (timestamps_insert : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) = Bool.true
      ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (timestamps_remove : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) = Bool.true
      ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
    (stamps_empty : ∀ (x : commitStamp), ¬TLA.FinSet.mem (κ := stampSet) x TLA.FinSet.empty = Bool.true)
    (stamps_insert : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) =
      Bool.true ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (stamps_remove : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) =
      Bool.true ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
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
    (stamp_cases : ∀ (c : commitStamp), c = noCommitStamp ∨ ∃ n, timestamped n = c)
    (stamp_disjoint : ∀ (n : ℤ), timestamped n ≠ noCommitStamp)
    (stamp_reads : ∀ (n : ℤ), stampValue (timestamped n) = n)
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
    (hcond0 : ¬x = noCommitStamp)
    (rTxnReadTs : router → txid → commitStamp)
    (shardTxnReqs : shard → txid → requestSeq)
    (shardTxns : shard → txid → Bool)
    (commitMessages : shard → txid → stampSet)
    (shardOps : shard → txid → opSeq)
    (ops : txid → opSeq)
    (snapActive : shard → txid → Bool)
    (snapCommitted : shard → txid → Bool)
    (snapAborted : shard → txid → Bool)
    (snapPrepared : shard → txid → Bool)
    (snapTs : shard → txid → ℤ)
    (snapPrepareTs : shard → txid → ℤ)
    (stableTs : shard → ℤ)
    (hguard0 : shardTxns p0 p1 = Bool.true)
    (hguard1 : TLA.FinSet.mem x (commitMessages p0 p1) = Bool.true)
    (hguard3 : snapActive p0 p1 = Bool.true)
    (hguard4 : snapActive p0 p1 = Bool.true)
    (hguard5 : snapPrepared p0 p1 = Bool.true)
    (hguard6 : ¬snapAborted p0 p1 = Bool.true)
    (hcond1 : ¬(TLA.TSeq.len (ops p1) = 0 ∧ 0 < TLA.TSeq.len (shardOps p0 p1)))
    (hcond2 : ∃ t, ¬p1 = t → snapCommitted p0 t = Bool.true)
    (hguard2 : stampValue x > stableTs p0)
    (hguard7 : stampValue x ≥ snapPrepareTs p0 p1)
    (router_ts_allowed : ∀ (R : router) (T : txid), rTxnReadTs R T ≠ noCommitStamp → TLA.FinSet.mem
      (stampValue (rTxnReadTs R T)) allowedTimestamps = Bool.true)
    (req_ts_allowed : ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I → I ≤ TLA.TSeq.len (shardTxnReqs S T) →
      ¬isCoordEntry (TLA.TSeq.nth (shardTxnReqs S T) I) = Bool.true → TLA.FinSet.mem (reqReadTs (TLA.TSeq.nth
      (shardTxnReqs S T) I)) allowedTimestamps = Bool.true)
    (active_ts_allowed : ∀ (S : shard) (T : txid), snapActive S T = Bool.true → TLA.FinSet.mem (snapTs S T)
      allowedTimestamps = Bool.true)
    (participants_update_ops : ∀ (p : participantSeq) (s : shard) (o : MongoDBData.ReqOp) (i : ℤ), 1 ≤ i → i ≤ participantsLen p → participantOps (updateParticipants p s o) i = if participantShard p i = s then (participantOps p i).insert o else participantOps p i)
    (snapshot_put_value : ∀ (m : snapshotMap) (k j : key) (v : versionValue), snapshotAt (snapshotPut m k v) j = if j = k then v else snapshotAt m j)
    (hguard8 : ∀ (t : txid) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len (if p1 = t then TLA.TSeq.concat (ops p1)
      (shardOps p0 p1) else ops t) → ∀ (j : ℤ), 1 ≤ j → j ≤ TLA.TSeq.len (if p1 = t then TLA.TSeq.concat (ops
      p1) (shardOps p0 p1) else ops t) → operationKind (TLA.TSeq.nth (if p1 = t then TLA.TSeq.concat (ops p1)
      (shardOps p0 p1) else ops t) i) = MongoDBData.OpKind.write ∧ operationKind (TLA.TSeq.nth (if p1 = t then
      TLA.TSeq.concat (ops p1) (shardOps p0 p1) else ops t) j) = MongoDBData.OpKind.write ∧ operationKey
      (TLA.TSeq.nth (if p1 = t then TLA.TSeq.concat (ops p1) (shardOps p0 p1) else ops t) i) = operationKey
      (TLA.TSeq.nth (if p1 = t then TLA.TSeq.concat (ops p1) (shardOps p0 p1) else ops t) j) → i = j)
    (enum_ne_0 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.write)
    (enum_ne_1 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.coordCommit)
    (enum_ne_2 : MongoDBData.ReqOp.write ≠ MongoDBData.ReqOp.coordCommit)
    (enum_ne_3 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commit)
    (enum_ne_4 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commitDurable)
    (enum_ne_5 : MongoDBData.LogKind.commit ≠ MongoDBData.LogKind.commitDurable)
    (enum_ne_6 : MongoDBData.OpKind.read ≠ MongoDBData.OpKind.write) :
    ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I → I ≤ TLA.TSeq.len (if p0 = S ∧ p1 = T then TLA.TSeq.empty else
      shardTxnReqs S T) → ¬isCoordEntry (TLA.TSeq.nth (if p0 = S ∧ p1 = T then TLA.TSeq.empty else
      shardTxnReqs S T) I) = Bool.true → TLA.FinSet.mem (reqReadTs (TLA.TSeq.nth (if p0 = S ∧ p1 = T then
      TLA.TSeq.empty else shardTxnReqs S T) I)) allowedTimestamps = Bool.true := by
  intro S T I h1 h2 h3
  by_cases h : p0 = S ∧ p1 = T
  · exfalso
    rw [if_pos h, requests_empty_length] at h2
    omega
  · rw [if_neg h] at h2 h3 ⊢
    exact req_ts_allowed S T I h1 h2 h3

@[chain_leaf]
theorem ShardTxnCoordinateCommit.path0.req_ts_allowed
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
    (p0 : shard)
    (p1 : txid)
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
    (timestamped : ℤ → commitStamp)
    (stampValue : commitStamp → ℤ)
    (allowedTimestamps : timestampSet)
    (emptyMaxChoice : ℤ)
    (maxCommittedTimestamp : logSeq → ℤ)
    (timestamps_empty : ∀ (x : ℤ), ¬TLA.FinSet.mem (κ := timestampSet) x TLA.FinSet.empty = Bool.true)
    (timestamps_insert : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) = Bool.true
      ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (timestamps_remove : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) = Bool.true
      ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
    (stamps_empty : ∀ (x : commitStamp), ¬TLA.FinSet.mem (κ := stampSet) x TLA.FinSet.empty = Bool.true)
    (stamps_insert : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) =
      Bool.true ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (stamps_remove : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) =
      Bool.true ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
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
    (stamp_cases : ∀ (c : commitStamp), c = noCommitStamp ∨ ∃ n, timestamped n = c)
    (stamp_disjoint : ∀ (n : ℤ), timestamped n ≠ noCommitStamp)
    (stamp_reads : ∀ (n : ℤ), stampValue (timestamped n) = n)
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
    (coordSelf : shard → txid → Bool)
    (snapActive : shard → txid → Bool)
    (snapTs : shard → txid → ℤ)
    (hguard0 : shardTxns p0 p1 = Bool.true)
    (hguard1 : ¬shardTxnReqs p0 p1 = TLA.TSeq.empty)
    (hguard3 : coordSelf p0 p1 = Bool.true)
    (hguard2 : reqOp (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = MongoDBData.ReqOp.coordCommit)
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
    (enum_cases_3 : reqOp (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = MongoDBData.ReqOp.read ∨ reqOp (TLA.TSeq.nth
      (shardTxnReqs p0 p1) 1) = MongoDBData.ReqOp.write ∨ reqOp (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) =
      MongoDBData.ReqOp.coordCommit)
    (enum_ne_4 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commit)
    (enum_ne_5 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commitDurable)
    (enum_ne_6 : MongoDBData.LogKind.commit ≠ MongoDBData.LogKind.commitDurable) :
    ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I → I ≤ TLA.TSeq.len (if p0 = S ∧ p1 = T then TLA.TSeq.tail
      (shardTxnReqs p0 p1) else shardTxnReqs S T) → ¬isCoordEntry (TLA.TSeq.nth (if p0 = S ∧ p1 = T then
      TLA.TSeq.tail (shardTxnReqs p0 p1) else shardTxnReqs S T) I) = Bool.true → TLA.FinSet.mem (reqReadTs
      (TLA.TSeq.nth (if p0 = S ∧ p1 = T then TLA.TSeq.tail (shardTxnReqs p0 p1) else shardTxnReqs S T) I))
      allowedTimestamps = Bool.true := by
  intro S T I h1 h2 h3
  have hpos : 0 < TLA.TSeq.len (shardTxnReqs p0 p1) := by
    by_contra hn
    have h0 : TLA.TSeq.len (shardTxnReqs p0 p1) = 0 := by
      have := requests_length_nonneg (shardTxnReqs p0 p1)
      omega
    apply hguard1
    apply requests_extensional
    · rw [h0, requests_empty_length]
    · intro i hi1 hi2
      omega
  by_cases h : p0 = S ∧ p1 = T
  · rw [if_pos h] at h2 h3 ⊢
    rw [requests_tail_length _ hpos] at h2
    rw [requests_tail_entry _ _ h1 (by omega)] at h3 ⊢
    obtain ⟨rfl, rfl⟩ := h
    exact req_ts_allowed p0 p1 (I + 1) (by omega) (by omega) h3
  · rw [if_neg h] at h2 h3 ⊢
    exact req_ts_allowed S T I h1 h2 h3

@[chain_leaf]
theorem ShardTxnRead.path1.req_ts_allowed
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
    (p0 : shard)
    (p1 : txid)
    (p2 : key)
    (x : versionValue)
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
    (timestamped : ℤ → commitStamp)
    (stampValue : commitStamp → ℤ)
    (allowedTimestamps : timestampSet)
    (emptyMaxChoice : ℤ)
    (maxCommittedTimestamp : logSeq → ℤ)
    (timestamps_empty : ∀ (x : ℤ), ¬TLA.FinSet.mem (κ := timestampSet) x TLA.FinSet.empty = Bool.true)
    (timestamps_insert : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) = Bool.true
      ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (timestamps_remove : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) = Bool.true
      ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
    (stamps_empty : ∀ (x : commitStamp), ¬TLA.FinSet.mem (κ := stampSet) x TLA.FinSet.empty = Bool.true)
    (stamps_insert : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) =
      Bool.true ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (stamps_remove : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) =
      Bool.true ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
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
    (stamp_cases : ∀ (c : commitStamp), c = noCommitStamp ∨ ∃ n, timestamped n = c)
    (stamp_disjoint : ∀ (n : ℤ), timestamped n ≠ noCommitStamp)
    (stamp_reads : ∀ (n : ℤ), stampValue (timestamped n) = n)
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
    (hcond2 : ¬x = noVersion)
    (rTxnReadTs : router → txid → commitStamp)
    (shardTxnReqs : shard → txid → requestSeq)
    (shardTxns : shard → txid → Bool)
    (shardPreparedTxns : shard → txid → Bool)
    (log : shard → logSeq)
    (snapActive : shard → txid → Bool)
    (snapAborted : shard → txid → Bool)
    (snapPrepared : shard → txid → Bool)
    (snapTs : shard → txid → ℤ)
    (snapPrepareTs : shard → txid → ℤ)
    (snapValues : shard → txid → snapshotMap)
    (hguard0 : ¬shardTxnReqs p0 p1 = TLA.TSeq.empty)
    (hguard1 : shardTxns p0 p1 = Bool.true)
    (hguard2 : ¬shardPreparedTxns p0 p1 = Bool.true)
    (hguard6 : snapActive p0 p1 = Bool.true)
    (hguard7 : snapActive p0 p1 = Bool.true → ¬snapPrepared p0 p1 = Bool.true)
    (hguard8 : ¬snapAborted p0 p1 = Bool.true)
    (hguard3 : reqOp (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = MongoDBData.ReqOp.read)
    (hguard4 : ¬isCoordEntry (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = Bool.true)
    (hguard5 : reqKey (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = p2)
    (hcond0 : ∃ tOther, tOther ≠ p1 ∧ ∃ i, 1 ≤ i ∧ i ≤ TLA.TSeq.len (log p0) ∧ ∃ j, 1 ≤ j ∧ j ≤ TLA.TSeq.len
      (log p0) ∧ logKind (TLA.TSeq.nth (log p0) i) = MongoDBData.LogKind.prepare ∧ logTxn (TLA.TSeq.nth (log
      p0) i) = tOther ∧ logKind (TLA.TSeq.nth (log p0) j) ≠ MongoDBData.LogKind.prepare ∧ logTxn (TLA.TSeq.nth
      (log p0) j) = tOther ∧ logTs (TLA.TSeq.nth (log p0) j) ≤ snapTs p0 p1 ∧ TLA.FinMap.has p2 (logData
      (TLA.TSeq.nth (log p0) j)) = Bool.true ∧ ¬snapshotHasWrite (snapValues p0 p1) p2 = Bool.true)
    (hguard9 : x = logReadPrefix (log p0) p2 (snapTs p0 p1) (TLA.TSeq.len (log p0)))
    (router_ts_allowed : ∀ (R : router) (T : txid), rTxnReadTs R T ≠ noCommitStamp → TLA.FinSet.mem
      (stampValue (rTxnReadTs R T)) allowedTimestamps = Bool.true)
    (req_ts_allowed : ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I → I ≤ TLA.TSeq.len (shardTxnReqs S T) →
      ¬isCoordEntry (TLA.TSeq.nth (shardTxnReqs S T) I) = Bool.true → TLA.FinSet.mem (reqReadTs (TLA.TSeq.nth
      (shardTxnReqs S T) I)) allowedTimestamps = Bool.true)
    (active_ts_allowed : ∀ (S : shard) (T : txid), snapActive S T = Bool.true → TLA.FinSet.mem (snapTs S T)
      allowedTimestamps = Bool.true)
    (participants_update_ops : ∀ (p : participantSeq) (s : shard) (o : MongoDBData.ReqOp) (i : ℤ), 1 ≤ i → i ≤ participantsLen p → participantOps (updateParticipants p s o) i = if participantShard p i = s then (participantOps p i).insert o else participantOps p i)
    (snapshot_put_value : ∀ (m : snapshotMap) (k j : key) (v : versionValue), snapshotAt (snapshotPut m k v) j = if j = k then v else snapshotAt m j)
    (hcond1 : ¬∃ tother, tother ≠ p1 ∧ snapActive p0 tother = Bool.true ∧ snapPrepared p0 tother = Bool.true ∧
      (snapActive p0 tother = Bool.true ∧ snapshotHasWrite (snapValues p0 tother) p2 = Bool.true) ∧
      snapPrepareTs p0 tother ≤ snapTs p0 p1)
    (enum_ne_0 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.write)
    (enum_ne_1 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.coordCommit)
    (enum_ne_2 : MongoDBData.ReqOp.write ≠ MongoDBData.ReqOp.coordCommit)
    (enum_cases_3 : reqOp (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = MongoDBData.ReqOp.read ∨ reqOp (TLA.TSeq.nth
      (shardTxnReqs p0 p1) 1) = MongoDBData.ReqOp.write ∨ reqOp (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) =
      MongoDBData.ReqOp.coordCommit)
    (enum_ne_4 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commit)
    (enum_ne_5 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commitDurable)
    (enum_ne_6 : MongoDBData.LogKind.commit ≠ MongoDBData.LogKind.commitDurable) :
    ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I → I ≤ TLA.TSeq.len (if p0 = S ∧ p1 = T then TLA.TSeq.tail
      (shardTxnReqs p0 p1) else shardTxnReqs S T) → ¬isCoordEntry (TLA.TSeq.nth (if p0 = S ∧ p1 = T then
      TLA.TSeq.tail (shardTxnReqs p0 p1) else shardTxnReqs S T) I) = Bool.true → TLA.FinSet.mem (reqReadTs
      (TLA.TSeq.nth (if p0 = S ∧ p1 = T then TLA.TSeq.tail (shardTxnReqs p0 p1) else shardTxnReqs S T) I))
      allowedTimestamps = Bool.true := by
  intro S T I h1 h2 h3
  have hpos : 0 < TLA.TSeq.len (shardTxnReqs p0 p1) := by
    by_contra hn
    have h0 : TLA.TSeq.len (shardTxnReqs p0 p1) = 0 := by
      have := requests_length_nonneg (shardTxnReqs p0 p1)
      omega
    apply hguard0
    apply requests_extensional
    · rw [h0, requests_empty_length]
    · intro i hi1 hi2
      omega
  by_cases h : p0 = S ∧ p1 = T
  · rw [if_pos h] at h2 h3 ⊢
    rw [requests_tail_length _ hpos] at h2
    rw [requests_tail_entry _ _ h1 (by omega)] at h3 ⊢
    obtain ⟨rfl, rfl⟩ := h
    exact req_ts_allowed p0 p1 (I + 1) (by omega) (by omega) h3
  · rw [if_neg h] at h2 h3 ⊢
    exact req_ts_allowed S T I h1 h2 h3

@[chain_leaf]
theorem ShardTxnRead.path2.req_ts_allowed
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
    (p0 : shard)
    (p1 : txid)
    (p2 : key)
    (x : versionValue)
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
    (timestamped : ℤ → commitStamp)
    (stampValue : commitStamp → ℤ)
    (allowedTimestamps : timestampSet)
    (emptyMaxChoice : ℤ)
    (maxCommittedTimestamp : logSeq → ℤ)
    (timestamps_empty : ∀ (x : ℤ), ¬TLA.FinSet.mem (κ := timestampSet) x TLA.FinSet.empty = Bool.true)
    (timestamps_insert : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) = Bool.true
      ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (timestamps_remove : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) = Bool.true
      ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
    (stamps_empty : ∀ (x : commitStamp), ¬TLA.FinSet.mem (κ := stampSet) x TLA.FinSet.empty = Bool.true)
    (stamps_insert : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) =
      Bool.true ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (stamps_remove : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) =
      Bool.true ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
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
    (stamp_cases : ∀ (c : commitStamp), c = noCommitStamp ∨ ∃ n, timestamped n = c)
    (stamp_disjoint : ∀ (n : ℤ), timestamped n ≠ noCommitStamp)
    (stamp_reads : ∀ (n : ℤ), stampValue (timestamped n) = n)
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
    (hcond2 : ¬¬x = noVersion)
    (rTxnReadTs : router → txid → commitStamp)
    (shardTxnReqs : shard → txid → requestSeq)
    (shardTxns : shard → txid → Bool)
    (shardPreparedTxns : shard → txid → Bool)
    (log : shard → logSeq)
    (snapActive : shard → txid → Bool)
    (snapAborted : shard → txid → Bool)
    (snapPrepared : shard → txid → Bool)
    (snapTs : shard → txid → ℤ)
    (snapPrepareTs : shard → txid → ℤ)
    (snapValues : shard → txid → snapshotMap)
    (hguard0 : ¬shardTxnReqs p0 p1 = TLA.TSeq.empty)
    (hguard1 : shardTxns p0 p1 = Bool.true)
    (hguard2 : ¬shardPreparedTxns p0 p1 = Bool.true)
    (hguard6 : snapActive p0 p1 = Bool.true)
    (hguard7 : snapActive p0 p1 = Bool.true → ¬snapPrepared p0 p1 = Bool.true)
    (hguard8 : ¬snapAborted p0 p1 = Bool.true)
    (hguard3 : reqOp (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = MongoDBData.ReqOp.read)
    (hguard4 : ¬isCoordEntry (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = Bool.true)
    (hguard5 : reqKey (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = p2)
    (hcond0 : ∃ tOther, tOther ≠ p1 ∧ ∃ i, 1 ≤ i ∧ i ≤ TLA.TSeq.len (log p0) ∧ ∃ j, 1 ≤ j ∧ j ≤ TLA.TSeq.len
      (log p0) ∧ logKind (TLA.TSeq.nth (log p0) i) = MongoDBData.LogKind.prepare ∧ logTxn (TLA.TSeq.nth (log
      p0) i) = tOther ∧ logKind (TLA.TSeq.nth (log p0) j) ≠ MongoDBData.LogKind.prepare ∧ logTxn (TLA.TSeq.nth
      (log p0) j) = tOther ∧ logTs (TLA.TSeq.nth (log p0) j) ≤ snapTs p0 p1 ∧ TLA.FinMap.has p2 (logData
      (TLA.TSeq.nth (log p0) j)) = Bool.true ∧ ¬snapshotHasWrite (snapValues p0 p1) p2 = Bool.true)
    (hguard9 : x = logReadPrefix (log p0) p2 (snapTs p0 p1) (TLA.TSeq.len (log p0)))
    (router_ts_allowed : ∀ (R : router) (T : txid), rTxnReadTs R T ≠ noCommitStamp → TLA.FinSet.mem
      (stampValue (rTxnReadTs R T)) allowedTimestamps = Bool.true)
    (req_ts_allowed : ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I → I ≤ TLA.TSeq.len (shardTxnReqs S T) →
      ¬isCoordEntry (TLA.TSeq.nth (shardTxnReqs S T) I) = Bool.true → TLA.FinSet.mem (reqReadTs (TLA.TSeq.nth
      (shardTxnReqs S T) I)) allowedTimestamps = Bool.true)
    (active_ts_allowed : ∀ (S : shard) (T : txid), snapActive S T = Bool.true → TLA.FinSet.mem (snapTs S T)
      allowedTimestamps = Bool.true)
    (participants_update_ops : ∀ (p : participantSeq) (s : shard) (o : MongoDBData.ReqOp) (i : ℤ), 1 ≤ i → i ≤ participantsLen p → participantOps (updateParticipants p s o) i = if participantShard p i = s then (participantOps p i).insert o else participantOps p i)
    (snapshot_put_value : ∀ (m : snapshotMap) (k j : key) (v : versionValue), snapshotAt (snapshotPut m k v) j = if j = k then v else snapshotAt m j)
    (hcond1 : ¬∃ tother, tother ≠ p1 ∧ snapActive p0 tother = Bool.true ∧ snapPrepared p0 tother = Bool.true ∧
      (snapActive p0 tother = Bool.true ∧ snapshotHasWrite (snapValues p0 tother) p2 = Bool.true) ∧
      snapPrepareTs p0 tother ≤ snapTs p0 p1)
    (enum_ne_0 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.write)
    (enum_ne_1 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.coordCommit)
    (enum_ne_2 : MongoDBData.ReqOp.write ≠ MongoDBData.ReqOp.coordCommit)
    (enum_cases_3 : reqOp (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = MongoDBData.ReqOp.read ∨ reqOp (TLA.TSeq.nth
      (shardTxnReqs p0 p1) 1) = MongoDBData.ReqOp.write ∨ reqOp (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) =
      MongoDBData.ReqOp.coordCommit)
    (enum_ne_4 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commit)
    (enum_ne_5 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commitDurable)
    (enum_ne_6 : MongoDBData.LogKind.commit ≠ MongoDBData.LogKind.commitDurable) :
    ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I → I ≤ TLA.TSeq.len (if p0 = S ∧ p1 = T then TLA.TSeq.tail
      (shardTxnReqs p0 p1) else shardTxnReqs S T) → ¬isCoordEntry (TLA.TSeq.nth (if p0 = S ∧ p1 = T then
      TLA.TSeq.tail (shardTxnReqs p0 p1) else shardTxnReqs S T) I) = Bool.true → TLA.FinSet.mem (reqReadTs
      (TLA.TSeq.nth (if p0 = S ∧ p1 = T then TLA.TSeq.tail (shardTxnReqs p0 p1) else shardTxnReqs S T) I))
      allowedTimestamps = Bool.true := by
  intro S T I h1 h2 h3
  have hpos : 0 < TLA.TSeq.len (shardTxnReqs p0 p1) := by
    by_contra hn
    have h0 : TLA.TSeq.len (shardTxnReqs p0 p1) = 0 := by
      have := requests_length_nonneg (shardTxnReqs p0 p1)
      omega
    apply hguard0
    apply requests_extensional
    · rw [h0, requests_empty_length]
    · intro i hi1 hi2
      omega
  by_cases h : p0 = S ∧ p1 = T
  · rw [if_pos h] at h2 h3 ⊢
    rw [requests_tail_length _ hpos] at h2
    rw [requests_tail_entry _ _ h1 (by omega)] at h3 ⊢
    obtain ⟨rfl, rfl⟩ := h
    exact req_ts_allowed p0 p1 (I + 1) (by omega) (by omega) h3
  · rw [if_neg h] at h2 h3 ⊢
    exact req_ts_allowed S T I h1 h2 h3

@[chain_leaf]
theorem ShardTxnRead.path4.req_ts_allowed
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
    (p0 : shard)
    (p1 : txid)
    (p2 : key)
    (x : versionValue)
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
    (timestamped : ℤ → commitStamp)
    (stampValue : commitStamp → ℤ)
    (allowedTimestamps : timestampSet)
    (emptyMaxChoice : ℤ)
    (maxCommittedTimestamp : logSeq → ℤ)
    (timestamps_empty : ∀ (x : ℤ), ¬TLA.FinSet.mem (κ := timestampSet) x TLA.FinSet.empty = Bool.true)
    (timestamps_insert : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) = Bool.true
      ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (timestamps_remove : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) = Bool.true
      ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
    (stamps_empty : ∀ (x : commitStamp), ¬TLA.FinSet.mem (κ := stampSet) x TLA.FinSet.empty = Bool.true)
    (stamps_insert : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) =
      Bool.true ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (stamps_remove : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) =
      Bool.true ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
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
    (stamp_cases : ∀ (c : commitStamp), c = noCommitStamp ∨ ∃ n, timestamped n = c)
    (stamp_disjoint : ∀ (n : ℤ), timestamped n ≠ noCommitStamp)
    (stamp_reads : ∀ (n : ℤ), stampValue (timestamped n) = n)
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
    (hcond2 : ¬x = noVersion)
    (rTxnReadTs : router → txid → commitStamp)
    (shardTxnReqs : shard → txid → requestSeq)
    (shardTxns : shard → txid → Bool)
    (shardPreparedTxns : shard → txid → Bool)
    (log : shard → logSeq)
    (snapActive : shard → txid → Bool)
    (snapAborted : shard → txid → Bool)
    (snapPrepared : shard → txid → Bool)
    (snapTs : shard → txid → ℤ)
    (snapPrepareTs : shard → txid → ℤ)
    (snapValues : shard → txid → snapshotMap)
    (hguard0 : ¬shardTxnReqs p0 p1 = TLA.TSeq.empty)
    (hguard1 : shardTxns p0 p1 = Bool.true)
    (hguard2 : ¬shardPreparedTxns p0 p1 = Bool.true)
    (hguard6 : snapActive p0 p1 = Bool.true)
    (hguard7 : snapActive p0 p1 = Bool.true → ¬snapPrepared p0 p1 = Bool.true)
    (hguard8 : ¬snapAborted p0 p1 = Bool.true)
    (hguard3 : reqOp (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = MongoDBData.ReqOp.read)
    (hguard4 : ¬isCoordEntry (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = Bool.true)
    (hguard5 : reqKey (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = p2)
    (hcond0 : ¬∃ tOther, tOther ≠ p1 ∧ ∃ i, 1 ≤ i ∧ i ≤ TLA.TSeq.len (log p0) ∧ ∃ j, 1 ≤ j ∧ j ≤ TLA.TSeq.len
      (log p0) ∧ logKind (TLA.TSeq.nth (log p0) i) = MongoDBData.LogKind.prepare ∧ logTxn (TLA.TSeq.nth (log
      p0) i) = tOther ∧ logKind (TLA.TSeq.nth (log p0) j) ≠ MongoDBData.LogKind.prepare ∧ logTxn (TLA.TSeq.nth
      (log p0) j) = tOther ∧ logTs (TLA.TSeq.nth (log p0) j) ≤ snapTs p0 p1 ∧ TLA.FinMap.has p2 (logData
      (TLA.TSeq.nth (log p0) j)) = Bool.true ∧ ¬snapshotHasWrite (snapValues p0 p1) p2 = Bool.true)
    (hguard9 : x = snapshotAt (snapValues p0 p1) p2)
    (router_ts_allowed : ∀ (R : router) (T : txid), rTxnReadTs R T ≠ noCommitStamp → TLA.FinSet.mem
      (stampValue (rTxnReadTs R T)) allowedTimestamps = Bool.true)
    (req_ts_allowed : ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I → I ≤ TLA.TSeq.len (shardTxnReqs S T) →
      ¬isCoordEntry (TLA.TSeq.nth (shardTxnReqs S T) I) = Bool.true → TLA.FinSet.mem (reqReadTs (TLA.TSeq.nth
      (shardTxnReqs S T) I)) allowedTimestamps = Bool.true)
    (active_ts_allowed : ∀ (S : shard) (T : txid), snapActive S T = Bool.true → TLA.FinSet.mem (snapTs S T)
      allowedTimestamps = Bool.true)
    (participants_update_ops : ∀ (p : participantSeq) (s : shard) (o : MongoDBData.ReqOp) (i : ℤ), 1 ≤ i → i ≤ participantsLen p → participantOps (updateParticipants p s o) i = if participantShard p i = s then (participantOps p i).insert o else participantOps p i)
    (snapshot_put_value : ∀ (m : snapshotMap) (k j : key) (v : versionValue), snapshotAt (snapshotPut m k v) j = if j = k then v else snapshotAt m j)
    (hcond1 : ¬∃ tother, tother ≠ p1 ∧ snapActive p0 tother = Bool.true ∧ snapPrepared p0 tother = Bool.true ∧
      (snapActive p0 tother = Bool.true ∧ snapshotHasWrite (snapValues p0 tother) p2 = Bool.true) ∧
      snapPrepareTs p0 tother ≤ snapTs p0 p1)
    (enum_ne_0 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.write)
    (enum_ne_1 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.coordCommit)
    (enum_ne_2 : MongoDBData.ReqOp.write ≠ MongoDBData.ReqOp.coordCommit)
    (enum_cases_3 : reqOp (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = MongoDBData.ReqOp.read ∨ reqOp (TLA.TSeq.nth
      (shardTxnReqs p0 p1) 1) = MongoDBData.ReqOp.write ∨ reqOp (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) =
      MongoDBData.ReqOp.coordCommit)
    (enum_ne_4 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commit)
    (enum_ne_5 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commitDurable)
    (enum_ne_6 : MongoDBData.LogKind.commit ≠ MongoDBData.LogKind.commitDurable) :
    ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I → I ≤ TLA.TSeq.len (if p0 = S ∧ p1 = T then TLA.TSeq.tail
      (shardTxnReqs p0 p1) else shardTxnReqs S T) → ¬isCoordEntry (TLA.TSeq.nth (if p0 = S ∧ p1 = T then
      TLA.TSeq.tail (shardTxnReqs p0 p1) else shardTxnReqs S T) I) = Bool.true → TLA.FinSet.mem (reqReadTs
      (TLA.TSeq.nth (if p0 = S ∧ p1 = T then TLA.TSeq.tail (shardTxnReqs p0 p1) else shardTxnReqs S T) I))
      allowedTimestamps = Bool.true := by
  intro S T I h1 h2 h3
  have hpos : 0 < TLA.TSeq.len (shardTxnReqs p0 p1) := by
    by_contra hn
    have h0 : TLA.TSeq.len (shardTxnReqs p0 p1) = 0 := by
      have := requests_length_nonneg (shardTxnReqs p0 p1)
      omega
    apply hguard0
    apply requests_extensional
    · rw [h0, requests_empty_length]
    · intro i hi1 hi2
      omega
  by_cases h : p0 = S ∧ p1 = T
  · rw [if_pos h] at h2 h3 ⊢
    rw [requests_tail_length _ hpos] at h2
    rw [requests_tail_entry _ _ h1 (by omega)] at h3 ⊢
    obtain ⟨rfl, rfl⟩ := h
    exact req_ts_allowed p0 p1 (I + 1) (by omega) (by omega) h3
  · rw [if_neg h] at h2 h3 ⊢
    exact req_ts_allowed S T I h1 h2 h3

@[chain_leaf]
theorem ShardTxnRead.path5.req_ts_allowed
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
    (p0 : shard)
    (p1 : txid)
    (p2 : key)
    (x : versionValue)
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
    (timestamped : ℤ → commitStamp)
    (stampValue : commitStamp → ℤ)
    (allowedTimestamps : timestampSet)
    (emptyMaxChoice : ℤ)
    (maxCommittedTimestamp : logSeq → ℤ)
    (timestamps_empty : ∀ (x : ℤ), ¬TLA.FinSet.mem (κ := timestampSet) x TLA.FinSet.empty = Bool.true)
    (timestamps_insert : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) = Bool.true
      ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (timestamps_remove : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) = Bool.true
      ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
    (stamps_empty : ∀ (x : commitStamp), ¬TLA.FinSet.mem (κ := stampSet) x TLA.FinSet.empty = Bool.true)
    (stamps_insert : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) =
      Bool.true ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (stamps_remove : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) =
      Bool.true ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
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
    (stamp_cases : ∀ (c : commitStamp), c = noCommitStamp ∨ ∃ n, timestamped n = c)
    (stamp_disjoint : ∀ (n : ℤ), timestamped n ≠ noCommitStamp)
    (stamp_reads : ∀ (n : ℤ), stampValue (timestamped n) = n)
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
    (hcond2 : ¬¬x = noVersion)
    (rTxnReadTs : router → txid → commitStamp)
    (shardTxnReqs : shard → txid → requestSeq)
    (shardTxns : shard → txid → Bool)
    (shardPreparedTxns : shard → txid → Bool)
    (log : shard → logSeq)
    (snapActive : shard → txid → Bool)
    (snapAborted : shard → txid → Bool)
    (snapPrepared : shard → txid → Bool)
    (snapTs : shard → txid → ℤ)
    (snapPrepareTs : shard → txid → ℤ)
    (snapValues : shard → txid → snapshotMap)
    (hguard0 : ¬shardTxnReqs p0 p1 = TLA.TSeq.empty)
    (hguard1 : shardTxns p0 p1 = Bool.true)
    (hguard2 : ¬shardPreparedTxns p0 p1 = Bool.true)
    (hguard6 : snapActive p0 p1 = Bool.true)
    (hguard7 : snapActive p0 p1 = Bool.true → ¬snapPrepared p0 p1 = Bool.true)
    (hguard8 : ¬snapAborted p0 p1 = Bool.true)
    (hguard3 : reqOp (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = MongoDBData.ReqOp.read)
    (hguard4 : ¬isCoordEntry (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = Bool.true)
    (hguard5 : reqKey (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = p2)
    (hcond0 : ¬∃ tOther, tOther ≠ p1 ∧ ∃ i, 1 ≤ i ∧ i ≤ TLA.TSeq.len (log p0) ∧ ∃ j, 1 ≤ j ∧ j ≤ TLA.TSeq.len
      (log p0) ∧ logKind (TLA.TSeq.nth (log p0) i) = MongoDBData.LogKind.prepare ∧ logTxn (TLA.TSeq.nth (log
      p0) i) = tOther ∧ logKind (TLA.TSeq.nth (log p0) j) ≠ MongoDBData.LogKind.prepare ∧ logTxn (TLA.TSeq.nth
      (log p0) j) = tOther ∧ logTs (TLA.TSeq.nth (log p0) j) ≤ snapTs p0 p1 ∧ TLA.FinMap.has p2 (logData
      (TLA.TSeq.nth (log p0) j)) = Bool.true ∧ ¬snapshotHasWrite (snapValues p0 p1) p2 = Bool.true)
    (hguard9 : x = snapshotAt (snapValues p0 p1) p2)
    (router_ts_allowed : ∀ (R : router) (T : txid), rTxnReadTs R T ≠ noCommitStamp → TLA.FinSet.mem
      (stampValue (rTxnReadTs R T)) allowedTimestamps = Bool.true)
    (req_ts_allowed : ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I → I ≤ TLA.TSeq.len (shardTxnReqs S T) →
      ¬isCoordEntry (TLA.TSeq.nth (shardTxnReqs S T) I) = Bool.true → TLA.FinSet.mem (reqReadTs (TLA.TSeq.nth
      (shardTxnReqs S T) I)) allowedTimestamps = Bool.true)
    (active_ts_allowed : ∀ (S : shard) (T : txid), snapActive S T = Bool.true → TLA.FinSet.mem (snapTs S T)
      allowedTimestamps = Bool.true)
    (participants_update_ops : ∀ (p : participantSeq) (s : shard) (o : MongoDBData.ReqOp) (i : ℤ), 1 ≤ i → i ≤ participantsLen p → participantOps (updateParticipants p s o) i = if participantShard p i = s then (participantOps p i).insert o else participantOps p i)
    (snapshot_put_value : ∀ (m : snapshotMap) (k j : key) (v : versionValue), snapshotAt (snapshotPut m k v) j = if j = k then v else snapshotAt m j)
    (hcond1 : ¬∃ tother, tother ≠ p1 ∧ snapActive p0 tother = Bool.true ∧ snapPrepared p0 tother = Bool.true ∧
      (snapActive p0 tother = Bool.true ∧ snapshotHasWrite (snapValues p0 tother) p2 = Bool.true) ∧
      snapPrepareTs p0 tother ≤ snapTs p0 p1)
    (enum_ne_0 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.write)
    (enum_ne_1 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.coordCommit)
    (enum_ne_2 : MongoDBData.ReqOp.write ≠ MongoDBData.ReqOp.coordCommit)
    (enum_cases_3 : reqOp (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = MongoDBData.ReqOp.read ∨ reqOp (TLA.TSeq.nth
      (shardTxnReqs p0 p1) 1) = MongoDBData.ReqOp.write ∨ reqOp (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) =
      MongoDBData.ReqOp.coordCommit)
    (enum_ne_4 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commit)
    (enum_ne_5 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commitDurable)
    (enum_ne_6 : MongoDBData.LogKind.commit ≠ MongoDBData.LogKind.commitDurable) :
    ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I → I ≤ TLA.TSeq.len (if p0 = S ∧ p1 = T then TLA.TSeq.tail
      (shardTxnReqs p0 p1) else shardTxnReqs S T) → ¬isCoordEntry (TLA.TSeq.nth (if p0 = S ∧ p1 = T then
      TLA.TSeq.tail (shardTxnReqs p0 p1) else shardTxnReqs S T) I) = Bool.true → TLA.FinSet.mem (reqReadTs
      (TLA.TSeq.nth (if p0 = S ∧ p1 = T then TLA.TSeq.tail (shardTxnReqs p0 p1) else shardTxnReqs S T) I))
      allowedTimestamps = Bool.true := by
  intro S T I h1 h2 h3
  have hpos : 0 < TLA.TSeq.len (shardTxnReqs p0 p1) := by
    by_contra hn
    have h0 : TLA.TSeq.len (shardTxnReqs p0 p1) = 0 := by
      have := requests_length_nonneg (shardTxnReqs p0 p1)
      omega
    apply hguard0
    apply requests_extensional
    · rw [h0, requests_empty_length]
    · intro i hi1 hi2
      omega
  by_cases h : p0 = S ∧ p1 = T
  · rw [if_pos h] at h2 h3 ⊢
    rw [requests_tail_length _ hpos] at h2
    rw [requests_tail_entry _ _ h1 (by omega)] at h3 ⊢
    obtain ⟨rfl, rfl⟩ := h
    exact req_ts_allowed p0 p1 (I + 1) (by omega) (by omega) h3
  · rw [if_neg h] at h2 h3 ⊢
    exact req_ts_allowed S T I h1 h2 h3

@[chain_leaf]
theorem ShardTxnWrite.path0.req_ts_allowed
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
    (p0 : shard)
    (p1 : txid)
    (p2 : key)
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
    (timestamped : ℤ → commitStamp)
    (stampValue : commitStamp → ℤ)
    (allowedTimestamps : timestampSet)
    (emptyMaxChoice : ℤ)
    (maxCommittedTimestamp : logSeq → ℤ)
    (timestamps_empty : ∀ (x : ℤ), ¬TLA.FinSet.mem (κ := timestampSet) x TLA.FinSet.empty = Bool.true)
    (timestamps_insert : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) = Bool.true
      ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (timestamps_remove : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) = Bool.true
      ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
    (stamps_empty : ∀ (x : commitStamp), ¬TLA.FinSet.mem (κ := stampSet) x TLA.FinSet.empty = Bool.true)
    (stamps_insert : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) =
      Bool.true ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (stamps_remove : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) =
      Bool.true ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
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
    (stamp_cases : ∀ (c : commitStamp), c = noCommitStamp ∨ ∃ n, timestamped n = c)
    (stamp_disjoint : ∀ (n : ℤ), timestamped n ≠ noCommitStamp)
    (stamp_reads : ∀ (n : ℤ), stampValue (timestamped n) = n)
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
    (log : shard → logSeq)
    (snapActive : shard → txid → Bool)
    (snapAborted : shard → txid → Bool)
    (snapPrepared : shard → txid → Bool)
    (snapTs : shard → txid → ℤ)
    (snapValues : shard → txid → snapshotMap)
    (hguard0 : shardTxns p0 p1 = Bool.true)
    (hguard1 : ¬shardPreparedTxns p0 p1 = Bool.true)
    (hguard2 : ¬shardTxnReqs p0 p1 = TLA.TSeq.empty)
    (hguard6 : snapActive p0 p1 = Bool.true)
    (hguard7 : snapActive p0 p1 = Bool.true → ¬snapPrepared p0 p1 = Bool.true)
    (hguard8 : ¬snapAborted p0 p1 = Bool.true)
    (hguard3 : reqOp (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = MongoDBData.ReqOp.write)
    (hguard4 : ¬isCoordEntry (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = Bool.true)
    (hguard5 : reqKey (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = p2)
    (router_ts_allowed : ∀ (R : router) (T : txid), rTxnReadTs R T ≠ noCommitStamp → TLA.FinSet.mem
      (stampValue (rTxnReadTs R T)) allowedTimestamps = Bool.true)
    (req_ts_allowed : ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I → I ≤ TLA.TSeq.len (shardTxnReqs S T) →
      ¬isCoordEntry (TLA.TSeq.nth (shardTxnReqs S T) I) = Bool.true → TLA.FinSet.mem (reqReadTs (TLA.TSeq.nth
      (shardTxnReqs S T) I)) allowedTimestamps = Bool.true)
    (active_ts_allowed : ∀ (S : shard) (T : txid), snapActive S T = Bool.true → TLA.FinSet.mem (snapTs S T)
      allowedTimestamps = Bool.true)
    (participants_update_ops : ∀ (p : participantSeq) (s : shard) (o : MongoDBData.ReqOp) (i : ℤ), 1 ≤ i → i ≤ participantsLen p → participantOps (updateParticipants p s o) i = if participantShard p i = s then (participantOps p i).insert o else participantOps p i)
    (snapshot_put_value : ∀ (m : snapshotMap) (k j : key) (v : versionValue), snapshotAt (snapshotPut m k v) j = if j = k then v else snapshotAt m j)
    (hcond0 : ∃ tOther, tOther ≠ p1 ∧ (snapActive p0 p1 = Bool.true ∧ snapActive p0 tOther = Bool.true ∧
      snapshotHasWrite (snapValues p0 tOther) p2 = Bool.true ∨ ∃ i, 1 ≤ i ∧ i ≤ TLA.TSeq.len (log p0) ∧
      logKind (TLA.TSeq.nth (log p0) i) ≠ MongoDBData.LogKind.prepare ∧ logTs (TLA.TSeq.nth (log p0) i) >
      snapTs p0 p1 ∧ TLA.FinMap.has p2 (logData (TLA.TSeq.nth (log p0) i)) = Bool.true))
    (enum_ne_0 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.write)
    (enum_ne_1 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.coordCommit)
    (enum_ne_2 : MongoDBData.ReqOp.write ≠ MongoDBData.ReqOp.coordCommit)
    (enum_cases_3 : reqOp (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = MongoDBData.ReqOp.read ∨ reqOp (TLA.TSeq.nth
      (shardTxnReqs p0 p1) 1) = MongoDBData.ReqOp.write ∨ reqOp (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) =
      MongoDBData.ReqOp.coordCommit)
    (enum_ne_4 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commit)
    (enum_ne_5 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commitDurable)
    (enum_ne_6 : MongoDBData.LogKind.commit ≠ MongoDBData.LogKind.commitDurable) :
    ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I → I ≤ TLA.TSeq.len (if p0 = S ∧ p1 = T then TLA.TSeq.tail
      (shardTxnReqs p0 p1) else shardTxnReqs S T) → ¬isCoordEntry (TLA.TSeq.nth (if p0 = S ∧ p1 = T then
      TLA.TSeq.tail (shardTxnReqs p0 p1) else shardTxnReqs S T) I) = Bool.true → TLA.FinSet.mem (reqReadTs
      (TLA.TSeq.nth (if p0 = S ∧ p1 = T then TLA.TSeq.tail (shardTxnReqs p0 p1) else shardTxnReqs S T) I))
      allowedTimestamps = Bool.true := by
  intro S T I h1 h2 h3
  have hpos : 0 < TLA.TSeq.len (shardTxnReqs p0 p1) := by
    by_contra hn
    have h0 : TLA.TSeq.len (shardTxnReqs p0 p1) = 0 := by
      have := requests_length_nonneg (shardTxnReqs p0 p1)
      omega
    apply hguard2
    apply requests_extensional
    · rw [h0, requests_empty_length]
    · intro i hi1 hi2
      omega
  by_cases h : p0 = S ∧ p1 = T
  · rw [if_pos h] at h2 h3 ⊢
    rw [requests_tail_length _ hpos] at h2
    rw [requests_tail_entry _ _ h1 (by omega)] at h3 ⊢
    obtain ⟨rfl, rfl⟩ := h
    exact req_ts_allowed p0 p1 (I + 1) (by omega) (by omega) h3
  · rw [if_neg h] at h2 h3 ⊢
    exact req_ts_allowed S T I h1 h2 h3

@[chain_leaf]
theorem ShardTxnWrite.path1.req_ts_allowed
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
    (p0 : shard)
    (p1 : txid)
    (p2 : key)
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
    (timestamped : ℤ → commitStamp)
    (stampValue : commitStamp → ℤ)
    (allowedTimestamps : timestampSet)
    (emptyMaxChoice : ℤ)
    (maxCommittedTimestamp : logSeq → ℤ)
    (timestamps_empty : ∀ (x : ℤ), ¬TLA.FinSet.mem (κ := timestampSet) x TLA.FinSet.empty = Bool.true)
    (timestamps_insert : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) = Bool.true
      ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (timestamps_remove : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) = Bool.true
      ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
    (stamps_empty : ∀ (x : commitStamp), ¬TLA.FinSet.mem (κ := stampSet) x TLA.FinSet.empty = Bool.true)
    (stamps_insert : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) =
      Bool.true ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (stamps_remove : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) =
      Bool.true ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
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
    (stamp_cases : ∀ (c : commitStamp), c = noCommitStamp ∨ ∃ n, timestamped n = c)
    (stamp_disjoint : ∀ (n : ℤ), timestamped n ≠ noCommitStamp)
    (stamp_reads : ∀ (n : ℤ), stampValue (timestamped n) = n)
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
    (log : shard → logSeq)
    (snapActive : shard → txid → Bool)
    (snapAborted : shard → txid → Bool)
    (snapPrepared : shard → txid → Bool)
    (snapTs : shard → txid → ℤ)
    (snapValues : shard → txid → snapshotMap)
    (hguard0 : shardTxns p0 p1 = Bool.true)
    (hguard1 : ¬shardPreparedTxns p0 p1 = Bool.true)
    (hguard2 : ¬shardTxnReqs p0 p1 = TLA.TSeq.empty)
    (hguard6 : snapActive p0 p1 = Bool.true)
    (hguard7 : snapActive p0 p1 = Bool.true → ¬snapPrepared p0 p1 = Bool.true)
    (hguard8 : ¬snapAborted p0 p1 = Bool.true)
    (hguard3 : reqOp (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = MongoDBData.ReqOp.write)
    (hguard4 : ¬isCoordEntry (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = Bool.true)
    (hguard5 : reqKey (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = p2)
    (router_ts_allowed : ∀ (R : router) (T : txid), rTxnReadTs R T ≠ noCommitStamp → TLA.FinSet.mem
      (stampValue (rTxnReadTs R T)) allowedTimestamps = Bool.true)
    (req_ts_allowed : ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I → I ≤ TLA.TSeq.len (shardTxnReqs S T) →
      ¬isCoordEntry (TLA.TSeq.nth (shardTxnReqs S T) I) = Bool.true → TLA.FinSet.mem (reqReadTs (TLA.TSeq.nth
      (shardTxnReqs S T) I)) allowedTimestamps = Bool.true)
    (active_ts_allowed : ∀ (S : shard) (T : txid), snapActive S T = Bool.true → TLA.FinSet.mem (snapTs S T)
      allowedTimestamps = Bool.true)
    (participants_update_ops : ∀ (p : participantSeq) (s : shard) (o : MongoDBData.ReqOp) (i : ℤ), 1 ≤ i → i ≤ participantsLen p → participantOps (updateParticipants p s o) i = if participantShard p i = s then (participantOps p i).insert o else participantOps p i)
    (snapshot_put_value : ∀ (m : snapshotMap) (k j : key) (v : versionValue), snapshotAt (snapshotPut m k v) j = if j = k then v else snapshotAt m j)
    (hcond0 : ¬∃ tOther, tOther ≠ p1 ∧ (snapActive p0 p1 = Bool.true ∧ snapActive p0 tOther = Bool.true ∧
      snapshotHasWrite (snapValues p0 tOther) p2 = Bool.true ∨ ∃ i, 1 ≤ i ∧ i ≤ TLA.TSeq.len (log p0) ∧
      logKind (TLA.TSeq.nth (log p0) i) ≠ MongoDBData.LogKind.prepare ∧ logTs (TLA.TSeq.nth (log p0) i) >
      snapTs p0 p1 ∧ TLA.FinMap.has p2 (logData (TLA.TSeq.nth (log p0) i)) = Bool.true))
    (enum_ne_0 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.write)
    (enum_ne_1 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.coordCommit)
    (enum_ne_2 : MongoDBData.ReqOp.write ≠ MongoDBData.ReqOp.coordCommit)
    (enum_cases_3 : reqOp (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = MongoDBData.ReqOp.read ∨ reqOp (TLA.TSeq.nth
      (shardTxnReqs p0 p1) 1) = MongoDBData.ReqOp.write ∨ reqOp (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) =
      MongoDBData.ReqOp.coordCommit)
    (enum_ne_4 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commit)
    (enum_ne_5 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commitDurable)
    (enum_ne_6 : MongoDBData.LogKind.commit ≠ MongoDBData.LogKind.commitDurable) :
    ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I → I ≤ TLA.TSeq.len (if p0 = S ∧ p1 = T then TLA.TSeq.tail
      (shardTxnReqs p0 p1) else shardTxnReqs S T) → ¬isCoordEntry (TLA.TSeq.nth (if p0 = S ∧ p1 = T then
      TLA.TSeq.tail (shardTxnReqs p0 p1) else shardTxnReqs S T) I) = Bool.true → TLA.FinSet.mem (reqReadTs
      (TLA.TSeq.nth (if p0 = S ∧ p1 = T then TLA.TSeq.tail (shardTxnReqs p0 p1) else shardTxnReqs S T) I))
      allowedTimestamps = Bool.true := by
  intro S T I h1 h2 h3
  have hpos : 0 < TLA.TSeq.len (shardTxnReqs p0 p1) := by
    by_contra hn
    have h0 : TLA.TSeq.len (shardTxnReqs p0 p1) = 0 := by
      have := requests_length_nonneg (shardTxnReqs p0 p1)
      omega
    apply hguard2
    apply requests_extensional
    · rw [h0, requests_empty_length]
    · intro i hi1 hi2
      omega
  by_cases h : p0 = S ∧ p1 = T
  · rw [if_pos h] at h2 h3 ⊢
    rw [requests_tail_length _ hpos] at h2
    rw [requests_tail_entry _ _ h1 (by omega)] at h3 ⊢
    obtain ⟨rfl, rfl⟩ := h
    exact req_ts_allowed p0 p1 (I + 1) (by omega) (by omega) h3
  · rw [if_neg h] at h2 h3 ⊢
    exact req_ts_allowed S T I h1 h2 h3

@[chain_leaf]
theorem RouterTxnCoordinateCommit.path0.req_ts_allowed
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
    (p0 : router)
    (p1 : shard)
    (p2 : txid)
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
    (timestamped : ℤ → commitStamp)
    (stampValue : commitStamp → ℤ)
    (allowedTimestamps : timestampSet)
    (emptyMaxChoice : ℤ)
    (maxCommittedTimestamp : logSeq → ℤ)
    (timestamps_empty : ∀ (x : ℤ), ¬TLA.FinSet.mem (κ := timestampSet) x TLA.FinSet.empty = Bool.true)
    (timestamps_insert : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) = Bool.true
      ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (timestamps_remove : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) = Bool.true
      ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
    (stamps_empty : ∀ (x : commitStamp), ¬TLA.FinSet.mem (κ := stampSet) x TLA.FinSet.empty = Bool.true)
    (stamps_insert : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) =
      Bool.true ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (stamps_remove : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) =
      Bool.true ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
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
    (stamp_cases : ∀ (c : commitStamp), c = noCommitStamp ∨ ∃ n, timestamped n = c)
    (stamp_disjoint : ∀ (n : ℤ), timestamped n ≠ noCommitStamp)
    (stamp_reads : ∀ (n : ℤ), stampValue (timestamped n) = n)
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
    (rInCommit : router → txid → Bool)
    (rParticipants : router → txid → participantSeq)
    (shardTxnReqs : shard → txid → requestSeq)
    (aborted : shard → txid → Bool)
    (snapActive : shard → txid → Bool)
    (snapTs : shard → txid → ℤ)
    (hguard1 : shardTxnReqs p1 p2 = TLA.TSeq.empty)
    (hguard3 : ¬rInCommit p0 p2 = Bool.true)
    (hguard4 : ∀ (x : shard), ¬aborted x p2 = Bool.true)
    (hguard2 : participantsLen (rParticipants p0 p2) > 1)
    (hguard5 : participantShard (rParticipants p0 p2) 1 = p1)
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
    (enum_ne_5 : MongoDBData.LogKind.commit ≠ MongoDBData.LogKind.commitDurable) :
    ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I → I ≤ TLA.TSeq.len (if p1 = S ∧ p2 = T then TLA.TSeq.append
      (shardTxnReqs p1 p2) (makeCoordRequest p1 (participantShards (rParticipants p0 p2))) else shardTxnReqs S
      T) → ¬isCoordEntry (TLA.TSeq.nth (if p1 = S ∧ p2 = T then TLA.TSeq.append (shardTxnReqs p1 p2)
      (makeCoordRequest p1 (participantShards (rParticipants p0 p2))) else shardTxnReqs S T) I) = Bool.true →
      TLA.FinSet.mem (reqReadTs (TLA.TSeq.nth (if p1 = S ∧ p2 = T then TLA.TSeq.append (shardTxnReqs p1 p2)
      (makeCoordRequest p1 (participantShards (rParticipants p0 p2))) else shardTxnReqs S T) I))
      allowedTimestamps = Bool.true := by
  intro S T I h1 h2 h3
  by_cases h : p1 = S ∧ p2 = T
  · exfalso
    rw [if_pos h] at h2 h3
    rw [requests_append_length, hguard1, requests_empty_length] at h2
    have hI : I = TLA.TSeq.len (shardTxnReqs p1 p2) + 1 := by rw [hguard1, requests_empty_length]; omega
    rw [hI, requests_append_last] at h3
    exact h3 (coord_request_fields _ _).1
  · rw [if_neg h] at h2 h3 ⊢
    exact req_ts_allowed S T I h1 h2 h3

@[chain_leaf]
theorem RouterTxnOp.path0.req_ts_allowed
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
    (p0 : router)
    (p1 : shard)
    (p2 : txid)
    (p3 : key)
    (p4 : MongoDBData.ReqOp)
    (hguard0 : p4 = MongoDBData.ReqOp.read ∨ p4 = MongoDBData.ReqOp.write)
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
    (timestamped : ℤ → commitStamp)
    (stampValue : commitStamp → ℤ)
    (allowedTimestamps : timestampSet)
    (emptyMaxChoice : ℤ)
    (maxCommittedTimestamp : logSeq → ℤ)
    (timestamps_empty : ∀ (x : ℤ), ¬TLA.FinSet.mem (κ := timestampSet) x TLA.FinSet.empty = Bool.true)
    (timestamps_insert : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) = Bool.true
      ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (timestamps_remove : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) = Bool.true
      ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
    (stamps_empty : ∀ (x : commitStamp), ¬TLA.FinSet.mem (κ := stampSet) x TLA.FinSet.empty = Bool.true)
    (stamps_insert : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) =
      Bool.true ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (stamps_remove : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) =
      Bool.true ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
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
    (stamp_cases : ∀ (c : commitStamp), c = noCommitStamp ∨ ∃ n, timestamped n = c)
    (stamp_disjoint : ∀ (n : ℤ), timestamped n ≠ noCommitStamp)
    (stamp_reads : ∀ (n : ℤ), stampValue (timestamped n) = n)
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
    (rtxn : router → txid → ℤ)
    (rTxnReadTs : router → txid → commitStamp)
    (rInCommit : router → txid → Bool)
    (rParticipants : router → txid → participantSeq)
    (rCatalog : router → key → shard)
    (shardTxnReqs : shard → txid → requestSeq)
    (aborted : shard → txid → Bool)
    (snapActive : shard → txid → Bool)
    (snapTs : shard → txid → ℤ)
    (hguard1 : ∀ (x : shard), ¬aborted x p2 = Bool.true)
    (hguard2 : rInCommit p0 p2 = Bool.false)
    (hguard4 : rCatalog p0 p3 = p1)
    (hguard5 : shardTxnReqs p1 p2 = TLA.TSeq.empty)
    (hguard3 : ¬rTxnReadTs p0 p2 = noCommitStamp)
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
    (enum_cases_3 : p4 = MongoDBData.ReqOp.read ∨ p4 = MongoDBData.ReqOp.write ∨ p4 =
      MongoDBData.ReqOp.coordCommit)
    (enum_ne_4 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commit)
    (enum_ne_5 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commitDurable)
    (enum_ne_6 : MongoDBData.LogKind.commit ≠ MongoDBData.LogKind.commitDurable) :
    ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I → I ≤ TLA.TSeq.len (if p1 = S ∧ p2 = T then TLA.TSeq.append
      (shardTxnReqs p1 p2) (makeRequest p3 p4 p1 (@ite Bool (rtxn p0 p2 = 0) (Classical.propDecidable _)
      Bool.true Bool.false) (@ite Bool (hasParticipant (rParticipants p0 p2) p1 = Bool.true)
      (Classical.propDecidable _) Bool.false Bool.true) (stampValue (rTxnReadTs p0 p2))) else shardTxnReqs S
      T) → ¬isCoordEntry (TLA.TSeq.nth (if p1 = S ∧ p2 = T then TLA.TSeq.append (shardTxnReqs p1 p2)
      (makeRequest p3 p4 p1 (@ite Bool (rtxn p0 p2 = 0) (Classical.propDecidable _) Bool.true Bool.false)
      (@ite Bool (hasParticipant (rParticipants p0 p2) p1 = Bool.true) (Classical.propDecidable _) Bool.false
      Bool.true) (stampValue (rTxnReadTs p0 p2))) else shardTxnReqs S T) I) = Bool.true → TLA.FinSet.mem
      (reqReadTs (TLA.TSeq.nth (if p1 = S ∧ p2 = T then TLA.TSeq.append (shardTxnReqs p1 p2) (makeRequest p3
      p4 p1 (@ite Bool (rtxn p0 p2 = 0) (Classical.propDecidable _) Bool.true Bool.false) (@ite Bool
      (hasParticipant (rParticipants p0 p2) p1 = Bool.true) (Classical.propDecidable _) Bool.false Bool.true)
      (stampValue (rTxnReadTs p0 p2))) else shardTxnReqs S T) I)) allowedTimestamps = Bool.true := by
  intro S T I h1 h2 h3
  by_cases h : p1 = S ∧ p2 = T
  · rw [if_pos h] at h2 h3 ⊢
    rw [requests_append_length, hguard5, requests_empty_length] at h2
    have hI : I = TLA.TSeq.len (shardTxnReqs p1 p2) + 1 := by rw [hguard5, requests_empty_length]; omega
    rw [hI, requests_append_last, (request_fields _ _ _ _ _ _).2.2.2.2.2.2]
    exact router_ts_allowed p0 p2 hguard3
  · rw [if_neg h] at h2 h3 ⊢
    exact req_ts_allowed S T I h1 h2 h3

@[chain_leaf (by
  chain_prepare keep [requests_length_nonneg, requests_empty_length])]
theorem ShardTxnStart.path0.active_ts_allowed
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
    (p0 : shard)
    (p1 : txid)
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
    (readSnapshot : logSeq → ℤ → snapshotMap)
    (snapshotAt : snapshotMap → key → versionValue)
    (snapshotHasWrite : snapshotMap → key → Bool)
    (logReadPrefix : logSeq → key → ℤ → ℤ → versionValue)
    (noCommitStamp : commitStamp)
    (timestamped : ℤ → commitStamp)
    (stampValue : commitStamp → ℤ)
    (allowedTimestamps : timestampSet)
    (emptyMaxChoice : ℤ)
    (maxCommittedTimestamp : logSeq → ℤ)
    (timestamps_empty : ∀ (x : ℤ), ¬TLA.FinSet.mem (κ := timestampSet) x TLA.FinSet.empty = Bool.true)
    (timestamps_insert : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) = Bool.true
      ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (timestamps_remove : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) = Bool.true
      ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
    (stamps_empty : ∀ (x : commitStamp), ¬TLA.FinSet.mem (κ := stampSet) x TLA.FinSet.empty = Bool.true)
    (stamps_insert : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) =
      Bool.true ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (stamps_remove : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) =
      Bool.true ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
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
    (shards_extensional : ∀ (s t : shardSeq), TLA.TSeq.len s = TLA.TSeq.len t → (∀ (i : ℤ), 1 ≤ i → i ≤
      TLA.TSeq.len s → TLA.TSeq.nth s i = TLA.TSeq.nth t i) → s = t)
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
    (requests_append_before : ∀ (s : requestSeq) (x : request) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s →
      TLA.TSeq.nth (TLA.TSeq.append s x) i = TLA.TSeq.nth s i)
    (requests_append_last : ∀ (s : requestSeq) (x : request), TLA.TSeq.nth (TLA.TSeq.append s x) (TLA.TSeq.len
      s + 1) = x)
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
    (log_extensional : ∀ (s t : logSeq), TLA.TSeq.len s = TLA.TSeq.len t → (∀ (i : ℤ), 1 ≤ i → i ≤
      TLA.TSeq.len s → TLA.TSeq.nth s i = TLA.TSeq.nth t i) → s = t)
    (log_append_before : ∀ (s : logSeq) (x : logEntry) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth
      (TLA.TSeq.append s x) i = TLA.TSeq.nth s i)
    (log_append_last : ∀ (s : logSeq) (x : logEntry), TLA.TSeq.nth (TLA.TSeq.append s x) (TLA.TSeq.len s + 1)
      = x)
    (snapshot_read : ∀ (l : logSeq) (ts : ℤ) (k : key), ¬snapshotHasWrite (readSnapshot l ts) k = Bool.true ∧
      snapshotAt (readSnapshot l ts) k = logReadPrefix l k ts (TLA.TSeq.len l))
    (log_read_zero : ∀ (l : logSeq) (k : key) (ts : ℤ), logReadPrefix l k ts 0 = noVersion)
    (log_read_hit : ∀ (l : logSeq) (k : key) (ts i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len l → logKind (TLA.TSeq.nth l
      i) ≠ MongoDBData.LogKind.prepare ∧ TLA.FinMap.has k (logData (TLA.TSeq.nth l i)) = Bool.true ∧ logTs
      (TLA.TSeq.nth l i) ≤ ts → logReadPrefix l k ts i = TLA.FinMap.lookup (logData (TLA.TSeq.nth l i)) k)
    (log_read_miss : ∀ (l : logSeq) (k : key) (ts i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len l → ¬(logKind (TLA.TSeq.nth
      l i) ≠ MongoDBData.LogKind.prepare ∧ TLA.FinMap.has k (logData (TLA.TSeq.nth l i)) = Bool.true ∧ logTs
      (TLA.TSeq.nth l i) ≤ ts) → logReadPrefix l k ts i = logReadPrefix l k ts (i - 1))
    (timestamps_natural : ∀ (ts : ℤ), TLA.FinSet.mem ts allowedTimestamps = Bool.true → 0 ≤ ts)
    (op_extensional : ∀ (s t : opSeq), TLA.TSeq.len s = TLA.TSeq.len t → (∀ (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len
      s → TLA.TSeq.nth s i = TLA.TSeq.nth t i) → s = t)
    (op_append_before : ∀ (s : opSeq) (x : operation) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth
      (TLA.TSeq.append s x) i = TLA.TSeq.nth s i)
    (op_append_last : ∀ (s : opSeq) (x : operation), TLA.TSeq.nth (TLA.TSeq.append s x) (TLA.TSeq.len s + 1) =
      x)
    (op_concat_left : ∀ (s t : opSeq) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth (TLA.TSeq.concat s t)
      i = TLA.TSeq.nth s i)
    (op_concat_right : ∀ (s t : opSeq) (i : ℤ), TLA.TSeq.len s < i → i ≤ TLA.TSeq.len s + TLA.TSeq.len t →
      TLA.TSeq.nth (TLA.TSeq.concat s t) i = TLA.TSeq.nth t (i - TLA.TSeq.len s))
    (stamp_cases : ∀ (c : commitStamp), c = noCommitStamp ∨ ∃ n, timestamped n = c)
    (stamp_disjoint : ∀ (n : ℤ), timestamped n ≠ noCommitStamp)
    (stamp_reads : ∀ (n : ℤ), stampValue (timestamped n) = n)
    (order_extensional : ∀ (s t : txnOrder), TLA.TSeq.len s = TLA.TSeq.len t → (∀ (i : ℤ), 1 ≤ i → i ≤
      TLA.TSeq.len s → TLA.TSeq.nth s i = TLA.TSeq.nth t i) → s = t)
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
    (log : shard → logSeq)
    (snapActive : shard → txid → Bool)
    (snapCommitted : shard → txid → Bool)
    (snapAborted : shard → txid → Bool)
    (snapTs : shard → txid → ℤ)
    (hguard0 : ¬shardTxnReqs p0 p1 = TLA.TSeq.empty)
    (hguard3 : ¬shardTxns p0 p1 = Bool.true)
    (hguard4 : ¬snapActive p0 p1 = Bool.true)
    (hguard5 : ¬snapCommitted p0 p1 = Bool.true)
    (hguard6 : ¬snapAborted p0 p1 = Bool.true)
    (hguard1 : reqOp (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = MongoDBData.ReqOp.read ∨ reqOp (TLA.TSeq.nth
      (shardTxnReqs p0 p1) 1) = MongoDBData.ReqOp.write)
    (hguard2 : reqStart (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = Bool.true)
    (hguard7 : ∀ (x : ℤ), 1 ≤ x → x ≤ TLA.TSeq.len (log p0) → ¬logTxn (TLA.TSeq.nth (log p0) x) = p1)
    (router_ts_allowed : ∀ (R : router) (T : txid), rTxnReadTs R T ≠ noCommitStamp → TLA.FinSet.mem
      (stampValue (rTxnReadTs R T)) allowedTimestamps = Bool.true)
    (req_ts_allowed : ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I → I ≤ TLA.TSeq.len (shardTxnReqs S T) →
      ¬isCoordEntry (TLA.TSeq.nth (shardTxnReqs S T) I) = Bool.true → TLA.FinSet.mem (reqReadTs (TLA.TSeq.nth
      (shardTxnReqs S T) I)) allowedTimestamps = Bool.true)
    (active_ts_allowed : ∀ (S : shard) (T : txid), snapActive S T = Bool.true → TLA.FinSet.mem (snapTs S T)
      allowedTimestamps = Bool.true)
    (participants_update_ops : ∀ (p : participantSeq) (s : shard) (o : MongoDBData.ReqOp) (i : ℤ), 1 ≤ i → i ≤ participantsLen p → participantOps (updateParticipants p s o) i = if participantShard p i = s then (participantOps p i).insert o else participantOps p i)
    (hcond0 : ∃ t, if p1 = t then False else snapCommitted p0 t = Bool.true)
    (enum_ne_0 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.write)
    (enum_ne_1 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.coordCommit)
    (enum_ne_2 : MongoDBData.ReqOp.write ≠ MongoDBData.ReqOp.coordCommit)
    (enum_cases_3 : reqOp (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = MongoDBData.ReqOp.read ∨ reqOp (TLA.TSeq.nth
      (shardTxnReqs p0 p1) 1) = MongoDBData.ReqOp.write ∨ reqOp (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) =
      MongoDBData.ReqOp.coordCommit)
    (enum_ne_4 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commit)
    (enum_ne_5 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commitDurable)
    (enum_ne_6 : MongoDBData.LogKind.commit ≠ MongoDBData.LogKind.commitDurable) :
    ∀ (S : shard) (T : txid), p0 = S ∧ p1 = T ∨ snapActive S T = Bool.true → TLA.FinSet.mem (if p0 = S ∧ p1 =
      T then reqReadTs (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) else snapTs S T) allowedTimestamps = Bool.true := by
  have key1 : ∀ s : requestSeq, ¬ s = TLA.TSeq.empty → 0 < TLA.TSeq.len s := by
    intro s hs
    by_contra hn
    have h0 : TLA.TSeq.len s = 0 := by
      have := requests_length_nonneg s
      omega
    apply hs
    apply requests_extensional
    · rw [h0, requests_empty_length]
    · intro i hi1 hi2
      omega
  have key2 : ∀ e : request, isCoordEntry e = true → reqOp e = MongoDBData.ReqOp.coordCommit := by
    intro e hc
    have e1 := (request_eta e).2 hc
    have hco := (coord_request_fields (reqShard e) (reqParticipants e)).2.1
    rw [e1] at hco
    exact hco
  intro S T hST
  by_cases h : p0 = S ∧ p1 = T
  · rw [if_pos h]
    have hnc : ¬isCoordEntry (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = true := by
      intro hc
      have hco := key2 _ hc
      rcases hguard1 with h' | h' <;> rw [h'] at hco <;> cases hco
    exact req_ts_allowed p0 p1 1 (le_refl _) (key1 _ hguard0) hnc
  · rw [if_neg h]
    rcases hST with hh | hh
    · exact absurd hh h
    · exact active_ts_allowed S T hh

@[chain_leaf (by
  chain_prepare keep [requests_length_nonneg, requests_empty_length])]
theorem ShardTxnStart.path1.active_ts_allowed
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
    (p0 : shard)
    (p1 : txid)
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
    (readSnapshot : logSeq → ℤ → snapshotMap)
    (snapshotAt : snapshotMap → key → versionValue)
    (snapshotHasWrite : snapshotMap → key → Bool)
    (logReadPrefix : logSeq → key → ℤ → ℤ → versionValue)
    (noCommitStamp : commitStamp)
    (timestamped : ℤ → commitStamp)
    (stampValue : commitStamp → ℤ)
    (allowedTimestamps : timestampSet)
    (emptyMaxChoice : ℤ)
    (maxCommittedTimestamp : logSeq → ℤ)
    (timestamps_empty : ∀ (x : ℤ), ¬TLA.FinSet.mem (κ := timestampSet) x TLA.FinSet.empty = Bool.true)
    (timestamps_insert : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) = Bool.true
      ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (timestamps_remove : ∀ (x y : ℤ) (s : timestampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) = Bool.true
      ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
    (stamps_empty : ∀ (x : commitStamp), ¬TLA.FinSet.mem (κ := stampSet) x TLA.FinSet.empty = Bool.true)
    (stamps_insert : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.insert y s) =
      Bool.true ↔ x = y ∨ TLA.FinSet.mem x s = Bool.true)
    (stamps_remove : ∀ (x y : commitStamp) (s : stampSet), TLA.FinSet.mem x (TLA.FinSet.remove y s) =
      Bool.true ↔ x ≠ y ∧ TLA.FinSet.mem x s = Bool.true)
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
    (shards_extensional : ∀ (s t : shardSeq), TLA.TSeq.len s = TLA.TSeq.len t → (∀ (i : ℤ), 1 ≤ i → i ≤
      TLA.TSeq.len s → TLA.TSeq.nth s i = TLA.TSeq.nth t i) → s = t)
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
    (requests_append_before : ∀ (s : requestSeq) (x : request) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s →
      TLA.TSeq.nth (TLA.TSeq.append s x) i = TLA.TSeq.nth s i)
    (requests_append_last : ∀ (s : requestSeq) (x : request), TLA.TSeq.nth (TLA.TSeq.append s x) (TLA.TSeq.len
      s + 1) = x)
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
    (log_extensional : ∀ (s t : logSeq), TLA.TSeq.len s = TLA.TSeq.len t → (∀ (i : ℤ), 1 ≤ i → i ≤
      TLA.TSeq.len s → TLA.TSeq.nth s i = TLA.TSeq.nth t i) → s = t)
    (log_append_before : ∀ (s : logSeq) (x : logEntry) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth
      (TLA.TSeq.append s x) i = TLA.TSeq.nth s i)
    (log_append_last : ∀ (s : logSeq) (x : logEntry), TLA.TSeq.nth (TLA.TSeq.append s x) (TLA.TSeq.len s + 1)
      = x)
    (snapshot_read : ∀ (l : logSeq) (ts : ℤ) (k : key), ¬snapshotHasWrite (readSnapshot l ts) k = Bool.true ∧
      snapshotAt (readSnapshot l ts) k = logReadPrefix l k ts (TLA.TSeq.len l))
    (log_read_zero : ∀ (l : logSeq) (k : key) (ts : ℤ), logReadPrefix l k ts 0 = noVersion)
    (log_read_hit : ∀ (l : logSeq) (k : key) (ts i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len l → logKind (TLA.TSeq.nth l
      i) ≠ MongoDBData.LogKind.prepare ∧ TLA.FinMap.has k (logData (TLA.TSeq.nth l i)) = Bool.true ∧ logTs
      (TLA.TSeq.nth l i) ≤ ts → logReadPrefix l k ts i = TLA.FinMap.lookup (logData (TLA.TSeq.nth l i)) k)
    (log_read_miss : ∀ (l : logSeq) (k : key) (ts i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len l → ¬(logKind (TLA.TSeq.nth
      l i) ≠ MongoDBData.LogKind.prepare ∧ TLA.FinMap.has k (logData (TLA.TSeq.nth l i)) = Bool.true ∧ logTs
      (TLA.TSeq.nth l i) ≤ ts) → logReadPrefix l k ts i = logReadPrefix l k ts (i - 1))
    (timestamps_natural : ∀ (ts : ℤ), TLA.FinSet.mem ts allowedTimestamps = Bool.true → 0 ≤ ts)
    (op_extensional : ∀ (s t : opSeq), TLA.TSeq.len s = TLA.TSeq.len t → (∀ (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len
      s → TLA.TSeq.nth s i = TLA.TSeq.nth t i) → s = t)
    (op_append_before : ∀ (s : opSeq) (x : operation) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth
      (TLA.TSeq.append s x) i = TLA.TSeq.nth s i)
    (op_append_last : ∀ (s : opSeq) (x : operation), TLA.TSeq.nth (TLA.TSeq.append s x) (TLA.TSeq.len s + 1) =
      x)
    (op_concat_left : ∀ (s t : opSeq) (i : ℤ), 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth (TLA.TSeq.concat s t)
      i = TLA.TSeq.nth s i)
    (op_concat_right : ∀ (s t : opSeq) (i : ℤ), TLA.TSeq.len s < i → i ≤ TLA.TSeq.len s + TLA.TSeq.len t →
      TLA.TSeq.nth (TLA.TSeq.concat s t) i = TLA.TSeq.nth t (i - TLA.TSeq.len s))
    (stamp_cases : ∀ (c : commitStamp), c = noCommitStamp ∨ ∃ n, timestamped n = c)
    (stamp_disjoint : ∀ (n : ℤ), timestamped n ≠ noCommitStamp)
    (stamp_reads : ∀ (n : ℤ), stampValue (timestamped n) = n)
    (order_extensional : ∀ (s t : txnOrder), TLA.TSeq.len s = TLA.TSeq.len t → (∀ (i : ℤ), 1 ≤ i → i ≤
      TLA.TSeq.len s → TLA.TSeq.nth s i = TLA.TSeq.nth t i) → s = t)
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
    (log : shard → logSeq)
    (snapActive : shard → txid → Bool)
    (snapCommitted : shard → txid → Bool)
    (snapAborted : shard → txid → Bool)
    (snapTs : shard → txid → ℤ)
    (hguard0 : ¬shardTxnReqs p0 p1 = TLA.TSeq.empty)
    (hguard3 : ¬shardTxns p0 p1 = Bool.true)
    (hguard4 : ¬snapActive p0 p1 = Bool.true)
    (hguard5 : ¬snapCommitted p0 p1 = Bool.true)
    (hguard6 : ¬snapAborted p0 p1 = Bool.true)
    (hguard1 : reqOp (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = MongoDBData.ReqOp.read ∨ reqOp (TLA.TSeq.nth
      (shardTxnReqs p0 p1) 1) = MongoDBData.ReqOp.write)
    (hguard2 : reqStart (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = Bool.true)
    (hguard7 : ∀ (x : ℤ), 1 ≤ x → x ≤ TLA.TSeq.len (log p0) → ¬logTxn (TLA.TSeq.nth (log p0) x) = p1)
    (router_ts_allowed : ∀ (R : router) (T : txid), rTxnReadTs R T ≠ noCommitStamp → TLA.FinSet.mem
      (stampValue (rTxnReadTs R T)) allowedTimestamps = Bool.true)
    (req_ts_allowed : ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I → I ≤ TLA.TSeq.len (shardTxnReqs S T) →
      ¬isCoordEntry (TLA.TSeq.nth (shardTxnReqs S T) I) = Bool.true → TLA.FinSet.mem (reqReadTs (TLA.TSeq.nth
      (shardTxnReqs S T) I)) allowedTimestamps = Bool.true)
    (active_ts_allowed : ∀ (S : shard) (T : txid), snapActive S T = Bool.true → TLA.FinSet.mem (snapTs S T)
      allowedTimestamps = Bool.true)
    (participants_update_ops : ∀ (p : participantSeq) (s : shard) (o : MongoDBData.ReqOp) (i : ℤ), 1 ≤ i → i ≤ participantsLen p → participantOps (updateParticipants p s o) i = if participantShard p i = s then (participantOps p i).insert o else participantOps p i)
    (hcond0 : ¬∃ t, if p1 = t then False else snapCommitted p0 t = Bool.true)
    (enum_ne_0 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.write)
    (enum_ne_1 : MongoDBData.ReqOp.read ≠ MongoDBData.ReqOp.coordCommit)
    (enum_ne_2 : MongoDBData.ReqOp.write ≠ MongoDBData.ReqOp.coordCommit)
    (enum_cases_3 : reqOp (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = MongoDBData.ReqOp.read ∨ reqOp (TLA.TSeq.nth
      (shardTxnReqs p0 p1) 1) = MongoDBData.ReqOp.write ∨ reqOp (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) =
      MongoDBData.ReqOp.coordCommit)
    (enum_ne_4 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commit)
    (enum_ne_5 : MongoDBData.LogKind.prepare ≠ MongoDBData.LogKind.commitDurable)
    (enum_ne_6 : MongoDBData.LogKind.commit ≠ MongoDBData.LogKind.commitDurable) :
    ∀ (S : shard) (T : txid), p0 = S ∧ p1 = T ∨ snapActive S T = Bool.true → TLA.FinSet.mem (if p0 = S ∧ p1 =
      T then reqReadTs (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) else snapTs S T) allowedTimestamps = Bool.true := by
  have key1 : ∀ s : requestSeq, ¬ s = TLA.TSeq.empty → 0 < TLA.TSeq.len s := by
    intro s hs
    by_contra hn
    have h0 : TLA.TSeq.len s = 0 := by
      have := requests_length_nonneg s
      omega
    apply hs
    apply requests_extensional
    · rw [h0, requests_empty_length]
    · intro i hi1 hi2
      omega
  have key2 : ∀ e : request, isCoordEntry e = true → reqOp e = MongoDBData.ReqOp.coordCommit := by
    intro e hc
    have e1 := (request_eta e).2 hc
    have hco := (coord_request_fields (reqShard e) (reqParticipants e)).2.1
    rw [e1] at hco
    exact hco
  intro S T hST
  by_cases h : p0 = S ∧ p1 = T
  · rw [if_pos h]
    have hnc : ¬isCoordEntry (TLA.TSeq.nth (shardTxnReqs p0 p1) 1) = true := by
      intro hc
      have hco := key2 _ hc
      rcases hguard1 with h' | h' <;> rw [h'] at hco <;> cases hco
    exact req_ts_allowed p0 p1 1 (le_refl _) (key1 _ hguard0) hnc
  · rw [if_neg h]
    rcases hST with hh | hh
    · exact absurd hh h
    · exact active_ts_allowed S T hh
end MongoDB_v2_coupling_TsAllowed
open MongoDB_v2_coupling_TsAllowed

set_option chain.relativeProofNames true in
#check_chain_invariant TsAllowed : MongoDB_v2 [router_ts_allowed, req_ts_allowed, active_ts_allowed]

end
