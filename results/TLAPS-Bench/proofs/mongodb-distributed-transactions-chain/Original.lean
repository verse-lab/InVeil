import VeilRefinement.Frontend
import VeilRefinement.TLA.FinMap
import VeilRefinement.TLA.FinSetMembers
import VeilRefinement.TLA

/-! Finite-function and integer translation of MongoDB MultiShardTxnSnapshot. Sequences and partial maps
have extensional first-order interfaces. -/
namespace MongoDBData

@[veil_decl] inductive OpKind where
  | read
  | write

@[veil_decl] inductive ReqOp where
  | read
  | write
  | coordCommit
deriving instance Veil.Enumeration for ReqOp

@[veil_decl] structure OpSet where
  hasRead : Bool
  hasWrite : Bool
  hasCoordCommit : Bool

def OpSet.singleton : ReqOp → OpSet
  | .read => ⟨true, false, false⟩
  | .write => ⟨false, true, false⟩
  | .coordCommit => ⟨false, false, true⟩

def OpSet.insert (s : OpSet) : ReqOp → OpSet
  | .read => { s with hasRead := true }
  | .write => { s with hasWrite := true }
  | .coordCommit => { s with hasCoordCommit := true }

@[veil_decl] inductive LogKind where
  | prepare
  | commit
  | commitDurable

/-- Max on a finite set of timestamps, with the source's fixed empty choice. -/
def IsTimestampMaximum (p : Int → Prop) (fallback m : Int) : Prop :=
  (p m ∧ ∀ x, p x → x ≤ m) ∨
    ((¬ ∃ x, p x ∧ ∀ y, p y → y ≤ x) ∧ m = fallback)

end MongoDBData

veil module MongoDB_v0

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000

open MongoDBData

attribute [local smtSimp] IsTimestampMaximum

type key
type txid
type router
type shard

type operation
type opSeq
type commitStamp
type txnOrder
type versionValue
type participantSeq
type shardSeq
type request
type requestSeq
type logEntry
type logSeq
type writeMap
type snapshotMap
type timestampSet
type stampSet
instantiate timestamps : TLA.FinSet Int timestampSet
instantiate stamps : TLA.FinSet commitStamp stampSet
instantiate timestampMembers : TLA.FinSetMembers Int timestampSet
instantiate stampMembers : TLA.FinSetMembers commitStamp stampSet
instantiate writes : TLA.FinMap key versionValue writeMap

immutable individual noVersion : versionValue
immutable function txnVersion : txid → versionValue

immutable individual participantsEmpty : participantSeq
immutable function participantsLen : participantSeq → Int
immutable function participantShard : participantSeq → Int → shard
immutable function participantOps : participantSeq → Int → OpSet
immutable relation hasParticipant : participantSeq → shard → Bool
immutable function updateParticipants : participantSeq → shard → ReqOp → participantSeq
immutable function participantShards : participantSeq → shardSeq

/-! The shard, request, log, operation and transaction-order sequences are TLA+
sequences, `TLA.TSeq` (`VeilRefinement/TLA/Sequences.lean`): 1-based, reads
outside a sequence's domain unspecified. Hand proofs see each as a `List`
(`prove_on_instantiation` below); SMT sees the sorts and the sequence assumptions below. -/
instantiate sq : TLA.TSeq shard shardSeq
open TLA
immutable relation hasShard : shardSeq → shard → Bool

immutable function makeRequest : key → ReqOp → shard → Bool → Bool → Int → request
immutable function makeCoordRequest : shard → shardSeq → request
immutable relation isCoordEntry : request → Bool
immutable function reqKey : request → key
immutable function reqOp : request → ReqOp
immutable function reqShard : request → shard
immutable relation reqCoord : request → Bool
immutable relation reqStart : request → Bool
immutable function reqReadTs : request → Int
-- A normal request has no participants field. Its read is fixed by the
-- complete request and otherwise unconstrained.
immutable function reqParticipants : request → shardSeq

instantiate rq : TLA.TSeq request requestSeq

immutable function makePrepare : Int → txid → logEntry
immutable function makeCommit : writeMap → Int → txid → logEntry
immutable function makeDurableCommit : writeMap → Int → txid → Int → logEntry
immutable function logKind : logEntry → LogKind
immutable function logTs : logEntry → Int
immutable function logTxn : logEntry → txid
immutable function logData : logEntry → writeMap
immutable function logDurableTs : logEntry → Int

instantiate lq : TLA.TSeq logEntry logSeq

-- Snapshot data has a value for every key and a separate set of written keys.
immutable individual snapshotEmpty : snapshotMap
immutable function readSnapshot : logSeq → Int → snapshotMap
immutable function snapshotAt : snapshotMap → key → versionValue
immutable relation snapshotHasWrite : snapshotMap → key → Bool
immutable function snapshotPut : snapshotMap → key → versionValue → snapshotMap
immutable function snapshotWrites : snapshotMap → writeMap

-- The prefix recurrence retains the latest qualifying log entry for one key.
immutable function logReadPrefix : logSeq → key → Int → Int → versionValue

immutable function makeOperation : OpKind → key → versionValue → operation
immutable function operationKind : operation → OpKind
immutable function operationKey : operation → key
immutable function operationValue : operation → versionValue
instantiate oq : TLA.TSeq operation opSeq

-- Commit records without a timestamp carry a single distinguished value.
immutable individual noCommitStamp : commitStamp
immutable function timestamped : Int → commitStamp
immutable function stampValue : commitStamp → Int
instantiate tq : TLA.TSeq txid txnOrder

enum status = {StatusOK, StatusRollback, StatusNotFound, StatusPrepareConflict}

immutable individual allowedTimestamps : timestampSet

immutable individual noValueTs : commitStamp
immutable individual emptyMaxChoice : Int
immutable function maxCommittedTimestamp : logSeq → Int
function rtxn : router → txid → Int

function rTxnReadTs : router → txid → commitStamp
relation rInCommit : router → txid → Bool

function rParticipants : router → txid → participantSeq
function rCatalog : router → key → shard

function shardTxnReqs : shard → txid → requestSeq
relation shardTxns : shard → txid → Bool
relation shardPreparedTxns : shard → txid → Bool

function coordVotes : shard → txid → shard → timestampSet
relation aborted : shard → txid → Bool
relation coordSelf : shard → txid → Bool
function coordParticipants : shard → txid → shardSeq
relation coordCommitting : shard → txid → Bool

relation msgsPrepare : shard → txid → shard → Bool

function voteMessages : shard → txid → shard → timestampSet

relation msgsAbort : shard → txid → Bool

function commitMessages : shard → txid → stampSet

function shardOps : shard → txid → opSeq
function ops : txid → opSeq
function catalog : key → shard

function log : shard → logSeq
function commitIndex : shard → Int
relation snapActive : shard → txid → Bool
relation snapCommitted : shard → txid → Bool
relation snapAborted : shard → txid → Bool
relation snapPrepared : shard → txid → Bool
function snapTs : shard → txid → Int
function snapPrepareTs : shard → txid → Int
function snapValues : shard → txid → snapshotMap
relation snapReadSet : shard → txid → key → Bool
function txnStatus : shard → txid → status
function stableTs : shard → Int
function oldestTs : shard → Int
function allDurableTs : shard → Int

#gen_state

theory ghost relation Timestamps (ts : Int) := FinSet.mem ts allowedTimestamps

prove_on_instantiation { shardSeq := List shard, requestSeq := List request, logSeq := List logEntry, opSeq := List operation, txnOrder := List txid,
  timestampSet := Finset Int, stampSet := Finset commitStamp }

-- A row contains precisely the timestamps whose old pointwise relation was true.
ghost relation coordCommitVotes (s : shard) (t : txid) (p : shard) (v : Int) :=
  FinSet.mem v (coordVotes s t p)
ghost relation msgsVoteCommit (s : shard) (t : txid) (p : shard) (v : Int) :=
  FinSet.mem v (voteMessages s t p)
ghost relation msgsCommit (s : shard) (t : txid) (c : commitStamp) :=
  FinSet.mem c (commitMessages s t)

attribute [local nextSimp, local smtSimp] coordCommitVotes msgsVoteCommit msgsCommit Timestamps

assumption [timestamps_empty] ∀ x : Int, ¬ FinSet.mem x (FinSet.empty : timestampSet)
assumption [timestamps_insert] ∀ (x y : Int) (s : timestampSet),
  FinSet.mem x (FinSet.insert y s) ↔ x = y ∨ FinSet.mem x s
assumption [timestamps_remove] ∀ (x y : Int) (s : timestampSet),
  FinSet.mem x (FinSet.remove y s) ↔ x ≠ y ∧ FinSet.mem x s
assumption [stamps_empty] ∀ x : commitStamp, ¬ FinSet.mem x (FinSet.empty : stampSet)
assumption [stamps_insert] ∀ (x y : commitStamp) (s : stampSet),
  FinSet.mem x (FinSet.insert y s) ↔ x = y ∨ FinSet.mem x s
assumption [stamps_remove] ∀ (x y : commitStamp) (s : stampSet),
  FinSet.mem x (FinSet.remove y s) ↔ x ≠ y ∧ FinSet.mem x s

assumption [version_cases] ∀ v : versionValue, v = noVersion ∨ ∃ t : txid, txnVersion t = v
assumption [version_disjoint] ∀ t : txid, txnVersion t ≠ noVersion
assumption [version_injective] ∀ t u : txid, txnVersion t = txnVersion u → t = u

assumption [participants_length_nonneg] ∀ p : participantSeq, 0 ≤ participantsLen p
assumption [participants_empty_length] participantsLen participantsEmpty = 0
assumption [participants_extensional] ∀ p q : participantSeq, participantsLen p = participantsLen q →
  (∀ i : Int, 1 ≤ i → i ≤ participantsLen p →
    participantShard p i = participantShard q i ∧ participantOps p i = participantOps q i) → p = q
assumption [has_participant] ∀ (p : participantSeq) (s : shard),
  hasParticipant p s ↔ ∃ i : Int, 1 ≤ i ∧ i ≤ participantsLen p ∧ participantShard p i = s
assumption [participants_update_length] ∀ (p : participantSeq) (s : shard) (o : ReqOp),
  participantsLen (updateParticipants p s o) = participantsLen p + (if hasParticipant p s then (0 : Int) else 1)
assumption [participants_update_shard] ∀ (p : participantSeq) (s : shard) (o : ReqOp) (i : Int),
  1 ≤ i → i ≤ participantsLen p → participantShard (updateParticipants p s o) i = participantShard p i
assumption [participants_update_ops] ∀ (p : participantSeq) (s : shard) (o : ReqOp) (i : Int),
  1 ≤ i → i ≤ participantsLen p →
    participantOps (updateParticipants p s o) i =
      (if participantShard p i = s then (participantOps p i).insert o else participantOps p i)
assumption [participants_update_last] ∀ (p : participantSeq) (s : shard) (o : ReqOp),
  ¬ hasParticipant p s →
    participantShard (updateParticipants p s o) (participantsLen p + 1) = s ∧
    participantOps (updateParticipants p s o) (participantsLen p + 1) = OpSet.singleton o
assumption [participant_shards_length] ∀ p : participantSeq, TSeq.len (participantShards p) = participantsLen p
assumption [participant_shards_entry] ∀ (p : participantSeq) (i : Int), 1 ≤ i → i ≤ participantsLen p →
  TSeq.nth (participantShards p) i = participantShard p i

assumption [shards_length_nonneg] ∀ s : shardSeq, 0 ≤ TSeq.len s
assumption [shards_empty_length] TSeq.len (TSeq.empty : shardSeq) = 0
assumption [shards_extensional] ∀ s t : shardSeq, TSeq.len s = TSeq.len t →
  (∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i) → s = t
assumption [shards_append_length] ∀ (s : shardSeq) (x : shard), TSeq.len (TSeq.append s x) = TSeq.len s + 1
assumption [shards_append_before] ∀ (s : shardSeq) (x : shard) (i : Int), 1 ≤ i → i ≤ TSeq.len s →
  TSeq.nth (TSeq.append s x) i = TSeq.nth s i
assumption [shards_append_last] ∀ (s : shardSeq) (x : shard), TSeq.nth (TSeq.append s x) (TSeq.len s + 1) = x

assumption [has_shard] ∀ (s : shardSeq) (x : shard), hasShard s x ↔
  ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len s ∧ TSeq.nth s i = x

assumption [request_fields] ∀ (k : key) (o : ReqOp) (s : shard) (c f : Bool) (ts : Int),
  let e := makeRequest k o s c f ts
  ¬ isCoordEntry e ∧ reqKey e = k ∧ reqOp e = o ∧ reqShard e = s ∧
    reqCoord e = c ∧ reqStart e = f ∧ reqReadTs e = ts
assumption [coord_request_fields] ∀ (s : shard) (p : shardSeq),
  let e := makeCoordRequest s p
  isCoordEntry e ∧ reqOp e = ReqOp.coordCommit ∧ reqShard e = s ∧ reqParticipants e = p
assumption [request_eta] ∀ e : request,
  (¬ isCoordEntry e → makeRequest (reqKey e) (reqOp e) (reqShard e) (reqCoord e) (reqStart e) (reqReadTs e) = e) ∧
  (isCoordEntry e → makeCoordRequest (reqShard e) (reqParticipants e) = e)

assumption [requests_length_nonneg] ∀ s : requestSeq, 0 ≤ TSeq.len s
assumption [requests_empty_length] TSeq.len (TSeq.empty : requestSeq) = 0
assumption [requests_extensional] ∀ s t : requestSeq, TSeq.len s = TSeq.len t →
  (∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i) → s = t
assumption [requests_append_length] ∀ (s : requestSeq) (x : request),
  TSeq.len (TSeq.append s x) = TSeq.len s + 1
assumption [requests_append_before] ∀ (s : requestSeq) (x : request) (i : Int), 1 ≤ i → i ≤ TSeq.len s →
  TSeq.nth (TSeq.append s x) i = TSeq.nth s i
assumption [requests_append_last] ∀ (s : requestSeq) (x : request),
  TSeq.nth (TSeq.append s x) (TSeq.len s + 1) = x
assumption [requests_tail_length] ∀ s : requestSeq, 0 < TSeq.len s →
  TSeq.len (TSeq.tail s) = TSeq.len s - 1
assumption [requests_tail_entry] ∀ (s : requestSeq) (i : Int), 1 ≤ i → i < TSeq.len s →
  TSeq.nth (TSeq.tail s) i = TSeq.nth s (i + 1)

assumption [prepare_fields] ∀ (ts : Int) (t : txid),
  let e := makePrepare ts t
  logKind e = LogKind.prepare ∧ logTs e = ts ∧ logTxn e = t
assumption [commit_fields] ∀ (d : writeMap) (ts : Int) (t : txid),
  let e := makeCommit d ts t
  logKind e = LogKind.commit ∧ logTs e = ts ∧ logTxn e = t ∧ logData e = d
assumption [durable_commit_fields] ∀ (d : writeMap) (ts : Int) (t : txid) (durable : Int),
  let e := makeDurableCommit d ts t durable
  logKind e = LogKind.commitDurable ∧ logTs e = ts ∧ logTxn e = t ∧ logData e = d ∧ logDurableTs e = durable
assumption [log_entry_eta] ∀ e : logEntry,
  (logKind e = LogKind.prepare → makePrepare (logTs e) (logTxn e) = e) ∧
  (logKind e = LogKind.commit → makeCommit (logData e) (logTs e) (logTxn e) = e) ∧
  (logKind e = LogKind.commitDurable →
    makeDurableCommit (logData e) (logTs e) (logTxn e) (logDurableTs e) = e)

assumption [log_length_nonneg] ∀ s : logSeq, 0 ≤ TSeq.len s
assumption [log_empty_length] TSeq.len (TSeq.empty : logSeq) = 0
assumption [log_extensional] ∀ s t : logSeq, TSeq.len s = TSeq.len t →
  (∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i) → s = t
assumption [log_append_length] ∀ (s : logSeq) (x : logEntry), TSeq.len (TSeq.append s x) = TSeq.len s + 1
assumption [log_append_before] ∀ (s : logSeq) (x : logEntry) (i : Int), 1 ≤ i → i ≤ TSeq.len s →
  TSeq.nth (TSeq.append s x) i = TSeq.nth s i
assumption [log_append_last] ∀ (s : logSeq) (x : logEntry), TSeq.nth (TSeq.append s x) (TSeq.len s + 1) = x

assumption [write_map_extensional] ∀ a b : writeMap,
  (∀ k : key, FinMap.has k a ↔ FinMap.has k b) →
  (∀ k : key, FinMap.has k a → FinMap.lookup a k = FinMap.lookup b k) → a = b
assumption [snapshot_extensional] ∀ a b : snapshotMap,
  (∀ k : key, snapshotHasWrite a k ↔ snapshotHasWrite b k) →
  (∀ k : key, snapshotAt a k = snapshotAt b k) → a = b
assumption [snapshot_empty] ∀ k : key,
  ¬ snapshotHasWrite snapshotEmpty k ∧ snapshotAt snapshotEmpty k = noVersion
assumption [snapshot_read] ∀ (l : logSeq) (ts : Int) (k : key),
  ¬ snapshotHasWrite (readSnapshot l ts) k ∧ snapshotAt (readSnapshot l ts) k = logReadPrefix l k ts (TSeq.len l)
assumption [snapshot_put_domain] ∀ (m : snapshotMap) (k j : key) (v : versionValue),
  snapshotHasWrite (snapshotPut m k v) j ↔ j = k ∨ snapshotHasWrite m j
assumption [snapshot_put_value] ∀ (m : snapshotMap) (k j : key) (v : versionValue),
  snapshotAt (snapshotPut m k v) j = (if j = k then v else snapshotAt m j)
assumption [snapshot_writes_domain] ∀ (m : snapshotMap) (k : key),
  FinMap.has k (snapshotWrites m) ↔ snapshotHasWrite m k
assumption [snapshot_writes_value] ∀ (m : snapshotMap) (k : key),
  snapshotHasWrite m k → FinMap.lookup (snapshotWrites m) k = snapshotAt m k
assumption [log_read_zero] ∀ (l : logSeq) (k : key) (ts : Int), logReadPrefix l k ts 0 = noVersion
assumption [log_read_hit] ∀ (l : logSeq) (k : key) (ts i : Int), 1 ≤ i → i ≤ TSeq.len l →
  let e := TSeq.nth l i
  logKind e ≠ LogKind.prepare ∧ FinMap.has k (logData e) ∧ logTs e ≤ ts →
    logReadPrefix l k ts i = FinMap.lookup (logData e) k
assumption [log_read_miss] ∀ (l : logSeq) (k : key) (ts i : Int), 1 ≤ i → i ≤ TSeq.len l →
  let e := TSeq.nth l i
  ¬ (logKind e ≠ LogKind.prepare ∧ FinMap.has k (logData e) ∧ logTs e ≤ ts) →
    logReadPrefix l k ts i = logReadPrefix l k ts (i - 1)

assumption [timestamps_natural] ∀ ts, Timestamps ts → 0 ≤ ts
assumption [operation_fields] ∀ k x v,
  operationKind (makeOperation k x v) = k ∧ operationKey (makeOperation k x v) = x ∧
    operationValue (makeOperation k x v) = v
assumption [operation_eta] ∀ o,
  makeOperation (operationKind o) (operationKey o) (operationValue o) = o
assumption [op_length_nonneg] ∀ (s : opSeq), 0 ≤ TSeq.len s
assumption [op_empty_length] TSeq.len (TSeq.empty : opSeq) = 0
assumption [op_extensional] ∀ (s t : opSeq), TSeq.len s = TSeq.len t →
  (∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i) → s = t
assumption [op_append_length] ∀ (s : opSeq) x, TSeq.len (TSeq.append s x) = TSeq.len s + 1
assumption [op_append_before] ∀ (s : opSeq) x (i : Int), 1 ≤ i → i ≤ TSeq.len s →
  TSeq.nth (TSeq.append s x) i = TSeq.nth s i
assumption [op_append_last] ∀ (s : opSeq) x, TSeq.nth (TSeq.append s x) (TSeq.len s + 1) = x
assumption [op_concat_length] ∀ (s t : opSeq), TSeq.len (TSeq.concat s t) = TSeq.len s + TSeq.len t
assumption [op_concat_left] ∀ (s t : opSeq) (i : Int), 1 ≤ i → i ≤ TSeq.len s → TSeq.nth (TSeq.concat s t) i = TSeq.nth s i
assumption [op_concat_right] ∀ (s t : opSeq) (i : Int), TSeq.len s < i → i ≤ TSeq.len s + TSeq.len t →
  TSeq.nth (TSeq.concat s t) i = TSeq.nth t (i - TSeq.len s)
assumption [stamp_cases] ∀ c, c = noCommitStamp ∨ ∃ n : Int, timestamped n = c
assumption [stamp_disjoint] ∀ n, timestamped n ≠ noCommitStamp
assumption [stamp_reads] ∀ n, stampValue (timestamped n) = n

assumption [order_length_nonneg] ∀ (s : txnOrder), 0 ≤ TSeq.len s
assumption [order_empty_length] TSeq.len (TSeq.empty : txnOrder) = 0
assumption [order_extensional] ∀ (s t : txnOrder), TSeq.len s = TSeq.len t →
  (∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i) → s = t
assumption [order_append_length] ∀ (s : txnOrder) x, TSeq.len (TSeq.append s x) = TSeq.len s + 1
assumption [order_append_before] ∀ (s : txnOrder) x (i : Int), 1 ≤ i → i ≤ TSeq.len s →
  TSeq.nth (TSeq.append s x) i = TSeq.nth s i
assumption [order_append_last] ∀ (s : txnOrder) x, TSeq.nth (TSeq.append s x) (TSeq.len s + 1) = x

ghost relation WritesEachKeyAtMostOnce (transaction : opSeq) :=
  ∀ i : Int, 1 ≤ i → i ≤ TSeq.len transaction →
    ∀ j : Int, 1 ≤ j → j ≤ TSeq.len transaction →
    (operationKind (TSeq.nth transaction i) = OpKind.write ∧
     operationKind (TSeq.nth transaction j) = OpKind.write ∧
     operationKey (TSeq.nth transaction i) = operationKey (TSeq.nth transaction j)) → i = j

ghost relation SnapshotUpdatedKeys (n : shard) (tid : txid) (k : key) :=
  snapActive n tid ∧ snapshotHasWrite (snapValues n tid) k

ghost relation WriteConflictExists (n : shard) (tid : txid) (k : key) :=
  ∃ tOther : txid, tOther ≠ tid ∧
    ((snapActive n tid ∧ SnapshotUpdatedKeys n tOther k) ∨
     (∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len (log n) ∧
        let e := TSeq.nth (log n) i
        logKind e ≠ LogKind.prepare ∧ logTs e > snapTs n tid ∧ FinMap.has k (logData e)))

ghost relation TxnReadFromLog (n : shard) (tid : txid) (k : key) :=
  ∃ tOther : txid, tOther ≠ tid ∧
    ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len (log n) ∧
      ∃ j : Int, 1 ≤ j ∧ j ≤ TSeq.len (log n) ∧
      let pe := TSeq.nth (log n) i
      let ce := TSeq.nth (log n) j
      logKind pe = LogKind.prepare ∧ logTxn pe = tOther ∧
      logKind ce ≠ LogKind.prepare ∧ logTxn ce = tOther ∧
      logTs ce ≤ snapTs n tid ∧ FinMap.has k (logData ce) ∧
      ¬ snapshotHasWrite (snapValues n tid) k

ghost relation PrepareConflict (n : shard) (tid : txid) (k : key) :=
  ∃ tother, tother ≠ tid ∧ snapActive n tother ∧ snapPrepared n tother ∧
    SnapshotUpdatedKeys n tother k ∧ snapPrepareTs n tother ≤ snapTs n tid

theory ghost relation IsCommitTimestamp (entries : logSeq) (ts : Int) :=
  ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len entries ∧
    logKind (TSeq.nth entries i) ≠ LogKind.prepare ∧ logTs (TSeq.nth entries i) = ts

-- Source Max over the committed log timestamps, with its fixed empty-case choice.
assumption [max_committed_timestamp] ∀ (entries : logSeq),
  let m := maxCommittedTimestamp entries
  (IsCommitTimestamp entries m ∧ ∀ x, IsCommitTimestamp entries x → x ≤ m) ∨
    ((¬ ∃ x, IsCommitTimestamp entries x) ∧ m = emptyMaxChoice)

after_init {

  catalog K := *
  ops T := TSeq.empty
  rtxn R T := (0 : Int)
  rParticipants R T := participantsEmpty
  rTxnReadTs R T := noCommitStamp
  rInCommit R T := false
  rCatalog R K := catalog K
  shardTxnReqs S T := TSeq.empty
  shardTxns S T := false
  shardPreparedTxns S T := false
  coordSelf S T := false
  coordParticipants S T := TSeq.empty
  coordCommitting S T := false
  coordVotes S T P := FinSet.empty
  shardOps S T := TSeq.empty
  aborted S T := false
  msgsPrepare S T C := false
  voteMessages S T P := FinSet.empty
  msgsAbort S T := false
  commitMessages S T := FinSet.empty

  log S := TSeq.empty
  commitIndex S := (0 : Int)

  snapActive S T := false
  snapCommitted S T := false
  snapAborted S T := false
  snapPrepared S T := false
  snapTs S T := (0 : Int)
  snapPrepareTs S T := (0 : Int)
  snapValues S T := snapshotEmpty
  snapReadSet S T K := false
  txnStatus S T := StatusOK
  stableTs S := (0 : Int)
  oldestTs S := (0 : Int)
  allDurableTs S := (0 : Int)
}

action RouterTxnStart (r : router) (tid : txid) {
  let picked : { ts : Int // FinSet.mem ts allowedTimestamps } :| True
  let readTs := picked.val
  require ∀ other, rTxnReadTs other tid = noCommitStamp

  rTxnReadTs r tid := if timestamped readTs = noValueTs then noCommitStamp else timestamped readTs
}

action RouterTxnOp (r : router) (s : shard) (tid : txid) (k : key) (op : ReqOp) {
  require op = ReqOp.read ∨ op = ReqOp.write
  require ¬ ∃ sh, aborted sh tid
  require rInCommit r tid = false
  require rTxnReadTs r tid ≠ noCommitStamp
  require rCatalog r k = s
  require shardTxnReqs s tid = TSeq.empty

  let firstShardOp := if hasParticipant (rParticipants r tid) s then false else true
  let req : request := makeRequest k op s (if rtxn r tid = 0 then true else false) firstShardOp (stampValue (rTxnReadTs r tid))
  rParticipants r tid := updateParticipants (rParticipants r tid) s op
  shardTxnReqs s tid := TSeq.append (shardTxnReqs s tid) req
  rtxn r tid := (rtxn r tid + 1 : Int)
}

action RouterTxnCoordinateCommit (r : router) (s : shard) (tid : txid) (op : ReqOp) {
  require op = ReqOp.coordCommit
  require shardTxnReqs s tid = TSeq.empty
  require participantsLen (rParticipants r tid) > 1
  require ¬ rInCommit r tid
  require ¬ ∃ sh, aborted sh tid

  require participantShard (rParticipants r tid) (1 : Int) = s
  shardTxnReqs s tid :=
    TSeq.append (shardTxnReqs s tid) (makeCoordRequest s (participantShards (rParticipants r tid)))
  rInCommit r tid := true
}

action RouterTxnCommitReadOnly (r : router) (s : shard) (tid : txid) {
  require participantsLen (rParticipants r tid) > 1

  require ∀ i : Int, 1 ≤ i → i ≤ participantsLen (rParticipants r tid) →
    participantOps (rParticipants r tid) i = OpSet.singleton ReqOp.read
  require shardTxnReqs s tid = TSeq.empty
  require ¬ rInCommit r tid
  require ¬ aborted s tid
  commitMessages P T := if T = tid ∧ hasParticipant (rParticipants r tid) P then
    FinSet.insert noCommitStamp (commitMessages P T) else commitMessages P T
  rInCommit r tid := true
}

action RouterTxnCommitSingleShard (r : router) (s : shard) (tid : txid) {
  require participantsLen (rParticipants r tid) = 1
  require participantShard (rParticipants r tid) (1 : Int) = s
  require shardTxnReqs s tid = TSeq.empty
  require ¬ aborted s tid
  require ¬ rInCommit r tid
  commitMessages s tid := FinSet.insert noCommitStamp (commitMessages s tid)
  rInCommit r tid := true
}

action ShardTxnStart (s : shard) (tid : txid) {
  require shardTxnReqs s tid ≠ TSeq.empty
  let h := TSeq.nth (shardTxnReqs s tid) (1 : Int)
  require reqOp h = ReqOp.read ∨ reqOp h = ReqOp.write
  require reqStart h = true
  require ¬ shardTxns s tid

  require ¬ snapActive s tid
  require ¬ snapCommitted s tid
  require ¬ snapAborted s tid
  require ¬ ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len (log s) ∧ logTxn (TSeq.nth (log s) i) = tid
  shardTxns s tid := true
  coordSelf s tid := reqCoord h
  coordParticipants s tid := TSeq.append TSeq.empty s
  coordCommitting s tid := false

  snapTs s tid := (reqReadTs h : Int)
  snapValues s tid := readSnapshot (log s) (reqReadTs h)
  snapPrepared s tid := false
  snapPrepareTs s tid := (0 : Int)
  snapAborted s tid := false
  snapCommitted s tid := false
  snapReadSet s tid K := false
  snapActive s tid := true
  txnStatus s tid := StatusOK

  if ∃ t, snapCommitted s t then
    allDurableTs s := maxCommittedTimestamp (log s)
  else
    allDurableTs s := (0 : Int)
}

action ShardTxnRead (s : shard) (tid : txid) (k : key) {

  let v ← pick versionValue
  require shardTxnReqs s tid ≠ TSeq.empty
  require shardTxns s tid
  require ¬ shardPreparedTxns s tid
  let h := TSeq.nth (shardTxnReqs s tid) (1 : Int)
  require reqOp h = ReqOp.read
  require ¬ isCoordEntry h ∧ reqKey h = k

  require snapActive s tid
  require ¬ (snapActive s tid ∧ snapPrepared s tid)
  require ¬ snapAborted s tid

  if TxnReadFromLog s tid k then
    require v = logReadPrefix (log s) k (snapTs s tid) (TSeq.len (log s))
  else
    require v = snapshotAt (snapValues s tid) k
  shardTxnReqs s tid := TSeq.tail (shardTxnReqs s tid)
  shardOps s tid := TSeq.append (shardOps s tid) (makeOperation OpKind.read k v)

  if PrepareConflict s tid k then
    txnStatus s tid := StatusPrepareConflict
  else
    if v ≠ noVersion then
      txnStatus s tid := StatusOK
      snapReadSet s tid k := true
    else
      txnStatus s tid := StatusNotFound

  require txnStatus s tid ≠ StatusPrepareConflict
}

action ShardTxnWrite (s : shard) (tid : txid) (k : key) {
  require shardTxns s tid
  require ¬ shardPreparedTxns s tid
  require shardTxnReqs s tid ≠ TSeq.empty
  let h := TSeq.nth (shardTxnReqs s tid) (1 : Int)
  require reqOp h = ReqOp.write
  require ¬ isCoordEntry h ∧ reqKey h = k

  require snapActive s tid
  require ¬ (snapActive s tid ∧ snapPrepared s tid)
  require ¬ snapAborted s tid
  shardOps s tid := TSeq.append (shardOps s tid) (makeOperation OpKind.write k (txnVersion tid))
  shardTxnReqs s tid := TSeq.tail (shardTxnReqs s tid)

  if WriteConflictExists s tid k then
    txnStatus s tid := StatusRollback
    snapAborted s tid := true
  else
    snapValues s tid := snapshotPut (snapValues s tid) k (txnVersion tid)
    txnStatus s tid := StatusOK
}

action ShardTxnCoordinateCommit (s : shard) (tid : txid) (_k : key) {
  require shardTxns s tid
  require shardTxnReqs s tid ≠ TSeq.empty
  let h := TSeq.nth (shardTxnReqs s tid) (1 : Int)
  require reqOp h = ReqOp.coordCommit
  require coordSelf s tid = true

  let parts := reqParticipants h
  coordSelf s tid := true
  coordParticipants s tid := parts
  coordCommitting s tid := true

  coordVotes S T P := if S = s ∧ T = tid then FinSet.empty else coordVotes S T P

  msgsPrepare P T C := if T = tid ∧ C = s ∧
    hasShard (coordParticipants s tid) P then
      true else msgsPrepare P T C
  shardTxnReqs s tid := TSeq.tail (shardTxnReqs s tid)
}

action ShardTxnCoordinatorRecvCommitVote (s : shard) (tid : txid) (frm : shard) (_k : key) {
  require shardTxns s tid
  require coordSelf s tid = true
  require coordCommitting s tid = true

  let mto : shard :| ∃ ts : Int, FinSet.mem ts (voteMessages frm tid mto)
  let picked : { ts : Int // FinSet.mem ts (voteMessages frm tid mto) } :| True
  let mts := picked.val
  voteMessages frm tid mto := FinSet.remove mts (voteMessages frm tid mto)
  coordVotes s tid frm := FinSet.insert mts (coordVotes s tid frm)
}

action ShardTxnCoordinatorDecideCommit (s : shard) (tid : txid) (_k : key) {
  require shardTxns s tid
  require coordSelf s tid = true

  require ∀ p, (∃ ts, coordCommitVotes s tid p ts) ↔
    hasShard (coordParticipants s tid) p

  let voteTimestamp := fun (ts : Int) => ∃ p : shard, FinSet.mem ts (coordVotes s tid p)
  let commitTs : Int :| IsTimestampMaximum voteTimestamp emptyMaxChoice commitTs
  let stamp := if timestamped commitTs = noValueTs then noCommitStamp else timestamped commitTs
  commitMessages P T := if T = tid ∧ hasShard (coordParticipants s tid) P then
    FinSet.insert stamp (commitMessages P T) else commitMessages P T
}

action ShardTxnPrepare (s : shard) (tid : txid) (_k : key) {

  let coordinator : shard :| msgsPrepare s tid coordinator
  require shardTxns s tid
  require ¬ shardPreparedTxns s tid
  require ¬ aborted s tid

  let logTimestamp := fun (ts : Int) =>
    ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len (log s) ∧ logTs (TSeq.nth (log s) i) = ts
  let readTimestamp := fun (ts : Int) =>
    ∃ t : txid, (if snapActive s t then snapTs s t else (0 : Int)) = ts
  let candidateTimestamp := fun ts => logTimestamp ts ∨ readTimestamp ts
  let mx : Int :| IsTimestampMaximum candidateTimestamp emptyMaxChoice mx
  let prepareTs : Int := mx + 1

  require prepareTs > stableTs s
  require snapActive s tid
  require ¬ snapPrepared s tid
  require ¬ snapAborted s tid
  let ma : Int :| IsTimestampMaximum readTimestamp emptyMaxChoice ma
  require prepareTs > ma
  shardPreparedTxns s tid := true
  voteMessages s tid coordinator := FinSet.insert prepareTs (voteMessages s tid coordinator)
  snapPrepared s tid := true
  snapPrepareTs s tid := prepareTs
  log s := TSeq.append (log s) (makePrepare prepareTs tid)
  txnStatus s tid := StatusOK
}

action ShardTxnCommit (s : shard) (tid : txid) (_k : key) {
  require shardTxns s tid

  let picked : { stamp : commitStamp // FinSet.mem stamp (commitMessages s tid) } :| True
  let c := picked.val

  let commitData := snapshotWrites (snapValues s tid)
  if c = noCommitStamp then

    let logTimestamp := fun (ts : Int) =>
      ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len (log s) ∧ logTs (TSeq.nth (log s) i) = ts
    let readTimestamp := fun (ts : Int) =>
      ∃ t : txid, (if snapActive s t then snapTs s t else (0 : Int)) = ts
    let candidateTimestamp := fun ts => logTimestamp ts ∨ readTimestamp ts
    let mx : Int :| IsTimestampMaximum candidateTimestamp emptyMaxChoice mx
    let commitTs : Int := mx + 1

    require commitTs > stableTs s
    require snapActive s tid
    require ¬ (snapActive s tid ∧ snapPrepared s tid)
    require ¬ snapAborted s tid
    require (∃ x, candidateTimestamp x) → commitTs > mx
    log s := TSeq.append (log s) (makeCommit commitData commitTs tid)
  else
    let commitTs : Int := stampValue c

    require commitTs > stableTs s
    require snapActive s tid
    require snapActive s tid ∧ snapPrepared s tid
    require ¬ snapAborted s tid
    require commitTs ≥ snapPrepareTs s tid
    log s := TSeq.append (log s) (makeDurableCommit commitData commitTs tid commitTs)
  commitMessages s tid := FinSet.remove c (commitMessages s tid)
  shardTxns s tid := false
  shardPreparedTxns s tid := false
  shardTxnReqs s tid := TSeq.empty
  ops tid := TSeq.concat (ops tid) (shardOps s tid)
  snapActive s tid := false
  snapCommitted s tid := true
  txnStatus s tid := StatusOK

  if ∃ t, snapCommitted s t then
    allDurableTs s := maxCommittedTimestamp (log s)
  else
    allDurableTs s := (0 : Int)

  assume ∀ t, WritesEachKeyAtMostOnce (ops t)
}

action ShardTxnAbort (s : shard) (tid : txid) (_k : key) {
  require shardTxns s tid

  require snapActive s tid
  aborted s tid := true
  shardTxns s tid := false
  shardOps s tid := TSeq.empty
  shardTxnReqs s tid := TSeq.empty
  snapActive s tid := false
  snapAborted s tid := true
  txnStatus s tid := StatusOK
}

-- The theorem antecedent []SingleWritePerKey is assumed in pre-states,
-- and the sole update of ops filters its post-state with the same hypothesis.
trusted invariant [SingleWritePerKey] ∀ t, WritesEachKeyAtMostOnce (ops t)

-- A permutation of the completed nonempty transactions. Transaction IDs
-- identify their entire operation sequence, so one index per ID suffices.
ghost relation ContainsCompletedTransactions (s : txnOrder) :=
  ∀ t, ops t ≠ TSeq.empty ↔ ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len s ∧ TSeq.nth s i = t

ghost relation WritesKeyAt (s : opSeq) (k : key) (i : Int) :=
  operationKind (TSeq.nth s i) = OpKind.write ∧ operationKey (TSeq.nth s i) = k

ghost relation WritesKey (s : opSeq) (k : key) :=
  ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len s ∧ WritesKeyAt s k i

-- The state from OperationStates after an operation prefix is either the
-- last write to the key in the prefix or the snapshot value for that key.
ghost relation LastLocalWrite (s : opSeq) (k : key) (limit i : Int) :=
  i ≤ limit ∧ WritesKeyAt s k i ∧
    (∀ j : Int, 1 ≤ j → j ≤ TSeq.len s → j ≤ limit → WritesKeyAt s k j → j ≤ i)

-- The global prefix state uses the last transaction writing the key and
-- its last write. With no qualifying transaction it uses the initial value.
ghost relation SnapshotValue (s : txnOrder) (cut : Int) (k : key) (v : versionValue) :=
  ((¬ ∃ j : Int, 1 ≤ j ∧ j ≤ cut ∧ WritesKey (ops (TSeq.nth s j)) k) ∧ v = noVersion) ∨
  (∃ j : Int, 1 ≤ j ∧ j ≤ cut ∧
    (∀ other : Int, 1 ≤ other → other ≤ cut → WritesKey (ops (TSeq.nth s other)) k → other ≤ j) ∧
    let txOps := ops (TSeq.nth s j)
    ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len txOps ∧
      LastLocalWrite txOps k (TSeq.len txOps) i ∧ v = operationValue (TSeq.nth txOps i))

ghost relation SnapshotReadValid (s : txnOrder) (cut : Int) (localOps : opSeq) (i : Int) :=
  (∃ j : Int, 1 ≤ j ∧ j ≤ TSeq.len localOps ∧
    LastLocalWrite localOps (operationKey (TSeq.nth localOps i)) (i - 1) j ∧
    operationValue (TSeq.nth localOps i) = operationValue (TSeq.nth localOps j)) ∨
  ((¬ ∃ j : Int, 1 ≤ j ∧ j ≤ TSeq.len localOps ∧ j < i ∧ WritesKeyAt localOps (operationKey (TSeq.nth localOps i)) j) ∧
    SnapshotValue s cut (operationKey (TSeq.nth localOps i)) (operationValue (TSeq.nth localOps i)))

ghost relation SnapshotAtCut (s : txnOrder) (j cut : Int) (localOps : opSeq) :=
  (∀ i : Int, 1 ≤ i → i ≤ TSeq.len localOps →
    operationKind (TSeq.nth localOps i) = OpKind.read → SnapshotReadValid s cut localOps i) ∧
  (∀ earlier : Int, cut + 1 ≤ earlier → earlier ≤ j - 1 →
    ∀ k, ¬ (WritesKey (ops (TSeq.nth s earlier)) k ∧ WritesKey localOps k))

attribute [local nextSimp] WritesEachKeyAtMostOnce ContainsCompletedTransactions
  WritesKeyAt WritesKey LastLocalWrite SnapshotValue SnapshotReadValid SnapshotAtCut

safety [SnapshotIsolation]
  ∃ s : txnOrder,
    (∀ i j : Int, 1 ≤ i → i ≤ TSeq.len s → 1 ≤ j → j ≤ TSeq.len s →
      TSeq.nth s i = TSeq.nth s j → i = j) ∧
    ContainsCompletedTransactions s ∧
    ∀ j : Int, 1 ≤ j → j ≤ TSeq.len s →
      ∃ cut : Int, 0 ≤ cut ∧ cut ≤ j - 1 ∧ SnapshotAtCut s j cut (ops (TSeq.nth s j))

#gen_spec
#register_module

end MongoDB_v0
