import VeilRefinement.Frontend
import VeilRefinement.TLA.FinMap
import VeilRefinement.TLA.FinSetMembers
import VeilRefinement.TLA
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
import VeilRefinement
import VeilChain
import ShrinkVCPremises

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

veil module MongoDB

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

-- lemma module maxex_lemmas
section
theorem maxex_list_max (P : ℤ → Prop) (l : List ℤ) :
    (∃ Y, Y ∈ l ∧ P Y) → ∃ M, P M ∧ ∀ Y, Y ∈ l → P Y → Y ≤ M := by
  classical
  induction l with
  | nil => intro h; obtain ⟨Y, hY, _⟩ := h; simp at hY
  | cons a l ih =>
    intro ⟨Y0, hY0, hP0⟩
    by_cases hl : ∃ Y, Y ∈ l ∧ P Y
    · obtain ⟨M, hM, hMb⟩ := ih hl
      by_cases hc : P a ∧ M < a
      · refine ⟨a, hc.1, ?_⟩
        intro Y hY hPY
        rcases List.mem_cons.mp hY with h | h
        · omega
        · have := hMb Y h hPY; omega
      · refine ⟨M, hM, ?_⟩
        intro Y hY hPY
        rcases List.mem_cons.mp hY with h | h
        · subst h; by_contra hh; exact hc ⟨hPY, by omega⟩
        · exact hMb Y h hPY
    · have hPa : P a := by
        rcases List.mem_cons.mp hY0 with h | h
        · subst h; exact hP0
        · exact absurd ⟨Y0, h, hP0⟩ hl
      refine ⟨a, hPa, ?_⟩
      intro Y hY hPY
      rcases List.mem_cons.mp hY with h | h
      · omega
      · exact absurd ⟨Y, h, hPY⟩ hl

theorem maxex_fin_max (P : ℤ → Prop) (l : List ℤ) (h : ∀ Y, P Y → Y ∈ l) (hne : ∃ Y, P Y) :
    ∃ M, P M ∧ ∀ Y, P Y → Y ≤ M := by
  obtain ⟨Y0, hY0⟩ := hne
  obtain ⟨M, hM, hb⟩ := maxex_list_max P l ⟨Y0, h Y0 hY0, hY0⟩
  exact ⟨M, hM, fun Y hY => hb Y (h Y hY) hY⟩
end

-- lemma module maxex_lemmas2
section
theorem maxex_getD_eq {α : Type} [Inhabited α] (l : List α) (k : ℕ) (hk : k < l.length) :
    l.getD k default = l[k] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

theorem maxex_nth_mem {α : Type} [Inhabited α] (l : List α) (I : ℤ) (h1 : 1 ≤ I) (h2 : I ≤ (l.length : ℤ)) :
    TLA.listNth l I ∈ l := by
  simp only [TLA.listNth, h1, ite_true]
  have : (I - 1).toNat < l.length := by omega
  rw [maxex_getD_eq _ _ this]
  exact List.getElem_mem this

theorem maxex_nth_eq {α : Type} [Inhabited α] (l : List α) (k : ℕ) (hk : k < l.length) :
    TLA.listNth l ((k : ℤ) + 1) = l[k] := by
  have h1 : (1:ℤ) ≤ (k:ℤ) + 1 := by omega
  simp only [TLA.listNth, h1, ite_true]
  have : ((k:ℤ) + 1 - 1).toNat = k := by omega
  rw [this, maxex_getD_eq _ _ hk]
end

-- lemma module witness_lemmas
section
theorem wl_nth_append_left {α : Type} [Inhabited α] (l l' : List α) (I : ℤ) (h1 : 1 ≤ I) (h2 : I ≤ (l.length : ℤ)) :
    TLA.listNth (l ++ l') I = TLA.listNth l I := by
  simp only [TLA.listNth, h1, ite_true]
  have : (I - 1).toNat < l.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left this]

theorem wl_nth_append_right {α : Type} [Inhabited α] (l l' : List α) (I : ℤ) (h1 : (l.length : ℤ) < I) (h2 : I ≤ (l.length : ℤ) + (l'.length : ℤ)) :
    TLA.listNth (l ++ l') I = TLA.listNth l' (I - (l.length : ℤ)) := by
  have h1' : 1 ≤ I := by have := Int.natCast_nonneg l.length; omega
  have h1'' : 1 ≤ I - (l.length : ℤ) := by omega
  simp only [TLA.listNth, h1', h1'', ite_true]
  have e : (I - 1).toNat = l.length + (I - (l.length : ℤ) - 1).toNat := by omega
  rw [e, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp

theorem wl_nth_last {α : Type} [Inhabited α] (l : List α) (x : α) :
    TLA.listNth (l ++ [x]) ((l.length : ℤ) + 1) = x := by
  rw [wl_nth_append_right l [x] _ (by omega) (by simp)]
  simp [TLA.listNth]
end

-- lemma module pick_lemmas
section
theorem pick_max (P : ℤ → Prop) (mx fb : ℤ) (hex : ∃ M, P M ∧ ∀ Y, P Y → Y ≤ M)
    (h : (P mx ∧ ∀ x, P x → x ≤ mx) ∨ ((∀ x, P x → ∃ x1, P x1 ∧ x < x1) ∧ mx = fb)) :
    ∀ x, P x → x ≤ mx := by
  rcases h with h | h
  · exact h.2
  · intro x hx
    obtain ⟨M, hM, hb⟩ := hex
    obtain ⟨x1, hx1, hlt⟩ := h.1 M hM
    have := hb x1 hx1
    omega
end

-- lemma module opset_lemmas
section
theorem wl_insert_hasWrite (x : MongoDBData.OpSet) (o : MongoDBData.ReqOp) (h : x.hasWrite = true) :
    (x.insert o).hasWrite = true := by
  cases o <;> simp [MongoDBData.OpSet.insert, h]

theorem wl_insert_write (x : MongoDBData.OpSet) : (x.insert MongoDBData.ReqOp.write).hasWrite = true := by
  simp [MongoDBData.OpSet.insert]

theorem wl_singleton_write : (MongoDBData.OpSet.singleton MongoDBData.ReqOp.write).hasWrite = true := by
  simp [MongoDBData.OpSet.singleton]

theorem wl_singleton_read_noWrite : (MongoDBData.OpSet.singleton MongoDBData.ReqOp.read).hasWrite = false := by
  simp [MongoDBData.OpSet.singleton]
end

-- lemma module pick_lemmas2
section
theorem pk_nth_append_left {α : Type} [Inhabited α] (l : List α) (x : α) (i : ℤ) (h1 : 1 ≤ i)
    (h2 : i ≤ (l.length : ℤ)) : TLA.listNth (l ++ [x]) i = TLA.listNth l i := by
  simp only [TLA.listNth, h1, ite_true, List.getD_eq_getElem?_getD]
  have : (i - 1).toNat < l.length := by omega
  rw [List.getElem?_append_left this]

theorem pk_nth_append_last {α : Type} [Inhabited α] (l : List α) (x : α) :
    TLA.listNth (l ++ [x]) ((l.length : ℤ) + 1) = x := by
  have h1 : (1 : ℤ) ≤ (l.length : ℤ) + 1 := by omega
  simp only [TLA.listNth, h1, ite_true, List.getD_eq_getElem?_getD]
  have : ((l.length : ℤ) + 1 - 1).toNat = l.length := by omega
  rw [this]
  simp
end

-- lemma module si_basic
section
theorem si_nth_get {α : Type} [Inhabited α] (l : List α) (i : ℤ) (h1 : 1 ≤ i) (h2 : i ≤ (l.length : ℤ)) :
    TLA.listNth l i = l[(i - 1).toNat]'(by omega) := by
  have hk : (i - 1).toNat < l.length := by omega
  have := maxex_nth_eq l (i - 1).toNat hk
  have he : (((i - 1).toNat : ℕ) : ℤ) + 1 = i := by omega
  rw [he] at this
  exact this

theorem si_mem_iff {α : Type} [Inhabited α] (l : List α) (t : α) :
    t ∈ l ↔ ∃ i : ℤ, 1 ≤ i ∧ i ≤ (l.length : ℤ) ∧ TLA.listNth l i = t := by
  constructor
  · intro h
    obtain ⟨k, hk, hkt⟩ := List.mem_iff_getElem.mp h
    exact ⟨(k : ℤ) + 1, by omega, by omega, by rw [maxex_nth_eq l k hk, hkt]⟩
  · rintro ⟨i, h1, h2, rfl⟩
    exact maxex_nth_mem l i h1 h2

theorem si_imax (P : ℤ → Prop) (n : ℤ) (h : ∃ i, 1 ≤ i ∧ i ≤ n ∧ P i) :
    ∃ m, 1 ≤ m ∧ m ≤ n ∧ P m ∧ ∀ i, 1 ≤ i → i ≤ n → P i → i ≤ m := by
  obtain ⟨M, ⟨hM1, hM2, hM3⟩, hb⟩ := maxex_fin_max (fun i => 1 ≤ i ∧ i ≤ n ∧ P i)
    ((List.range n.toNat).map (fun k : ℕ => (k : ℤ) + 1))
    (by
      rintro Y ⟨h1, h2, _⟩
      simp only [List.mem_map, List.mem_range]
      exact ⟨(Y - 1).toNat, by omega, by omega⟩) h
  exact ⟨M, hM1, hM2, hM3, fun i h1 h2 h3 => hb i ⟨h1, h2, h3⟩⟩

theorem si_lrp {V : Type} (f : ℤ → V) (Q : ℤ → Prop) (val : ℤ → V) (nov : V) (len : ℤ)
    (h0 : f 0 = nov) (hhit : ∀ i, 1 ≤ i → i ≤ len → Q i → f i = val i)
    (hmiss : ∀ i, 1 ≤ i → i ≤ len → ¬ Q i → f i = f (i - 1)) :
    ∀ n : ℕ, (n : ℤ) ≤ len →
      (f n = nov ∧ ∀ i, 1 ≤ i → i ≤ (n : ℤ) → ¬ Q i) ∨
      (∃ i, 1 ≤ i ∧ i ≤ (n : ℤ) ∧ Q i ∧ f n = val i ∧ ∀ i', 1 ≤ i' → i' ≤ (n : ℤ) → Q i' → i' ≤ i) := by
  intro n
  induction n with
  | zero =>
    intro _
    left
    exact ⟨by simpa using h0, fun i h1 h2 => by omega⟩
  | succ n ih =>
    intro hn
    have ih := ih (by omega)
    by_cases hq : Q ((n : ℤ) + 1)
    · right
      refine ⟨(n : ℤ) + 1, by omega, by push_cast; omega, hq, ?_, fun i' _ h _ => by push_cast at h; exact h⟩
      push_cast
      exact hhit _ (by omega) (by omega) hq
    · have hf : f (((n + 1 : ℕ)) : ℤ) = f (n : ℤ) := by
        push_cast
        rw [hmiss _ (by omega) (by omega) hq]
        simp
      rcases ih with ⟨h1, h2⟩ | ⟨i, hi1, hi2, hi3, hi4, hi5⟩
      · left
        refine ⟨hf.trans h1, fun i hi1 hi2 hqi => ?_⟩
        by_cases he : i = (n : ℤ) + 1
        · subst he; exact hq hqi
        · exact h2 i hi1 (by push_cast at hi2; omega) hqi
      · right
        refine ⟨i, hi1, by push_cast; omega, hi3, hf.trans hi4, fun i' h1 h2 h3 => ?_⟩
        by_cases he : i' = (n : ℤ) + 1
        · subst he; exact absurd h3 hq
        · exact hi5 i' h1 (by push_cast at h2; omega) h3

theorem si_sort {α : Type} [Inhabited α] (L : List α) (P : α → Prop) (κ : α → ℤ)
    (hL : ∀ t, P t → ∃ I : ℤ, 1 ≤ I ∧ I ≤ (L.length : ℤ) ∧ TLA.listNth L I = t) :
    ∃ s : List α,
      (∀ i j : ℤ, 1 ≤ i → i ≤ (s.length : ℤ) → 1 ≤ j → j ≤ (s.length : ℤ) →
        TLA.listNth s i = TLA.listNth s j → i = j) ∧
      (∀ t, P t ↔ ∃ i : ℤ, 1 ≤ i ∧ i ≤ (s.length : ℤ) ∧ TLA.listNth s i = t) ∧
      (∀ i j : ℤ, 1 ≤ i → i ≤ (s.length : ℤ) → 1 ≤ j → j ≤ (s.length : ℤ) →
        κ (TLA.listNth s i) < κ (TLA.listNth s j) → i < j) ∧
      (∀ X : ℤ, ∃ c : ℤ, 0 ≤ c ∧ c ≤ (s.length : ℤ) ∧
        ∀ i : ℤ, 1 ≤ i → i ≤ (s.length : ℤ) → (i ≤ c ↔ κ (TLA.listNth s i) ≤ X)) := by
  classical
  have hperm := List.mergeSort_perm ((L.filter (fun t => decide (P t))).dedup) (fun a b => decide (κ a ≤ κ b))
  have hsort := List.pairwise_mergeSort (le := fun a b => decide (κ a ≤ κ b))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      ((L.filter (fun t => decide (P t))).dedup)
  generalize ((L.filter (fun t => decide (P t))).dedup).mergeSort (fun a b => decide (κ a ≤ κ b)) = s at hperm hsort
  have hnd : s.Nodup := hperm.nodup_iff.mpr (List.nodup_dedup _)
  have hmemS : ∀ t, t ∈ s ↔ P t := by
    intro t
    rw [hperm.mem_iff, List.mem_dedup, List.mem_filter, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro h
      obtain ⟨I, h1, h2, h3⟩ := hL t h
      exact ⟨h3 ▸ maxex_nth_mem L I h1 h2, h⟩
  have hmono : ∀ i j : ℤ, 1 ≤ i → i ≤ (s.length : ℤ) → 1 ≤ j → j ≤ (s.length : ℤ) → i ≤ j →
      κ (TLA.listNth s i) ≤ κ (TLA.listNth s j) := by
    intro i j h1 h2 h3 h4 h5
    rw [si_nth_get s i h1 h2, si_nth_get s j h3 h4]
    rcases lt_or_eq_of_le h5 with h | h
    · have := List.pairwise_iff_getElem.mp hsort (i - 1).toNat (j - 1).toNat (by omega) (by omega) (by omega)
      simpa using this
    · subst h; exact le_refl _
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro i j h1 h2 h3 h4 h5
    rw [si_nth_get s i h1 h2, si_nth_get s j h3 h4] at h5
    have := (List.Nodup.getElem_inj_iff hnd).mp h5
    omega
  · intro t
    rw [← hmemS t, si_mem_iff]
  · intro i j h1 h2 h3 h4 h5
    by_contra hc
    have := hmono j i h3 h4 h1 h2 (by omega)
    omega
  · intro X
    by_cases hex : ∃ i, 1 ≤ i ∧ i ≤ (s.length : ℤ) ∧ κ (TLA.listNth s i) ≤ X
    · obtain ⟨m, hm1, hm2, hm3, hm4⟩ := si_imax _ _ hex
      exact ⟨m, by omega, hm2, fun i h1 h2 =>
        ⟨fun h => le_trans (hmono i m h1 h2 hm1 hm2 h) hm3, fun h => hm4 i h1 h2 h⟩⟩
    · exact ⟨0, le_refl _, by omega, fun i h1 h2 =>
        ⟨fun h => by omega, fun h => absurd ⟨i, h1, h2, h⟩ hex⟩⟩
end

-- lemma module si_core
section
theorem si_kl {Tx K E Sh W : Type} [Inhabited E]
    (log : Sh → List E) (lkind : E → MongoDBData.LogKind) (lts : E → ℤ) (ltxn : E → Tx) (ldata : E → W)
    (has : K → W → Bool) (sc : Sh → Tx → Bool) (snapTs : Sh → Tx → ℤ) (RT CT : Tx → ℤ) (D : Tx → Prop)
    (h_log_committed : ∀ (S : Sh) (I : ℤ), 1 ≤ I → I ≤ ↑(log S).length →
      ¬lkind (TLA.listNth (log S) I) = MongoDBData.LogKind.prepare → sc S (ltxn (TLA.listNth (log S) I)) = true)
    (h_log_fcw : ∀ (S : Sh) (k : K) (I1 I2 : ℤ), 1 ≤ I1 → I1 < I2 → I2 ≤ ↑(log S).length →
      ¬lkind (TLA.listNth (log S) I1) = MongoDBData.LogKind.prepare →
      ¬lkind (TLA.listNth (log S) I2) = MongoDBData.LogKind.prepare →
      has k (ldata (TLA.listNth (log S) I1)) = true → has k (ldata (TLA.listNth (log S) I2)) = true →
      lts (TLA.listNth (log S) I1) ≤ snapTs S (ltxn (TLA.listNth (log S) I2)))
    (h_log_ct_rt : ∀ (S : Sh) (I : ℤ), 1 ≤ I → I ≤ ↑(log S).length →
      ¬lkind (TLA.listNth (log S) I) = MongoDBData.LogKind.prepare →
      snapTs S (ltxn (TLA.listNth (log S) I)) < lts (TLA.listNth (log S) I))
    (hRT : ∀ (S : Sh) (t : Tx), sc S t = true → snapTs S t = RT t)
    (hCT : ∀ (S : Sh) (k : K) (I : ℤ), 1 ≤ I → I ≤ ↑(log S).length →
      ¬lkind (TLA.listNth (log S) I) = MongoDBData.LogKind.prepare → has k (ldata (TLA.listNth (log S) I)) = true →
      D (ltxn (TLA.listNth (log S) I)) ∧ lts (TLA.listNth (log S) I) = CT (ltxn (TLA.listNth (log S) I)))
    (S : Sh) (k : K) (a b : ℤ) (ha1 : 1 ≤ a) (hab : a < b) (hb2 : b ≤ ↑(log S).length)
    (hak : ¬lkind (TLA.listNth (log S) a) = MongoDBData.LogKind.prepare)
    (hbk : ¬lkind (TLA.listNth (log S) b) = MongoDBData.LogKind.prepare)
    (hah : has k (ldata (TLA.listNth (log S) a)) = true) (hbh : has k (ldata (TLA.listNth (log S) b)) = true) :
    CT (ltxn (TLA.listNth (log S) a)) ≤ RT (ltxn (TLA.listNth (log S) b)) ∧
      RT (ltxn (TLA.listNth (log S) b)) < CT (ltxn (TLA.listNth (log S) b)) := by
  have h1 := h_log_fcw S k a b ha1 hab hb2 hak hbk hah hbh
  have h2 := h_log_ct_rt S b (by omega) hb2 hbk
  have h3 := hRT S _ (h_log_committed S b (by omega) hb2 hbk)
  have h4 := (hCT S k a ha1 (by omega) hak hah).2
  have h5 := (hCT S k b (by omega) hb2 hbk hbh).2
  constructor <;> omega

theorem si_core {Tx K Op E Sh V W : Type} [Inhabited Tx] [Inhabited Op] [Inhabited E]
    (ops : Tx → List Op) (kind : Op → MongoDBData.OpKind) (okey : Op → K) (oval : Op → V)
    (log : Sh → List E) (lkind : E → MongoDBData.LogKind) (lts : E → ℤ) (ltxn : E → Tx) (ldata : E → W)
    (has : K → W → Bool) (lookup : W → K → V) (catalog : K → Sh)
    (sc : Sh → Tx → Bool) (snapTs : Sh → Tx → ℤ) (lrp : List E → K → ℤ → ℤ → V) (nov : V) (tv : Tx → V)
    (RT CT κ : Tx → ℤ) (D : Tx → Prop) (s : List Tx)
    (h_lrp0 : ∀ (l : List E) (k : K) (ts : ℤ), lrp l k ts 0 = nov)
    (h_hit : ∀ (l : List E) (k : K) (ts i : ℤ), 1 ≤ i → i ≤ ↑l.length →
      ¬lkind (TLA.listNth l i) = MongoDBData.LogKind.prepare → has k (ldata (TLA.listNth l i)) = true →
      lts (TLA.listNth l i) ≤ ts → lrp l k ts i = lookup (ldata (TLA.listNth l i)) k)
    (h_miss : ∀ (l : List E) (k : K) (ts i : ℤ), 1 ≤ i → i ≤ ↑l.length →
      (¬lkind (TLA.listNth l i) = MongoDBData.LogKind.prepare → has k (ldata (TLA.listNth l i)) = true →
        ts < lts (TLA.listNth l i)) → lrp l k ts i = lrp l k ts (i - 1))
    (h_ops_write_val : ∀ (t : Tx) (I : ℤ), 1 ≤ I → I ≤ ↑(ops t).length →
      kind (TLA.listNth (ops t) I) = MongoDBData.OpKind.write → oval (TLA.listNth (ops t) I) = tv t)
    (h_ops_local_read : ∀ (t : Tx) (I J : ℤ), 1 ≤ J → J < I → I ≤ ↑(ops t).length →
      kind (TLA.listNth (ops t) I) = MongoDBData.OpKind.read →
      kind (TLA.listNth (ops t) J) = MongoDBData.OpKind.write →
      okey (TLA.listNth (ops t) J) = okey (TLA.listNth (ops t) I) → oval (TLA.listNth (ops t) I) = tv t)
    (h_ops_read_val : ∀ (t : Tx) (k : K) (I : ℤ), 1 ≤ I → I ≤ ↑(ops t).length →
      kind (TLA.listNth (ops t) I) = MongoDBData.OpKind.read → okey (TLA.listNth (ops t) I) = k →
      oval (TLA.listNth (ops t) I) = tv t ∨
        oval (TLA.listNth (ops t) I) = lrp (log (catalog k)) k (snapTs (catalog k) t) ↑(log (catalog k)).length)
    (h_ops_gamma : ∀ (t : Tx) (I : ℤ), 1 ≤ I → I ≤ ↑(ops t).length →
      kind (TLA.listNth (ops t) I) = MongoDBData.OpKind.read → oval (TLA.listNth (ops t) I) = tv t →
      ∃ J, 1 ≤ J ∧ J < I ∧ kind (TLA.listNth (ops t) J) = MongoDBData.OpKind.write ∧
        okey (TLA.listNth (ops t) J) = okey (TLA.listNth (ops t) I))
    (h_ops_cat : ∀ (t : Tx) (I : ℤ), 1 ≤ I → I ≤ ↑(ops t).length →
      sc (catalog (okey (TLA.listNth (ops t) I))) t = true)
    (h_ops_w_log : ∀ (t : Tx) (k : K) (x : ℤ), 1 ≤ x → x ≤ ↑(ops t).length →
      kind (TLA.listNth (ops t) x) = MongoDBData.OpKind.write → okey (TLA.listNth (ops t) x) = k →
      ∃ I, 1 ≤ I ∧ I ≤ ↑(log (catalog k)).length ∧
        ¬lkind (TLA.listNth (log (catalog k)) I) = MongoDBData.LogKind.prepare ∧
        ltxn (TLA.listNth (log (catalog k)) I) = t ∧ has k (ldata (TLA.listNth (log (catalog k)) I)) = true)
    (h_log_committed : ∀ (S : Sh) (I : ℤ), 1 ≤ I → I ≤ ↑(log S).length →
      ¬lkind (TLA.listNth (log S) I) = MongoDBData.LogKind.prepare → sc S (ltxn (TLA.listNth (log S) I)) = true)
    (h_log_fcw : ∀ (S : Sh) (k : K) (I1 I2 : ℤ), 1 ≤ I1 → I1 < I2 → I2 ≤ ↑(log S).length →
      ¬lkind (TLA.listNth (log S) I1) = MongoDBData.LogKind.prepare →
      ¬lkind (TLA.listNth (log S) I2) = MongoDBData.LogKind.prepare →
      has k (ldata (TLA.listNth (log S) I1)) = true → has k (ldata (TLA.listNth (log S) I2)) = true →
      lts (TLA.listNth (log S) I1) ≤ snapTs S (ltxn (TLA.listNth (log S) I2)))
    (h_log_w_val : ∀ (S : Sh) (k : K) (I : ℤ), 1 ≤ I → I ≤ ↑(log S).length →
      ¬lkind (TLA.listNth (log S) I) = MongoDBData.LogKind.prepare → has k (ldata (TLA.listNth (log S) I)) = true →
      lookup (ldata (TLA.listNth (log S) I)) k = tv (ltxn (TLA.listNth (log S) I)))
    (h_log_w_ops : ∀ (S : Sh) (k : K) (I : ℤ), 1 ≤ I → I ≤ ↑(log S).length →
      ¬lkind (TLA.listNth (log S) I) = MongoDBData.LogKind.prepare → has k (ldata (TLA.listNth (log S) I)) = true →
      ∃ i, 1 ≤ i ∧ i ≤ ↑(ops (ltxn (TLA.listNth (log S) I))).length ∧
        kind (TLA.listNth (ops (ltxn (TLA.listNth (log S) I))) i) = MongoDBData.OpKind.write ∧
        okey (TLA.listNth (ops (ltxn (TLA.listNth (log S) I))) i) = k)
    (h_log_ct_rt : ∀ (S : Sh) (I : ℤ), 1 ≤ I → I ≤ ↑(log S).length →
      ¬lkind (TLA.listNth (log S) I) = MongoDBData.LogKind.prepare →
      snapTs S (ltxn (TLA.listNth (log S) I)) < lts (TLA.listNth (log S) I))
    (hRT : ∀ (S : Sh) (t : Tx), sc S t = true → snapTs S t = RT t)
    (hCT : ∀ (S : Sh) (k : K) (I : ℤ), 1 ≤ I → I ≤ ↑(log S).length →
      ¬lkind (TLA.listNth (log S) I) = MongoDBData.LogKind.prepare → has k (ldata (TLA.listNth (log S) I)) = true →
      D (ltxn (TLA.listNth (log S) I)) ∧ lts (TLA.listNth (log S) I) = CT (ltxn (TLA.listNth (log S) I)))
    (hκD : ∀ t, D t → κ t = 2 * CT t)
    (hκ : ∀ t, ¬ ops t = [] → 2 * RT t < κ t)
    (hnd : ∀ i j : ℤ, 1 ≤ i → i ≤ (s.length : ℤ) → 1 ≤ j → j ≤ (s.length : ℤ) →
        TLA.listNth s i = TLA.listNth s j → i = j)
    (hmem : ∀ t, ¬ ops t = [] ↔ ∃ i : ℤ, 1 ≤ i ∧ i ≤ (s.length : ℤ) ∧ TLA.listNth s i = t)
    (hord : ∀ i j : ℤ, 1 ≤ i → i ≤ (s.length : ℤ) → 1 ≤ j → j ≤ (s.length : ℤ) →
        κ (TLA.listNth s i) < κ (TLA.listNth s j) → i < j)
    (hcut : ∀ X : ℤ, ∃ c : ℤ, 0 ≤ c ∧ c ≤ (s.length : ℤ) ∧
        ∀ i : ℤ, 1 ≤ i → i ≤ (s.length : ℤ) → (i ≤ c ↔ κ (TLA.listNth s i) ≤ X)) :
    ∀ (j : ℤ), 1 ≤ j → j ≤ ↑s.length → ∃ cut, 0 ≤ cut ∧ cut ≤ j - 1 ∧
      (∀ (i : ℤ), 1 ≤ i → i ≤ ↑(ops (TLA.listNth s j)).length →
        kind (TLA.listNth (ops (TLA.listNth s j)) i) = MongoDBData.OpKind.read →
        (∃ j_1, 1 ≤ j_1 ∧ j_1 ≤ ↑(ops (TLA.listNth s j)).length ∧
          (j_1 ≤ i - 1 ∧
            (kind (TLA.listNth (ops (TLA.listNth s j)) j_1) = MongoDBData.OpKind.write ∧
              okey (TLA.listNth (ops (TLA.listNth s j)) j_1) = okey (TLA.listNth (ops (TLA.listNth s j)) i)) ∧
            ∀ (j_2 : ℤ), 1 ≤ j_2 → j_2 ≤ ↑(ops (TLA.listNth s j)).length → j_2 ≤ i - 1 →
              kind (TLA.listNth (ops (TLA.listNth s j)) j_2) = MongoDBData.OpKind.write →
              okey (TLA.listNth (ops (TLA.listNth s j)) j_2) = okey (TLA.listNth (ops (TLA.listNth s j)) i) →
              j_2 ≤ j_1) ∧
          oval (TLA.listNth (ops (TLA.listNth s j)) i) = oval (TLA.listNth (ops (TLA.listNth s j)) j_1)) ∨
        ((∀ (x : ℤ), 1 ≤ x → x ≤ ↑(ops (TLA.listNth s j)).length → x < i →
            kind (TLA.listNth (ops (TLA.listNth s j)) x) = MongoDBData.OpKind.write →
            ¬okey (TLA.listNth (ops (TLA.listNth s j)) x) = okey (TLA.listNth (ops (TLA.listNth s j)) i)) ∧
          ((∀ (x : ℤ), 1 ≤ x → x ≤ cut → ∀ (x_1 : ℤ), 1 ≤ x_1 → x_1 ≤ ↑(ops (TLA.listNth s x)).length →
              kind (TLA.listNth (ops (TLA.listNth s x)) x_1) = MongoDBData.OpKind.write →
              ¬okey (TLA.listNth (ops (TLA.listNth s x)) x_1) = okey (TLA.listNth (ops (TLA.listNth s j)) i)) ∧
            oval (TLA.listNth (ops (TLA.listNth s j)) i) = nov ∨
          ∃ j_1, 1 ≤ j_1 ∧ j_1 ≤ cut ∧
            (∀ (other : ℤ), 1 ≤ other → other ≤ cut → ∀ (x : ℤ), 1 ≤ x →
              x ≤ ↑(ops (TLA.listNth s other)).length →
              kind (TLA.listNth (ops (TLA.listNth s other)) x) = MongoDBData.OpKind.write →
              okey (TLA.listNth (ops (TLA.listNth s other)) x) = okey (TLA.listNth (ops (TLA.listNth s j)) i) →
              other ≤ j_1) ∧
            ∃ i_1, 1 ≤ i_1 ∧ i_1 ≤ ↑(ops (TLA.listNth s j_1)).length ∧
              (i_1 ≤ ↑(ops (TLA.listNth s j_1)).length ∧
                (kind (TLA.listNth (ops (TLA.listNth s j_1)) i_1) = MongoDBData.OpKind.write ∧
                  okey (TLA.listNth (ops (TLA.listNth s j_1)) i_1) = okey (TLA.listNth (ops (TLA.listNth s j)) i)) ∧
                ∀ (j_2 : ℤ), 1 ≤ j_2 → j_2 ≤ ↑(ops (TLA.listNth s j_1)).length →
                  kind (TLA.listNth (ops (TLA.listNth s j_1)) j_2) = MongoDBData.OpKind.write →
                  okey (TLA.listNth (ops (TLA.listNth s j_1)) j_2) = okey (TLA.listNth (ops (TLA.listNth s j)) i) →
                  j_2 ≤ i_1) ∧
              oval (TLA.listNth (ops (TLA.listNth s j)) i) = oval (TLA.listNth (ops (TLA.listNth s j_1)) i_1)))) ∧
      ∀ (earlier : ℤ), cut + 1 ≤ earlier → earlier ≤ j - 1 →
        ∀ (k : K) (x : ℤ), 1 ≤ x → x ≤ ↑(ops (TLA.listNth s earlier)).length →
          kind (TLA.listNth (ops (TLA.listNth s earlier)) x) = MongoDBData.OpKind.write →
          okey (TLA.listNth (ops (TLA.listNth s earlier)) x) = k →
          ∀ (x : ℤ), 1 ≤ x → x ≤ ↑(ops (TLA.listNth s j)).length →
            kind (TLA.listNth (ops (TLA.listNth s j)) x) = MongoDBData.OpKind.write →
            ¬okey (TLA.listNth (ops (TLA.listNth s j)) x) = k := by
  intro j hj1 hj2
  have htne : ¬ ops (TLA.listNth s j) = [] := (hmem _).mpr ⟨j, hj1, hj2, rfl⟩
  have hwr : ∀ (t : Tx) (k : K) (x : ℤ), 1 ≤ x → x ≤ ↑(ops t).length →
      kind (TLA.listNth (ops t) x) = MongoDBData.OpKind.write → okey (TLA.listNth (ops t) x) = k →
      ∃ I, 1 ≤ I ∧ I ≤ ↑(log (catalog k)).length ∧
        ¬lkind (TLA.listNth (log (catalog k)) I) = MongoDBData.LogKind.prepare ∧
        ltxn (TLA.listNth (log (catalog k)) I) = t ∧ has k (ldata (TLA.listNth (log (catalog k)) I)) = true ∧
        κ t = 2 * lts (TLA.listNth (log (catalog k)) I) := by
    intro t k x h1 h2 h3 h4
    obtain ⟨I, hI1, hI2, hI3, hI4, hI5⟩ := h_ops_w_log t k x h1 h2 h3 h4
    have hc := hCT (catalog k) k I hI1 hI2 hI3 hI5
    rw [hI4] at hc
    exact ⟨I, hI1, hI2, hI3, hI4, hI5, by rw [hκD t hc.1, hc.2]⟩
  obtain ⟨c, hc0, hcl, hc⟩ := hcut (2 * RT (TLA.listNth s j))
  have hκj := hκ _ htne
  have hcj : c ≤ j - 1 := by
    by_contra hh
    have := (hc j hj1 hj2).mp (by omega)
    omega
  refine ⟨c, hc0, hcj, ?_, ?_⟩
  · intro i hi1 hi2 hir
    generalize ht : TLA.listNth s j = t at *
    by_cases hA : ∃ J, 1 ≤ J ∧ J ≤ i - 1 ∧ (kind (TLA.listNth (ops t) J) = MongoDBData.OpKind.write ∧
        okey (TLA.listNth (ops t) J) = okey (TLA.listNth (ops t) i))
    · left
      obtain ⟨m, hm1, hm2, hmP, hmax⟩ := si_imax _ _ hA
      refine ⟨m, hm1, by omega, ⟨hm2, hmP, fun j2 h1 _ h3 hw hk => hmax j2 h1 h3 ⟨hw, hk⟩⟩, ?_⟩
      rw [h_ops_local_read t i m hm1 (by omega) hi2 hir hmP.1 hmP.2, h_ops_write_val t m hm1 (by omega) hmP.1]
    · right
      refine ⟨fun x hx1 _ hxi hxw hxk => hA ⟨x, hx1, by omega, hxw, hxk⟩, ?_⟩
      have hv : ¬ oval (TLA.listNth (ops t) i) = tv t := by
        intro h
        obtain ⟨J, hJ1, hJ2, hJ3, hJ4⟩ := h_ops_gamma t i hi1 hi2 hir h
        exact hA ⟨J, hJ1, by omega, hJ3, hJ4⟩
      have hv2 := (h_ops_read_val t _ i hi1 hi2 hir rfl).resolve_left hv
      have hsc := h_ops_cat t i hi1 hi2
      rw [hRT _ _ hsc] at hv2
      generalize hk : okey (TLA.listNth (ops t) i) = k at hv2 ⊢
      have hL := si_lrp (fun n => lrp (log (catalog k)) k (RT t) n)
        (fun I => ¬ lkind (TLA.listNth (log (catalog k)) I) = MongoDBData.LogKind.prepare ∧
          has k (ldata (TLA.listNth (log (catalog k)) I)) = true ∧ lts (TLA.listNth (log (catalog k)) I) ≤ RT t)
        (fun I => lookup (ldata (TLA.listNth (log (catalog k)) I)) k) nov ((log (catalog k)).length : ℤ)
        (h_lrp0 _ _ _)
        (fun I h1 h2 hq => h_hit _ k _ I h1 h2 hq.1 hq.2.1 hq.2.2)
        (fun I h1 h2 hq => h_miss _ k _ I h1 h2 (fun q1 q2 => by
          by_contra hh
          exact hq ⟨q1, q2, by omega⟩))
        (log (catalog k)).length le_rfl
      rcases hL with ⟨hnov, hnone⟩ | ⟨I, hI1, hI2, hQ, hval, hImax⟩
      · left
        refine ⟨fun p hp1 hpc x hx1 hx2 hxw hxk => ?_, hv2.trans hnov⟩
        obtain ⟨b, hb1, hb2, hb3, _, hb5, hb6⟩ := hwr _ k x hx1 hx2 hxw hxk
        have := (hc p hp1 (by omega)).mp hpc
        exact hnone b hb1 hb2 ⟨hb3, hb5, by omega⟩
      · right
        obtain ⟨hq1, hq2, hq3⟩ := hQ
        have hvt : oval (TLA.listNth (ops t) i) = tv (ltxn (TLA.listNth (log (catalog k)) I)) :=
          hv2.trans (hval.trans (h_log_w_val _ k I hI1 hI2 hq1 hq2))
        obtain ⟨x0, hx01, hx02, hx03, hx04⟩ := h_log_w_ops _ k I hI1 hI2 hq1 hq2
        have hcI := hCT _ k I hI1 hI2 hq1 hq2
        have hκs : κ (ltxn (TLA.listNth (log (catalog k)) I)) = 2 * lts (TLA.listNth (log (catalog k)) I) := by
          rw [hκD _ hcI.1, hcI.2]
        obtain ⟨ps, hps1, hps2, hpse⟩ := (hmem (ltxn (TLA.listNth (log (catalog k)) I))).mp (by
          intro h
          rw [h] at hx02
          simp at hx02
          omega)
        have hpsc : ps ≤ c := (hc ps hps1 hps2).mpr (by rw [hpse]; omega)
        refine ⟨ps, hps1, hpsc, ?_, ?_⟩
        · intro o ho1 hoc x hx1 hx2 hxw hxk
          obtain ⟨b, hb1, hb2, hb3, hb4, hb5, hb6⟩ := hwr _ k x hx1 hx2 hxw hxk
          have hκo := (hc o ho1 (by omega)).mp hoc
          have hbI := hImax b hb1 hb2 ⟨hb3, hb5, by omega⟩
          rcases lt_or_eq_of_le hbI with hlt | heq
          · have hk2 := si_kl log lkind lts ltxn ldata has sc snapTs RT CT D h_log_committed h_log_fcw
              h_log_ct_rt hRT hCT (catalog k) k b I hb1 hlt hI2 hb3 hq1 hb5 hq2
            have hCTo := hCT _ k b hb1 hb2 hb3 hb5
            rw [hb4] at hk2 hCTo
            have e1 := hκD _ hCTo.1
            have e2 := hcI.2
            have : κ (TLA.listNth s o) < κ (TLA.listNth s ps) := by
              rw [hpse]
              omega
            exact le_of_lt (hord o ps ho1 (by omega) hps1 hps2 this)
          · subst heq
            have : TLA.listNth s o = TLA.listNth s ps := by rw [hpse, ← hb4]
            exact le_of_eq (hnd o ps ho1 (by omega) hps1 hps2 this)
        · rw [hpse]
          obtain ⟨m, hm1, hm2, hmP, hmax⟩ := si_imax
            (fun x => kind (TLA.listNth (ops (ltxn (TLA.listNth (log (catalog k)) I))) x) = MongoDBData.OpKind.write ∧
              okey (TLA.listNth (ops (ltxn (TLA.listNth (log (catalog k)) I))) x) = k) _
            ⟨x0, hx01, hx02, hx03, hx04⟩
          refine ⟨m, hm1, hm2, ⟨hm2, hmP, fun j2 h1 h2 hw hk => hmax j2 h1 h2 ⟨hw, hk⟩⟩, ?_⟩
          rw [hvt, h_ops_write_val _ m hm1 hm2 hmP.1]
  · intro earlier he1 he2 k x hx1 hx2 hxw hxk y hy1 hy2 hyw hyk
    have hel : earlier ≤ (s.length : ℤ) := by omega
    have he0 : 1 ≤ earlier := by omega
    obtain ⟨b, hb1, hb2, hb3, hb4, hb5, hb6⟩ := hwr _ k x hx1 hx2 hxw hxk
    obtain ⟨a, ha1, ha2, ha3, ha4, ha5, ha6⟩ := hwr _ k y hy1 hy2 hyw hyk
    have hne : ¬ TLA.listNth s earlier = TLA.listNth s j := fun h => by
      have := hnd earlier j he0 hel hj1 hj2 h
      omega
    have hgt : ¬ κ (TLA.listNth s earlier) ≤ 2 * RT (TLA.listNth s j) := fun h => by
      have := (hc earlier he0 hel).mpr h
      omega
    have hle : ¬ κ (TLA.listNth s j) < κ (TLA.listNth s earlier) := fun h => by
      have := hord j earlier hj1 hj2 he0 hel h
      omega
    have hCa := hCT _ k a ha1 ha2 ha3 ha5
    have hCb := hCT _ k b hb1 hb2 hb3 hb5
    rw [ha4] at hCa
    rw [hb4] at hCb
    have e1 := hκD _ hCa.1
    have e2 := hκD _ hCb.1
    rcases lt_trichotomy a b with hab | hab | hab
    · have hk2 := si_kl log lkind lts ltxn ldata has sc snapTs RT CT D h_log_committed h_log_fcw
        h_log_ct_rt hRT hCT (catalog k) k a b ha1 hab hb2 ha3 hb3 ha5 hb5
      rw [ha4, hb4] at hk2
      omega
    · subst hab
      exact hne (hb4.symm.trans ha4)
    · have hk2 := si_kl log lkind lts ltxn ldata has sc snapTs RT CT D h_log_committed h_log_fcw
        h_log_ct_rt hRT hCT (catalog k) k b a hb1 hab ha2 hb3 ha3 hb5 ha5
      rw [ha4, hb4] at hk2
      omega
end

-- Baseline candidate clauses for MongoDB (direct inference).
-- Argument: SnapshotIsolation is derived (one state) from first-order facts about the
-- committed history `ops`, the shard logs, and a finite list of started transactions.
-- The order sorts completed transactions by commit timestamp; the remaining clauses make
-- those facts inductive.

-- ===================== lifecycle (representation) =====================
-- shardTxns mirrors snapActive (Start sets both, Commit/Abort clear both).
invariant [life_txns_active] ∀ S T, shardTxns S T ↔ snapActive S T
-- A transaction is active at most until it commits at a shard.
invariant [life_active_not_committed] ∀ S T, snapActive S T → ¬ snapCommitted S T
-- Commit requires ¬snapAborted; aborts need an active transaction.
invariant [life_committed_not_aborted] ∀ S T, snapCommitted S T → ¬ snapAborted S T
-- A prepared transaction has started (so Start never resets snapPrepared later).
invariant [life_prep_started] ∀ S T, snapPrepared S T → snapActive S T ∨ snapCommitted S T ∨ snapAborted S T
-- Local operations exist only once started.
invariant [life_ops_unstarted] ∀ S T,
  snapActive S T ∨ snapCommitted S T ∨ snapAborted S T ∨ TSeq.len (shardOps S T) = (0 : Int)
-- Snapshot writes exist only once started.
invariant [life_snap_started] ∀ S T K, snapshotHasWrite (snapValues S T) K →
  snapActive S T ∨ snapCommitted S T ∨ snapAborted S T

-- ===================== router =====================
-- components: router
invariant [rt_unique] ∀ R1 R2 T, rTxnReadTs R1 T ≠ noCommitStamp → rTxnReadTs R2 T ≠ noCommitStamp → R1 = R2
-- components: router
invariant [rt_parts_started] ∀ R T, participantsLen (rParticipants R T) ≠ (0 : Int) → rTxnReadTs R T ≠ noCommitStamp
-- components: router
invariant [rt_incommit_parts] ∀ R T, rInCommit R T → participantsLen (rParticipants R T) ≠ (0 : Int)
-- components: router
invariant [rt_catalog] ∀ R K, rCatalog R K = catalog K
-- Every shard that has seen a transaction (or has a request for it) is a participant of its router.
-- components: router
invariant [rt_shard_router] ∀ S T,
  (snapActive S T ∨ snapCommitted S T ∨ snapAborted S T ∨ shardTxnReqs S T ≠ TSeq.empty) →
  ∃ R, rTxnReadTs R T ≠ noCommitStamp ∧ hasParticipant (rParticipants R T) S
-- Requests carry the router's read timestamp.
-- components: router
invariant [rt_req_ts] ∀ S T R (I : Int), 1 ≤ I → I ≤ TSeq.len (shardTxnReqs S T) →
  ¬ isCoordEntry (TSeq.nth (shardTxnReqs S T) I) → rTxnReadTs R T ≠ noCommitStamp →
  reqReadTs (TSeq.nth (shardTxnReqs S T) I) = stampValue (rTxnReadTs R T)
-- Snapshots use the router's read timestamp (same at every shard).
-- components: router
invariant [rt_snap_ts] ∀ S T R, (snapActive S T ∨ snapCommitted S T) → rTxnReadTs R T ≠ noCommitStamp →
  snapTs S T = stampValue (rTxnReadTs R T)
-- Queued requests are coordinator entries exactly when their op is coordCommit
-- (CTI: ShardTxnCoordinateCommit on a non-coordinator request with op coordCommit).
-- components: router, tpc
invariant [rt_req_op] ∀ S T (I : Int), 1 ≤ I → I ≤ TSeq.len (shardTxnReqs S T) →
  (isCoordEntry (TSeq.nth (shardTxnReqs S T) I) ↔ reqOp (TSeq.nth (shardTxnReqs S T) I) = ReqOp.coordCommit)
-- Requests go to the key's shard.
-- components: router
invariant [rt_req_cat] ∀ S T (I : Int), 1 ≤ I → I ≤ TSeq.len (shardTxnReqs S T) →
  ¬ isCoordEntry (TSeq.nth (shardTxnReqs S T) I) → catalog (reqKey (TSeq.nth (shardTxnReqs S T) I)) = S

-- ===================== snapshots =====================
-- components: snap
invariant [snap_val] ∀ S T K, snapshotHasWrite (snapValues S T) K → snapshotAt (snapValues S T) K = txnVersion T
-- The snapshot's written keys are exactly the local writes (while live).
-- components: snap, shardops
invariant [snap_ops] ∀ S T K, snapActive S T → ¬ snapAborted S T →
  (snapshotHasWrite (snapValues S T) K ↔ WritesKey (shardOps S T) K)
-- The snapshot agrees with the current log at the read timestamp unless a prepared
-- transaction committed below it since (then reads go to the log).
-- components: snap, log
invariant [snap_valid] ∀ S T K, snapActive S T → ¬ snapshotHasWrite (snapValues S T) K →
  (snapshotAt (snapValues S T) K = logReadPrefix (log S) K (snapTs S T) (TSeq.len (log S)) ∨ TxnReadFromLog S T K)
-- First committer wins: committed writers of a key a live transaction wrote are below its read timestamp.
-- components: snap, log
invariant [snap_ww_log] ∀ S T K (I : Int), snapActive S T → ¬ snapAborted S T → snapshotHasWrite (snapValues S T) K →
  1 ≤ I → I ≤ TSeq.len (log S) → logKind (TSeq.nth (log S) I) ≠ LogKind.prepare →
  FinMap.has K (logData (TSeq.nth (log S) I)) → logTs (TSeq.nth (log S) I) ≤ snapTs S T
-- At most one active writer per key.
-- components: snap
invariant [snap_ww_excl] ∀ S T1 T2 K, T1 ≠ T2 → snapActive S T1 → snapActive S T2 →
  snapshotHasWrite (snapValues S T1) K → ¬ snapshotHasWrite (snapValues S T2) K
-- components: snap
invariant [snap_prep_gt] ∀ S T, snapActive S T → snapPrepared S T → snapPrepareTs S T > snapTs S T
-- components: snap, log
invariant [snap_prep_log] ∀ S T, snapActive S T → snapPrepared S T →
  ∃ I : Int, 1 ≤ I ∧ I ≤ TSeq.len (log S) ∧ logKind (TSeq.nth (log S) I) = LogKind.prepare ∧
    logTxn (TSeq.nth (log S) I) = T

-- ===================== local (shard) operations =====================
-- components: shardops
invariant [sh_write_val] ∀ S T (I : Int), 1 ≤ I → I ≤ TSeq.len (shardOps S T) →
  operationKind (TSeq.nth (shardOps S T) I) = OpKind.write → operationValue (TSeq.nth (shardOps S T) I) = txnVersion T
-- components: shardops
invariant [sh_cat] ∀ S T (I : Int), 1 ≤ I → I ≤ TSeq.len (shardOps S T) →
  catalog (operationKey (TSeq.nth (shardOps S T) I)) = S
-- A read after a local write of its key returns the transaction's own version.
-- components: shardops
invariant [sh_local_read] ∀ S T (I J : Int), 1 ≤ J → J < I → I ≤ TSeq.len (shardOps S T) →
  operationKind (TSeq.nth (shardOps S T) I) = OpKind.read → operationKind (TSeq.nth (shardOps S T) J) = OpKind.write →
  operationKey (TSeq.nth (shardOps S T) J) = operationKey (TSeq.nth (shardOps S T) I) →
  operationValue (TSeq.nth (shardOps S T) I) = txnVersion T
-- Every read of a live transaction returns its own version or the current log value at its read timestamp.
-- components: shardops, log
invariant [sh_read_val] ∀ S T K (I : Int), snapActive S T → ¬ snapAborted S T → 1 ≤ I → I ≤ TSeq.len (shardOps S T) →
  operationKind (TSeq.nth (shardOps S T) I) = OpKind.read → operationKey (TSeq.nth (shardOps S T) I) = K →
  operationValue (TSeq.nth (shardOps S T) I) = txnVersion T ∨
  operationValue (TSeq.nth (shardOps S T) I) = logReadPrefix (log S) K (snapTs S T) (TSeq.len (log S))
-- A read returning the own version follows a local write of its key.
-- components: shardops
invariant [sh_gamma] ∀ S T (I : Int), 1 ≤ I → I ≤ TSeq.len (shardOps S T) →
  operationKind (TSeq.nth (shardOps S T) I) = OpKind.read → operationValue (TSeq.nth (shardOps S T) I) = txnVersion T →
  ∃ J : Int, 1 ≤ J ∧ J < I ∧ operationKind (TSeq.nth (shardOps S T) J) = OpKind.write ∧
    operationKey (TSeq.nth (shardOps S T) J) = operationKey (TSeq.nth (shardOps S T) I)
-- Prepare conflicts: a prepared writer of a key a live transaction read (from the log) prepared above its read timestamp.
-- components: shardops, snap
invariant [sh_pci] ∀ S T U K (I : Int), T ≠ U → snapActive S T → ¬ snapAborted S T → snapActive S U → snapPrepared S U →
  1 ≤ I → I ≤ TSeq.len (shardOps S T) → operationKind (TSeq.nth (shardOps S T) I) = OpKind.read →
  operationKey (TSeq.nth (shardOps S T) I) = K → operationValue (TSeq.nth (shardOps S T) I) ≠ txnVersion T →
  snapshotHasWrite (snapValues S U) K → snapPrepareTs S U > snapTs S T

-- ===================== logs =====================
-- components: log
invariant [log_committed] ∀ S (I : Int), 1 ≤ I → I ≤ TSeq.len (log S) → logKind (TSeq.nth (log S) I) ≠ LogKind.prepare →
  snapCommitted S (logTxn (TSeq.nth (log S) I))
-- components: log
invariant [log_of_committed] ∀ S T, snapCommitted S T →
  ∃ I : Int, 1 ≤ I ∧ I ≤ TSeq.len (log S) ∧ logKind (TSeq.nth (log S) I) ≠ LogKind.prepare ∧
    logTxn (TSeq.nth (log S) I) = T
-- Commit timestamps exceed the transaction's read timestamp.
-- components: log
invariant [log_ct_rt] ∀ S (I : Int), 1 ≤ I → I ≤ TSeq.len (log S) → logKind (TSeq.nth (log S) I) ≠ LogKind.prepare →
  logTs (TSeq.nth (log S) I) > snapTs S (logTxn (TSeq.nth (log S) I))
-- First committer wins, on the log: an earlier writer of a key is below the later writer's read timestamp.
-- components: log
invariant [log_fcw] ∀ S K (I1 I2 : Int), 1 ≤ I1 → I1 < I2 → I2 ≤ TSeq.len (log S) →
  logKind (TSeq.nth (log S) I1) ≠ LogKind.prepare → logKind (TSeq.nth (log S) I2) ≠ LogKind.prepare →
  FinMap.has K (logData (TSeq.nth (log S) I1)) → FinMap.has K (logData (TSeq.nth (log S) I2)) →
  logTs (TSeq.nth (log S) I1) ≤ snapTs S (logTxn (TSeq.nth (log S) I2))
-- components: log
invariant [log_w_val] ∀ S K (I : Int), 1 ≤ I → I ≤ TSeq.len (log S) → logKind (TSeq.nth (log S) I) ≠ LogKind.prepare →
  FinMap.has K (logData (TSeq.nth (log S) I)) →
  FinMap.lookup (logData (TSeq.nth (log S) I)) K = txnVersion (logTxn (TSeq.nth (log S) I))
-- components: log, ops
invariant [log_w_ops] ∀ S K (I : Int), 1 ≤ I → I ≤ TSeq.len (log S) → logKind (TSeq.nth (log S) I) ≠ LogKind.prepare →
  FinMap.has K (logData (TSeq.nth (log S) I)) → WritesKey (ops (logTxn (TSeq.nth (log S) I))) K
-- components: log
invariant [log_unique] ∀ S (I1 I2 : Int), 1 ≤ I1 → I1 ≤ TSeq.len (log S) → 1 ≤ I2 → I2 ≤ TSeq.len (log S) →
  logKind (TSeq.nth (log S) I1) ≠ LogKind.prepare → logKind (TSeq.nth (log S) I2) ≠ LogKind.prepare →
  logTxn (TSeq.nth (log S) I1) = logTxn (TSeq.nth (log S) I2) → I1 = I2

-- ===================== committed history (ops) =====================
-- components: ops
invariant [ops_write_val] ∀ T (I : Int), 1 ≤ I → I ≤ TSeq.len (ops T) →
  operationKind (TSeq.nth (ops T) I) = OpKind.write → operationValue (TSeq.nth (ops T) I) = txnVersion T
-- components: ops
invariant [ops_cat] ∀ T (I : Int), 1 ≤ I → I ≤ TSeq.len (ops T) →
  snapCommitted (catalog (operationKey (TSeq.nth (ops T) I))) T
-- components: ops
invariant [ops_local_read] ∀ T (I J : Int), 1 ≤ J → J < I → I ≤ TSeq.len (ops T) →
  operationKind (TSeq.nth (ops T) I) = OpKind.read → operationKind (TSeq.nth (ops T) J) = OpKind.write →
  operationKey (TSeq.nth (ops T) J) = operationKey (TSeq.nth (ops T) I) → operationValue (TSeq.nth (ops T) I) = txnVersion T
-- components: ops, log
invariant [ops_read_val] ∀ T K (I : Int), 1 ≤ I → I ≤ TSeq.len (ops T) →
  operationKind (TSeq.nth (ops T) I) = OpKind.read → operationKey (TSeq.nth (ops T) I) = K →
  operationValue (TSeq.nth (ops T) I) = txnVersion T ∨
  operationValue (TSeq.nth (ops T) I) = logReadPrefix (log (catalog K)) K (snapTs (catalog K) T) (TSeq.len (log (catalog K)))
-- components: ops
invariant [ops_gamma] ∀ T (I : Int), 1 ≤ I → I ≤ TSeq.len (ops T) →
  operationKind (TSeq.nth (ops T) I) = OpKind.read → operationValue (TSeq.nth (ops T) I) = txnVersion T →
  ∃ J : Int, 1 ≤ J ∧ J < I ∧ operationKind (TSeq.nth (ops T) J) = OpKind.write ∧
    operationKey (TSeq.nth (ops T) J) = operationKey (TSeq.nth (ops T) I)
-- components: ops, log
invariant [ops_w_log] ∀ T K, WritesKey (ops T) K →
  ∃ I : Int, 1 ≤ I ∧ I ≤ TSeq.len (log (catalog K)) ∧ logKind (TSeq.nth (log (catalog K)) I) ≠ LogKind.prepare ∧
    logTxn (TSeq.nth (log (catalog K)) I) = T ∧ FinMap.has K (logData (TSeq.nth (log (catalog K)) I))
-- components: ops, snap
invariant [ops_pci] ∀ T U K (I : Int), T ≠ U → 1 ≤ I → I ≤ TSeq.len (ops T) →
  operationKind (TSeq.nth (ops T) I) = OpKind.read → operationKey (TSeq.nth (ops T) I) = K →
  operationValue (TSeq.nth (ops T) I) ≠ txnVersion T →
  snapActive (catalog K) U → snapPrepared (catalog K) U → snapshotHasWrite (snapValues (catalog K) U) K →
  snapPrepareTs (catalog K) U > snapTs (catalog K) T
-- Finitely many transactions have started: a history witness.
-- components: fin
invariant [fin_started] ∃ L : txnOrder, ∀ T R, rTxnReadTs R T ≠ noCommitStamp →
  ∃ I : Int, 1 ≤ I ∧ I ≤ TSeq.len L ∧ TSeq.nth L I = T

-- ===================== two-phase commit =====================
-- components: tpc
invariant [tpc_mp_cc] ∀ P T C, msgsPrepare P T C → coordCommitting C T
-- components: tpc
invariant [tpc_mp_part] ∀ P T C, msgsPrepare P T C → hasShard (coordParticipants C T) P
-- components: tpc
invariant [tpc_cc_started] ∀ C T, coordCommitting C T → snapActive C T ∨ snapCommitted C T ∨ snapAborted C T
-- components: tpc
invariant [tpc_cc_unique] ∀ C1 C2 T, coordCommitting C1 T → coordCommitting C2 T → C1 = C2
-- components: tpc
invariant [tpc_creq_no_cc] ∀ S T C (I : Int), 1 ≤ I → I ≤ TSeq.len (shardTxnReqs S T) →
  isCoordEntry (TSeq.nth (shardTxnReqs S T) I) → ¬ coordCommitting C T
-- components: tpc
invariant [tpc_creq_single] ∀ S T (I : Int), 1 ≤ I → I ≤ TSeq.len (shardTxnReqs S T) →
  isCoordEntry (TSeq.nth (shardTxnReqs S T) I) → TSeq.len (shardTxnReqs S T) = (1 : Int)
-- components: tpc
invariant [tpc_creq_unique] ∀ S1 S2 T (I1 I2 : Int), 1 ≤ I1 → I1 ≤ TSeq.len (shardTxnReqs S1 T) →
  1 ≤ I2 → I2 ≤ TSeq.len (shardTxnReqs S2 T) →
  isCoordEntry (TSeq.nth (shardTxnReqs S1 T) I1) → isCoordEntry (TSeq.nth (shardTxnReqs S2 T) I2) → S1 = S2
-- components: tpc, router
invariant [tpc_cc_incommit] ∀ C T R, coordCommitting C T → rTxnReadTs R T ≠ noCommitStamp → rInCommit R T
-- components: tpc, router
invariant [tpc_creq_incommit] ∀ S T R (I : Int), 1 ≤ I → I ≤ TSeq.len (shardTxnReqs S T) →
  isCoordEntry (TSeq.nth (shardTxnReqs S T) I) → rTxnReadTs R T ≠ noCommitStamp → rInCommit R T
-- components: tpc
invariant [tpc_vote_mp] ∀ P T C (X : Int), FinSet.mem X (voteMessages P T C) → msgsPrepare P T C
-- components: tpc
invariant [tpc_vote_prep] ∀ P T C (X : Int), FinSet.mem X (voteMessages P T C) → snapPrepared P T
-- components: tpc
invariant [tpc_vote_val] ∀ P T C (X : Int), FinSet.mem X (voteMessages P T C) → X = snapPrepareTs P T
-- components: tpc
invariant [tpc_cvote_prep] ∀ C T P (X : Int), FinSet.mem X (coordVotes C T P) → snapPrepared P T
-- components: tpc
invariant [tpc_cvote_val] ∀ C T P (X : Int), FinSet.mem X (coordVotes C T P) → X = snapPrepareTs P T
-- components: tpc
invariant [tpc_cvote_cc] ∀ C T P (X : Int), FinSet.mem X (coordVotes C T P) → coordCommitting C T
-- components: tpc
invariant [tpc_maxvote] ∀ C T P0 (X0 : Int), FinSet.mem X0 (coordVotes C T P0) →
  ∃ P, ∃ X : Int, FinSet.mem X (coordVotes C T P) ∧ ∀ P2 (X2 : Int), FinSet.mem X2 (coordVotes C T P2) → X2 ≤ X
-- components: tpc
invariant [tpc_cm_cc] ∀ P T M, FinSet.mem M (commitMessages P T) → M ≠ noCommitStamp → ∃ C, coordCommitting C T
-- components: tpc
invariant [tpc_cm_max] ∀ P T M C P2, FinSet.mem M (commitMessages P T) → M ≠ noCommitStamp → coordCommitting C T →
  hasShard (coordParticipants C T) P2 → snapPrepareTs P2 T ≤ stampValue M
-- components: tpc
invariant [tpc_cm_att] ∀ P T M C, FinSet.mem M (commitMessages P T) → M ≠ noCommitStamp → coordCommitting C T →
  ∃ P2, hasShard (coordParticipants C T) P2 ∧ snapPrepareTs P2 T = stampValue M
-- components: tpc
invariant [tpc_creq_nocm] ∀ S T P M (I : Int), 1 ≤ I → I ≤ TSeq.len (shardTxnReqs S T) →
  isCoordEntry (TSeq.nth (shardTxnReqs S T) I) → ¬ FinSet.mem M (commitMessages P T)
-- components: tpc
invariant [tpc_dec_prep] ∀ P T M C P2, FinSet.mem M (commitMessages P T) → coordCommitting C T →
  hasShard (coordParticipants C T) P2 → snapPrepared P2 T
-- components: tpc, log
invariant [tpc_dur_prep] ∀ S C P2 (I : Int), 1 ≤ I → I ≤ TSeq.len (log S) →
  logKind (TSeq.nth (log S) I) = LogKind.commitDurable → coordCommitting C (logTxn (TSeq.nth (log S) I)) →
  hasShard (coordParticipants C (logTxn (TSeq.nth (log S) I))) P2 → snapPrepared P2 (logTxn (TSeq.nth (log S) I))
-- components: tpc, log
invariant [tpc_dur_cc] ∀ S (I : Int), 1 ≤ I → I ≤ TSeq.len (log S) →
  logKind (TSeq.nth (log S) I) = LogKind.commitDurable → ∃ C, coordCommitting C (logTxn (TSeq.nth (log S) I))
-- components: tpc, log
invariant [tpc_dur_max] ∀ S C P2 (I : Int), 1 ≤ I → I ≤ TSeq.len (log S) →
  logKind (TSeq.nth (log S) I) = LogKind.commitDurable → coordCommitting C (logTxn (TSeq.nth (log S) I)) →
  hasShard (coordParticipants C (logTxn (TSeq.nth (log S) I))) P2 →
  snapPrepareTs P2 (logTxn (TSeq.nth (log S) I)) ≤ logTs (TSeq.nth (log S) I)
-- components: tpc, log
invariant [tpc_dur_att] ∀ S C (I : Int), 1 ≤ I → I ≤ TSeq.len (log S) →
  logKind (TSeq.nth (log S) I) = LogKind.commitDurable → coordCommitting C (logTxn (TSeq.nth (log S) I)) →
  ∃ P2, hasShard (coordParticipants C (logTxn (TSeq.nth (log S) I))) P2 ∧
    snapPrepareTs P2 (logTxn (TSeq.nth (log S) I)) = logTs (TSeq.nth (log S) I)

-- ===================== commit paths =====================
-- components: paths, router
invariant [path_cm_router] ∀ P T M, FinSet.mem M (commitMessages P T) → ∃ R, rTxnReadTs R T ≠ noCommitStamp
-- components: paths, router
invariant [path_cm_incommit] ∀ P T M R, FinSet.mem M (commitMessages P T) → rTxnReadTs R T ≠ noCommitStamp → rInCommit R T
-- components: paths, router, log
invariant [path_log_incommit] ∀ S R (I : Int), 1 ≤ I → I ≤ TSeq.len (log S) →
  logKind (TSeq.nth (log S) I) ≠ LogKind.prepare →
  rTxnReadTs R (logTxn (TSeq.nth (log S) I)) ≠ noCommitStamp → rInCommit R (logTxn (TSeq.nth (log S) I))
-- Untimestamped commit messages come from the single-shard or read-only router paths,
-- or (a coordinator's noValueTs case) go to prepared shards.
-- components: paths, router
invariant [path_nc] ∀ S T R, FinSet.mem noCommitStamp (commitMessages S T) → rTxnReadTs R T ≠ noCommitStamp →
  (participantsLen (rParticipants R T) = (1 : Int) ∧ participantShard (rParticipants R T) (1 : Int) = S) ∨
  (∀ I : Int, 1 ≤ I → I ≤ participantsLen (rParticipants R T) →
    participantOps (rParticipants R T) I = OpSet.singleton ReqOp.read) ∨
  snapPrepared S T
-- components: paths, router
invariant [path_req_write] ∀ S T R (I : Int), 1 ≤ I → I ≤ TSeq.len (shardTxnReqs S T) →
  ¬ isCoordEntry (TSeq.nth (shardTxnReqs S T) I) → reqOp (TSeq.nth (shardTxnReqs S T) I) = ReqOp.write →
  rTxnReadTs R T ≠ noCommitStamp →
  ∃ J : Int, 1 ≤ J ∧ J ≤ participantsLen (rParticipants R T) ∧ participantShard (rParticipants R T) J = S ∧
    (participantOps (rParticipants R T) J).hasWrite = true
-- components: paths, router, snap
invariant [path_snap_write] ∀ S T K R, snapshotHasWrite (snapValues S T) K → rTxnReadTs R T ≠ noCommitStamp →
  ∃ J : Int, 1 ≤ J ∧ J ≤ participantsLen (rParticipants R T) ∧ participantShard (rParticipants R T) J = S ∧
    (participantOps (rParticipants R T) J).hasWrite = true
-- An untimestamped commit entry with writes belongs to a single-shard transaction.
-- components: paths, router, log
invariant [path_ck_ss] ∀ S K R (I : Int), 1 ≤ I → I ≤ TSeq.len (log S) →
  logKind (TSeq.nth (log S) I) = LogKind.commit → FinMap.has K (logData (TSeq.nth (log S) I)) →
  rTxnReadTs R (logTxn (TSeq.nth (log S) I)) ≠ noCommitStamp →
  participantsLen (rParticipants R (logTxn (TSeq.nth (log S) I))) = (1 : Int) ∧
  participantShard (rParticipants R (logTxn (TSeq.nth (log S) I))) (1 : Int) = S

-- ===================== theory facts (derived from the assumptions alone) =====================
-- Appending to a log does not change its read prefixes (induction on the prefix length).
invariant [lrp_append] ∀ (L : logSeq) (X : logEntry) (K : key) (TS I : Int), 0 ≤ I → I ≤ TSeq.len L →
  logReadPrefix (TSeq.append L X) K TS I = logReadPrefix L K TS I
derive [lrp_append] from []
-- A read prefix is the initial value or the value of some qualifying committed entry.
invariant [lrp_val] ∀ (L : logSeq) (K : key) (TS I : Int), 0 ≤ I → I ≤ TSeq.len L →
  logReadPrefix L K TS I = noVersion ∨
  ∃ J : Int, 1 ≤ J ∧ J ≤ I ∧ logKind (TSeq.nth L J) ≠ LogKind.prepare ∧ FinMap.has K (logData (TSeq.nth L J)) ∧
    logTs (TSeq.nth L J) ≤ TS ∧ logReadPrefix L K TS I = FinMap.lookup (logData (TSeq.nth L J)) K
derive [lrp_val] from []

-- The candidate-timestamp set of each shard has a maximum (finitely many active transactions).
-- components: log, snap
invariant [maxex] ∀ S, ∃ M : Int,
  ((∃ I : Int, 1 ≤ I ∧ I ≤ TSeq.len (log S) ∧ logTs (TSeq.nth (log S) I) = M) ∨
    (∃ T, (if snapActive S T then snapTs S T else (0 : Int)) = M)) ∧
  ∀ Y : Int, ((∃ I : Int, 1 ≤ I ∧ I ≤ TSeq.len (log S) ∧ logTs (TSeq.nth (log S) I) = Y) ∨
    (∃ T, (if snapActive S T then snapTs S T else (0 : Int)) = Y)) → Y ≤ M
derive [maxex] from [fin_started, rt_shard_router]

-- Data-carrying commit entries of one transaction share a timestamp (2PC common timestamp).
-- components: log
invariant [log_ct] ∀ S1 S2 K1 K2 (I1 I2 : Int), 1 ≤ I1 → I1 ≤ TSeq.len (log S1) → 1 ≤ I2 → I2 ≤ TSeq.len (log S2) →
  logKind (TSeq.nth (log S1) I1) ≠ LogKind.prepare → logKind (TSeq.nth (log S2) I2) ≠ LogKind.prepare →
  logTxn (TSeq.nth (log S1) I1) = logTxn (TSeq.nth (log S2) I2) →
  FinMap.has K1 (logData (TSeq.nth (log S1) I1)) → FinMap.has K2 (logData (TSeq.nth (log S2) I2)) →
  logTs (TSeq.nth (log S1) I1) = logTs (TSeq.nth (log S2) I2)
derive [log_ct] from [tpc_dur_cc, tpc_dur_max, tpc_dur_att, tpc_cc_unique, path_ck_ss, log_committed, log_unique,
  rt_shard_router, rt_unique]

-- ===================== the safety property =====================
-- SnapshotIsolation follows in one state: sort the completed transactions by commit
-- timestamp (writers) / read timestamp (read-only).
derive [SnapshotIsolation] from [fin_started, rt_shard_router, rt_snap_ts, rt_unique, ops_write_val, ops_local_read,
  ops_read_val, ops_gamma, ops_cat, ops_w_log, log_committed, log_ct_rt, log_fcw, log_w_val, log_w_ops, log_ct]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem lrp_val_derived (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (txid : Type) [txid_dec_eq : DecidableEq.{1} txid]
    [txid_inhabited : Inhabited.{1} txid] (router : Type) [router_dec_eq : DecidableEq.{1} router]
    [router_inhabited : Inhabited.{1} router] (shard : Type) [shard_dec_eq : DecidableEq.{1} shard]
    [shard_inhabited : Inhabited.{1} shard] (operation : Type) [operation_dec_eq : DecidableEq.{1} operation]
    [operation_inhabited : Inhabited.{1} operation] (commitStamp : Type)
    [commitStamp_dec_eq : DecidableEq.{1} commitStamp] [commitStamp_inhabited : Inhabited.{1} commitStamp]
    (versionValue : Type) [versionValue_dec_eq : DecidableEq.{1} versionValue]
    [versionValue_inhabited : Inhabited.{1} versionValue] (participantSeq : Type)
    [participantSeq_dec_eq : DecidableEq.{1} participantSeq] [participantSeq_inhabited : Inhabited.{1} participantSeq]
    (request : Type) [request_dec_eq : DecidableEq.{1} request] [request_inhabited : Inhabited.{1} request]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (writeMap : Type) [writeMap_dec_eq : DecidableEq.{1} writeMap] [writeMap_inhabited : Inhabited.{1} writeMap]
    (snapshotMap : Type) [snapshotMap_dec_eq : DecidableEq.{1} snapshotMap]
    [snapshotMap_inhabited : Inhabited.{1} snapshotMap] [writes : TLA.FinMap key versionValue writeMap] (status : Type)
    [status_dec_eq : DecidableEq.{1} status] [status_inhabited : Inhabited.{1} status]
    [status_Enum : @status_EnumClass status] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory key txid router shard operation (List operation) commitStamp (List txid) versionValue participantSeq
          (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap (Finset Int)
          (Finset commitStamp) status)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq router_inhabited
          shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited (List operation)
          (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub
          th) →
        (@lrp_val ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq router_inhabited
          shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited (List operation)
          (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named (assumptions := [log_read_zero, log_read_hit, log_read_miss])
  intro h0 hI
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  induction m with
  | zero => left; simp only [Nat.cast_zero]; exact h_log_read_zero L K TS
  | succ n ih =>
    have hc : ((n+1:ℕ):ℤ) = (n:ℤ)+1 := by omega
    rw [hc] at hI ⊢
    have ih := ih (by omega) (by omega)
    have hn1 : 1 ≤ (n:ℤ) + 1 := by omega
    have hn2 : (n:ℤ) + 1 ≤ (L.length : ℤ) := hI
    by_cases hit : ¬th.logKind (listNth L ((n:ℤ)+1)) = LogKind.prepare ∧ FinMap.has K (th.logData (listNth L ((n:ℤ)+1))) = true ∧ th.logTs (listNth L ((n:ℤ)+1)) ≤ TS
    · obtain ⟨a, b, c⟩ := hit
      right
      exact ⟨(n:ℤ)+1, hn1, le_refl _, a, b, c, h_log_read_hit L K TS ((n:ℤ)+1) hn1 hn2 a b c⟩
    · have m : (¬th.logKind (listNth L ((n:ℤ)+1)) = LogKind.prepare → FinMap.has K (th.logData (listNth L ((n:ℤ)+1))) = true → TS < th.logTs (listNth L ((n:ℤ)+1))) := by
        intro a b
        by_contra hc
        exact hit ⟨a, b, by omega⟩
      have e := h_log_read_miss L K TS ((n:ℤ)+1) hn1 hn2 m
      simp only [add_sub_cancel_right] at e
      rw [e]
      rcases ih with h | ⟨J, h1, h2, h3, h4, h5, h6⟩
      · left; exact h
      · right; exact ⟨J, h1, by omega, h3, h4, h5, h6⟩

@[veil]
theorem lrp_append_derived (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (txid : Type) [txid_dec_eq : DecidableEq.{1} txid]
    [txid_inhabited : Inhabited.{1} txid] (router : Type) [router_dec_eq : DecidableEq.{1} router]
    [router_inhabited : Inhabited.{1} router] (shard : Type) [shard_dec_eq : DecidableEq.{1} shard]
    [shard_inhabited : Inhabited.{1} shard] (operation : Type) [operation_dec_eq : DecidableEq.{1} operation]
    [operation_inhabited : Inhabited.{1} operation] (commitStamp : Type)
    [commitStamp_dec_eq : DecidableEq.{1} commitStamp] [commitStamp_inhabited : Inhabited.{1} commitStamp]
    (versionValue : Type) [versionValue_dec_eq : DecidableEq.{1} versionValue]
    [versionValue_inhabited : Inhabited.{1} versionValue] (participantSeq : Type)
    [participantSeq_dec_eq : DecidableEq.{1} participantSeq] [participantSeq_inhabited : Inhabited.{1} participantSeq]
    (request : Type) [request_dec_eq : DecidableEq.{1} request] [request_inhabited : Inhabited.{1} request]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (writeMap : Type) [writeMap_dec_eq : DecidableEq.{1} writeMap] [writeMap_inhabited : Inhabited.{1} writeMap]
    (snapshotMap : Type) [snapshotMap_dec_eq : DecidableEq.{1} snapshotMap]
    [snapshotMap_inhabited : Inhabited.{1} snapshotMap] [writes : TLA.FinMap key versionValue writeMap] (status : Type)
    [status_dec_eq : DecidableEq.{1} status] [status_inhabited : Inhabited.{1} status]
    [status_Enum : @status_EnumClass status] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory key txid router shard operation (List operation) commitStamp (List txid) versionValue participantSeq
          (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap (Finset Int)
          (Finset commitStamp) status)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq router_inhabited
          shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited (List operation)
          (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub
          th) →
        (@lrp_append ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named (assumptions := [log_read_zero, log_read_hit, log_read_miss, log_append_before, log_append_length])
  intro h0 hI
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  induction m with
  | zero => simp only [Nat.cast_zero]; rw [h_log_read_zero, h_log_read_zero]
  | succ n ih =>
    have hc : ((n+1:ℕ):ℤ) = (n:ℤ)+1 := by omega
    rw [hc] at hI ⊢
    have ih := ih (by omega) (by omega)
    have hlen : ((L ++ [X]).length : ℤ) = L.length + 1 := by simp
    have hn1 : 1 ≤ (n:ℤ) + 1 := by omega
    have hn2 : (n:ℤ) + 1 ≤ (L.length : ℤ) := hI
    have he := h_log_append_before L X ((n:ℤ)+1) hn1 hn2
    by_cases hit : ¬th.logKind (listNth L ((n:ℤ)+1)) = LogKind.prepare ∧ FinMap.has K (th.logData (listNth L ((n:ℤ)+1))) = true ∧ th.logTs (listNth L ((n:ℤ)+1)) ≤ TS
    · obtain ⟨a, b, c⟩ := hit
      rw [h_log_read_hit L K TS ((n:ℤ)+1) hn1 hn2 a b c]
      rw [h_log_read_hit (L ++ [X]) K TS ((n:ℤ)+1) hn1 (by omega) (by rw [he]; exact a) (by rw [he]; exact b) (by rw [he]; exact c), he]
    · have m : (¬th.logKind (listNth L ((n:ℤ)+1)) = LogKind.prepare → FinMap.has K (th.logData (listNth L ((n:ℤ)+1))) = true → TS < th.logTs (listNth L ((n:ℤ)+1))) := by
        intro a b
        by_contra hc
        exact hit ⟨a, b, by omega⟩
      rw [h_log_read_miss L K TS ((n:ℤ)+1) hn1 hn2 m]
      rw [h_log_read_miss (L ++ [X]) K TS ((n:ℤ)+1) hn1 (by omega) (by rw [he]; exact m)]
      simpa using ih

@[veil]
theorem maxex_derived (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (txid : Type) [txid_dec_eq : DecidableEq.{1} txid]
    [txid_inhabited : Inhabited.{1} txid] (router : Type) [router_dec_eq : DecidableEq.{1} router]
    [router_inhabited : Inhabited.{1} router] (shard : Type) [shard_dec_eq : DecidableEq.{1} shard]
    [shard_inhabited : Inhabited.{1} shard] (operation : Type) [operation_dec_eq : DecidableEq.{1} operation]
    [operation_inhabited : Inhabited.{1} operation] (commitStamp : Type)
    [commitStamp_dec_eq : DecidableEq.{1} commitStamp] [commitStamp_inhabited : Inhabited.{1} commitStamp]
    (versionValue : Type) [versionValue_dec_eq : DecidableEq.{1} versionValue]
    [versionValue_inhabited : Inhabited.{1} versionValue] (participantSeq : Type)
    [participantSeq_dec_eq : DecidableEq.{1} participantSeq] [participantSeq_inhabited : Inhabited.{1} participantSeq]
    (request : Type) [request_dec_eq : DecidableEq.{1} request] [request_inhabited : Inhabited.{1} request]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (writeMap : Type) [writeMap_dec_eq : DecidableEq.{1} writeMap] [writeMap_inhabited : Inhabited.{1} writeMap]
    (snapshotMap : Type) [snapshotMap_dec_eq : DecidableEq.{1} snapshotMap]
    [snapshotMap_inhabited : Inhabited.{1} snapshotMap] [writes : TLA.FinMap key versionValue writeMap] (status : Type)
    [status_dec_eq : DecidableEq.{1} status] [status_inhabited : Inhabited.{1} status]
    [status_Enum : @status_EnumClass status] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory key txid router shard operation (List operation) commitStamp (List txid) versionValue participantSeq
          (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap (Finset Int)
          (Finset commitStamp) status)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq router_inhabited
          shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited (List operation)
          (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub
          th) →
        (@fin_started ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
            router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
            (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
            (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
            (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
            (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
            participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
            (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
            (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
            (List request) (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
            (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
            (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
            snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
            (@_root_.MongoDB.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB.proof_inst.timestampSet_inhabited)
            (Finset commitStamp) (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
            (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
            (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
            (@_root_.MongoDB.proof_inst.timestampMembers)
            (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
            (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
            (@_root_.MongoDB.proof_inst.rq request request_inhabited)
            (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
            (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
            (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
            χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@rt_shard_router ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
              router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
              (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
              (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
              commitStamp_inhabited (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
              (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
              versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
              (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
              (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
              (List request) (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
              (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
              (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
              (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
              snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
              (@_root_.MongoDB.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB.proof_inst.timestampSet_inhabited)
              (Finset commitStamp) (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
              (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
              (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
              (@_root_.MongoDB.proof_inst.timestampMembers)
              (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
              (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
              (@_root_.MongoDB.proof_inst.rq request request_inhabited)
              (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
              (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
              (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
              χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@maxex ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
              router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
              (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
              (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
              commitStamp_inhabited (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
              (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
              versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
              (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
              (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
              (List request) (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
              (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
              (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
              (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
              snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
              (@_root_.MongoDB.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB.proof_inst.timestampSet_inhabited)
              (Finset commitStamp) (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
              (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
              (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
              (@_root_.MongoDB.proof_inst.timestampMembers)
              (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
              (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
              (@_root_.MongoDB.proof_inst.rq request request_inhabited)
              (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
              (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
              (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
              χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [fin_started, rt_shard_router]
  obtain ⟨L, hL⟩ := h_fin_started
  apply maxex_fin_max _ ((st.log S).map th.logTs ++ L.map (fun t => if st.snapActive S t = true then st.snapTs S t else 0) ++ [0])
  · rintro Y (⟨I, h1, h2, h3⟩ | ⟨T, hT⟩)
    · have := maxex_nth_mem (st.log S) I h1 h2
      have := List.mem_map_of_mem (f := th.logTs) this
      rw [h3] at this
      simp [this]
    · by_cases hA : st.snapActive S T = true
      · obtain ⟨R, hR, -⟩ := h_rt_shard_router S T (Or.inl hA)
        obtain ⟨I, h1, h2, h3⟩ := hL T R hR
        have h5 := maxex_nth_mem L I h1 h2
        rw [h3] at h5
        have h6 := List.mem_map_of_mem (f := fun t => if st.snapActive S t = true then st.snapTs S t else 0) h5
        have h8 : Y = (if st.snapActive S T = true then st.snapTs S T else 0) := by
          simp [hA] at hT ⊢
          omega
        have h7 : Y ∈ List.map (fun t => if st.snapActive S t = true then st.snapTs S t else 0) L := by
          rw [h8]; exact h6
        simp only [List.mem_append]
        exact Or.inl (Or.inr h7)
      · simp [hA] at hT
        simp [← hT]
  · exact ⟨_, Or.inr ⟨default, rfl⟩⟩

@[veil]
theorem RouterTxnStart_fin_started (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (txid : Type) [txid_dec_eq : DecidableEq.{1} txid]
    [txid_inhabited : Inhabited.{1} txid] (router : Type) [router_dec_eq : DecidableEq.{1} router]
    [router_inhabited : Inhabited.{1} router] (shard : Type) [shard_dec_eq : DecidableEq.{1} shard]
    [shard_inhabited : Inhabited.{1} shard] (operation : Type) [operation_dec_eq : DecidableEq.{1} operation]
    [operation_inhabited : Inhabited.{1} operation] (commitStamp : Type)
    [commitStamp_dec_eq : DecidableEq.{1} commitStamp] [commitStamp_inhabited : Inhabited.{1} commitStamp]
    (versionValue : Type) [versionValue_dec_eq : DecidableEq.{1} versionValue]
    [versionValue_inhabited : Inhabited.{1} versionValue] (participantSeq : Type)
    [participantSeq_dec_eq : DecidableEq.{1} participantSeq] [participantSeq_inhabited : Inhabited.{1} participantSeq]
    (request : Type) [request_dec_eq : DecidableEq.{1} request] [request_inhabited : Inhabited.{1} request]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (writeMap : Type) [writeMap_dec_eq : DecidableEq.{1} writeMap] [writeMap_inhabited : Inhabited.{1} writeMap]
    (snapshotMap : Type) [snapshotMap_dec_eq : DecidableEq.{1} snapshotMap]
    [snapshotMap_inhabited : Inhabited.{1} snapshotMap] [writes : TLA.FinMap key versionValue writeMap] (status : Type)
    [status_dec_eq : DecidableEq.{1} status] [status_inhabited : Inhabited.{1} status]
    [status_Enum : @status_EnumClass status] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory key txid router shard operation (List operation) commitStamp (List txid) versionValue participantSeq
          (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap (Finset Int)
          (Finset commitStamp) status)
        ρ]
    [RouterTxnStart_dec_0 :
      veil_delta%
        @MongoDB.RouterTxnStart._veil_dec_type_0 txid key router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ χ_rep] :
    ∀ (r : router) (tid : txid),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@RouterTxnStart.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub RouterTxnStart_dec_0 r tid)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@fin_started ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [fin_started]
  intro ha hs
  obtain ⟨L, hL⟩ := h_fin_started
  refine ⟨L ++ [tid], ?_⟩
  intro T R hne
  by_cases h : r = R ∧ tid = T
  · obtain ⟨rfl, rfl⟩ := h
    refine ⟨(L.length : ℤ) + 1, by omega, by simp, wl_nth_last L tid⟩
  · have hne' : ¬ st.rTxnReadTs R T = th.noCommitStamp := by
      simpa [h] using hne
    obtain ⟨I, h1, h2, h3⟩ := hL T R hne'
    refine ⟨I, h1, by simp; omega, ?_⟩
    rw [wl_nth_append_left L [tid] I h1 h2]; exact h3

@[veil]
theorem ShardTxnPrepare_sh_pci (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (txid : Type) [txid_dec_eq : DecidableEq.{1} txid]
    [txid_inhabited : Inhabited.{1} txid] (router : Type) [router_dec_eq : DecidableEq.{1} router]
    [router_inhabited : Inhabited.{1} router] (shard : Type) [shard_dec_eq : DecidableEq.{1} shard]
    [shard_inhabited : Inhabited.{1} shard] (operation : Type) [operation_dec_eq : DecidableEq.{1} operation]
    [operation_inhabited : Inhabited.{1} operation] (commitStamp : Type)
    [commitStamp_dec_eq : DecidableEq.{1} commitStamp] [commitStamp_inhabited : Inhabited.{1} commitStamp]
    (versionValue : Type) [versionValue_dec_eq : DecidableEq.{1} versionValue]
    [versionValue_inhabited : Inhabited.{1} versionValue] (participantSeq : Type)
    [participantSeq_dec_eq : DecidableEq.{1} participantSeq] [participantSeq_inhabited : Inhabited.{1} participantSeq]
    (request : Type) [request_dec_eq : DecidableEq.{1} request] [request_inhabited : Inhabited.{1} request]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (writeMap : Type) [writeMap_dec_eq : DecidableEq.{1} writeMap] [writeMap_inhabited : Inhabited.{1} writeMap]
    (snapshotMap : Type) [snapshotMap_dec_eq : DecidableEq.{1} snapshotMap]
    [snapshotMap_inhabited : Inhabited.{1} snapshotMap] [writes : TLA.FinMap key versionValue writeMap] (status : Type)
    [status_dec_eq : DecidableEq.{1} status] [status_inhabited : Inhabited.{1} status]
    [status_Enum : @status_EnumClass status] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory key txid router shard operation (List operation) commitStamp (List txid) versionValue participantSeq
          (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap (Finset Int)
          (Finset commitStamp) status)
        ρ]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited) χ_rep]
    [ShardTxnPrepare_dec_1 :
      veil_delta%
        @MongoDB.ShardTxnPrepare._veil_dec_type_1 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnPrepare.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub ShardTxnPrepare_dec_0 ShardTxnPrepare_dec_1 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@sh_pci ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq router_inhabited
          shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited (List operation)
          (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [sh_pci, maxex]
  intro _ _ _ _ mx hmx _ _ _ _ ma _ _ S T U K I hTU hTa hTab hUa hUp h1 h2 h3 h4 h5 h6
  have hle := pick_max (fun y => (∃ i, 1 ≤ i ∧ i ≤ ((st.log s).length:ℤ) ∧ th.logTs (listNth (st.log s) i) = y) ∨ ∃ t, (if st.snapActive s t = true then st.snapTs s t else 0) = y) mx th.emptyMaxChoice (by convert h_maxex s) (by convert hmx)
  by_cases hc : s = S ∧ tid = U
  · obtain ⟨rfl, rfl⟩ := hc
    rw [if_pos ⟨rfl, rfl⟩]
    have := hle (st.snapTs s T) (Or.inr ⟨T, by simp [hTa]⟩)
    omega
  · rw [if_neg hc]
    exact h_sh_pci S T U K I hTU hTa hTab hUa (hUp (fun hs htu => hc ⟨hs, htu⟩)) h1 h2 h3 h4 h5 h6

@[veil]
theorem RouterTxnOp_path_req_write (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (txid : Type) [txid_dec_eq : DecidableEq.{1} txid]
    [txid_inhabited : Inhabited.{1} txid] (router : Type) [router_dec_eq : DecidableEq.{1} router]
    [router_inhabited : Inhabited.{1} router] (shard : Type) [shard_dec_eq : DecidableEq.{1} shard]
    [shard_inhabited : Inhabited.{1} shard] (operation : Type) [operation_dec_eq : DecidableEq.{1} operation]
    [operation_inhabited : Inhabited.{1} operation] (commitStamp : Type)
    [commitStamp_dec_eq : DecidableEq.{1} commitStamp] [commitStamp_inhabited : Inhabited.{1} commitStamp]
    (versionValue : Type) [versionValue_dec_eq : DecidableEq.{1} versionValue]
    [versionValue_inhabited : Inhabited.{1} versionValue] (participantSeq : Type)
    [participantSeq_dec_eq : DecidableEq.{1} participantSeq] [participantSeq_inhabited : Inhabited.{1} participantSeq]
    (request : Type) [request_dec_eq : DecidableEq.{1} request] [request_inhabited : Inhabited.{1} request]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (writeMap : Type) [writeMap_dec_eq : DecidableEq.{1} writeMap] [writeMap_inhabited : Inhabited.{1} writeMap]
    (snapshotMap : Type) [snapshotMap_dec_eq : DecidableEq.{1} snapshotMap]
    [snapshotMap_inhabited : Inhabited.{1} snapshotMap] [writes : TLA.FinMap key versionValue writeMap] (status : Type)
    [status_dec_eq : DecidableEq.{1} status] [status_inhabited : Inhabited.{1} status]
    [status_Enum : @status_EnumClass status] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory key txid router shard operation (List operation) commitStamp (List txid) versionValue participantSeq
          (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap (Finset Int)
          (Finset commitStamp) status)
        ρ]
    [RouterTxnOp_dec_0 :
      veil_delta%
        @MongoDB.RouterTxnOp._veil_dec_type_0 txid χ shard key router operation (List operation) commitStamp (List txid)
          versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
          (Finset Int) (Finset commitStamp) status χ_rep] :
    ∀ (r : router) (s : shard) (tid : txid) (k : key) (op : ReqOp),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@RouterTxnOp.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub RouterTxnOp_dec_0 r s tid k op)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@path_req_write ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [path_req_write, rt_unique] (assumptions := [has_participant, participants_length_nonneg, participants_update_length, participants_update_shard, participants_update_ops, participants_update_last, request_fields])
  intro hop _ _ hts _ hreq0 S T R I hI1 hI2 hcoord hwr hR
  have hnew : op = ReqOp.write → ∃ J, 1 ≤ J ∧ J ≤ th.participantsLen (th.updateParticipants (st.rParticipants r tid) s op) ∧ th.participantShard (th.updateParticipants (st.rParticipants r tid) s op) J = s ∧ (th.participantOps (th.updateParticipants (st.rParticipants r tid) s op) J).hasWrite = true := by
    intro hw
    subst hw
    by_cases hh : th.hasParticipant (st.rParticipants r tid) s = true
    · obtain ⟨i, hi1, hi2, hi3⟩ := (h_has_participant _ _).1 hh
      refine ⟨i, hi1, ?_, ?_, ?_⟩
      · rw [h_participants_update_length]; simp [hh]; omega
      · rw [h_participants_update_shard _ _ _ _ hi1 hi2]; exact hi3
      · rw [h_participants_update_ops _ _ _ _ hi1 hi2]; simp [hi3]; exact wl_insert_write _
    · have hh' : th.hasParticipant (st.rParticipants r tid) s = false := by simpa using hh
      obtain ⟨h1, h2⟩ := h_participants_update_last _ _ ReqOp.write hh'
      refine ⟨th.participantsLen (st.rParticipants r tid) + 1, ?_, ?_, h1, ?_⟩
      · have := h_participants_length_nonneg (st.rParticipants r tid)
        omega
      · rw [h_participants_update_length]; simp [hh']
      · rw [h2]; exact wl_singleton_write
  have hold : ∀ S J, 1 ≤ J → J ≤ th.participantsLen (st.rParticipants r tid) → th.participantShard (st.rParticipants r tid) J = S → (th.participantOps (st.rParticipants r tid) J).hasWrite = true → ∃ J, 1 ≤ J ∧ J ≤ th.participantsLen (th.updateParticipants (st.rParticipants r tid) s op) ∧ th.participantShard (th.updateParticipants (st.rParticipants r tid) s op) J = S ∧ (th.participantOps (th.updateParticipants (st.rParticipants r tid) s op) J).hasWrite = true := by
    intro S J hJ1 hJ2 hJ3 hJ4
    refine ⟨J, hJ1, ?_, ?_, ?_⟩
    · rw [h_participants_update_length]; split <;> omega
    · rw [h_participants_update_shard _ _ _ _ hJ1 hJ2]; exact hJ3
    · rw [h_participants_update_ops _ _ _ _ hJ1 hJ2]; split
      · exact wl_insert_hasWrite _ _ hJ4
      · exact hJ4
  have hrf : ∀ c f ts, th.reqOp (th.makeRequest k op s c f ts) = op := by
    intro c f ts
    obtain ⟨⟨a, b⟩, c', d⟩ := h_request_fields k op s
    cases c <;> cases f
    exacts [(a ts).2.2.1, (b ts).2.2.1, (c' ts).2.2.1, (d ts).2.2.1]
  have h1 : ∀ x : request, listNth [x] 1 = x := by
    intro x
    have := wl_nth_last ([] : List request) x
    simpa using this
  by_cases hc : s = S ∧ tid = T
  · obtain ⟨hs, ht⟩ := hc
    subst hs
    subst ht
    have hrR : r = R := h_rt_unique r R tid hts hR
    subst hrR
    simp only [and_self, if_true, hreq0, List.nil_append] at hI2 hcoord hwr ⊢
    have hI : I = 1 := by simp at hI2; omega
    subst hI
    rw [h1, hrf] at hwr
    exact hnew hwr
  · rw [if_neg hc] at hI2 hcoord hwr
    obtain ⟨J, hJ1, hJ2, hJ3, hJ4⟩ := h_path_req_write S T R I hI1 hI2 hcoord hwr hR
    by_cases hrt : r = R ∧ tid = T
    · obtain ⟨rfl, rfl⟩ := hrt
      rw [if_pos ⟨rfl, rfl⟩]
      exact hold S J hJ1 hJ2 hJ3 hJ4
    · rw [if_neg hrt]
      exact ⟨J, hJ1, hJ2, hJ3, hJ4⟩

@[veil]
theorem ShardTxnPrepare_ops_pci (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (txid : Type) [txid_dec_eq : DecidableEq.{1} txid]
    [txid_inhabited : Inhabited.{1} txid] (router : Type) [router_dec_eq : DecidableEq.{1} router]
    [router_inhabited : Inhabited.{1} router] (shard : Type) [shard_dec_eq : DecidableEq.{1} shard]
    [shard_inhabited : Inhabited.{1} shard] (operation : Type) [operation_dec_eq : DecidableEq.{1} operation]
    [operation_inhabited : Inhabited.{1} operation] (commitStamp : Type)
    [commitStamp_dec_eq : DecidableEq.{1} commitStamp] [commitStamp_inhabited : Inhabited.{1} commitStamp]
    (versionValue : Type) [versionValue_dec_eq : DecidableEq.{1} versionValue]
    [versionValue_inhabited : Inhabited.{1} versionValue] (participantSeq : Type)
    [participantSeq_dec_eq : DecidableEq.{1} participantSeq] [participantSeq_inhabited : Inhabited.{1} participantSeq]
    (request : Type) [request_dec_eq : DecidableEq.{1} request] [request_inhabited : Inhabited.{1} request]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (writeMap : Type) [writeMap_dec_eq : DecidableEq.{1} writeMap] [writeMap_inhabited : Inhabited.{1} writeMap]
    (snapshotMap : Type) [snapshotMap_dec_eq : DecidableEq.{1} snapshotMap]
    [snapshotMap_inhabited : Inhabited.{1} snapshotMap] [writes : TLA.FinMap key versionValue writeMap] (status : Type)
    [status_dec_eq : DecidableEq.{1} status] [status_inhabited : Inhabited.{1} status]
    [status_Enum : @status_EnumClass status] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory key txid router shard operation (List operation) commitStamp (List txid) versionValue participantSeq
          (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap (Finset Int)
          (Finset commitStamp) status)
        ρ]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited) χ_rep]
    [ShardTxnPrepare_dec_1 :
      veil_delta%
        @MongoDB.ShardTxnPrepare._veil_dec_type_1 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnPrepare.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub ShardTxnPrepare_dec_0 ShardTxnPrepare_dec_1 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@ops_pci ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq router_inhabited
          shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited (List operation)
          (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ops_pci, maxex, ops_cat, log_of_committed, log_ct_rt]
  intro _ _ _ _ mx hmx _ _ _ _ ma _ _ T U K I hTU h1 h2 h3 h4 h5 hUa hUp h6
  have hle := pick_max (fun y => (∃ i, 1 ≤ i ∧ i ≤ ((st.log s).length:ℤ) ∧ th.logTs (listNth (st.log s) i) = y) ∨ ∃ t, (if st.snapActive s t = true then st.snapTs s t else 0) = y) mx th.emptyMaxChoice (by convert h_maxex s) (by convert hmx)
  by_cases hc : s = st.catalog K ∧ tid = U
  · rw [if_pos hc]
    have hcat : st.catalog K = s := hc.1.symm
    have hc1 := h_ops_cat T I h1 h2
    rw [h4, hcat] at hc1
    obtain ⟨J, hJ1, hJ2, hJ3, hJ4⟩ := h_log_of_committed s T hc1
    have hct := h_log_ct_rt s J hJ1 hJ2 hJ3
    rw [hJ4] at hct
    have := hle (th.logTs (listNth (st.log s) J)) (Or.inl ⟨J, hJ1, hJ2, rfl⟩)
    rw [hcat]
    omega
  · rw [if_neg hc]
    exact h_ops_pci T U K I hTU h1 h2 h3 h4 h5 hUa (hUp (fun hs htu => hc ⟨hs, htu⟩)) h6

@[veil]
theorem RouterTxnOp_path_snap_write (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (txid : Type) [txid_dec_eq : DecidableEq.{1} txid]
    [txid_inhabited : Inhabited.{1} txid] (router : Type) [router_dec_eq : DecidableEq.{1} router]
    [router_inhabited : Inhabited.{1} router] (shard : Type) [shard_dec_eq : DecidableEq.{1} shard]
    [shard_inhabited : Inhabited.{1} shard] (operation : Type) [operation_dec_eq : DecidableEq.{1} operation]
    [operation_inhabited : Inhabited.{1} operation] (commitStamp : Type)
    [commitStamp_dec_eq : DecidableEq.{1} commitStamp] [commitStamp_inhabited : Inhabited.{1} commitStamp]
    (versionValue : Type) [versionValue_dec_eq : DecidableEq.{1} versionValue]
    [versionValue_inhabited : Inhabited.{1} versionValue] (participantSeq : Type)
    [participantSeq_dec_eq : DecidableEq.{1} participantSeq] [participantSeq_inhabited : Inhabited.{1} participantSeq]
    (request : Type) [request_dec_eq : DecidableEq.{1} request] [request_inhabited : Inhabited.{1} request]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (writeMap : Type) [writeMap_dec_eq : DecidableEq.{1} writeMap] [writeMap_inhabited : Inhabited.{1} writeMap]
    (snapshotMap : Type) [snapshotMap_dec_eq : DecidableEq.{1} snapshotMap]
    [snapshotMap_inhabited : Inhabited.{1} snapshotMap] [writes : TLA.FinMap key versionValue writeMap] (status : Type)
    [status_dec_eq : DecidableEq.{1} status] [status_inhabited : Inhabited.{1} status]
    [status_Enum : @status_EnumClass status] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory key txid router shard operation (List operation) commitStamp (List txid) versionValue participantSeq
          (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap (Finset Int)
          (Finset commitStamp) status)
        ρ]
    [RouterTxnOp_dec_0 :
      veil_delta%
        @MongoDB.RouterTxnOp._veil_dec_type_0 txid χ shard key router operation (List operation) commitStamp (List txid)
          versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
          (Finset Int) (Finset commitStamp) status χ_rep] :
    ∀ (r : router) (s : shard) (tid : txid) (k : key) (op : ReqOp),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@RouterTxnOp.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub RouterTxnOp_dec_0 r s tid k op)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@path_snap_write ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [path_snap_write] (assumptions := [participants_update_length, participants_update_shard, participants_update_ops])
  intro hop _ _ hts _ hreq0 S T K R hs hR
  obtain ⟨J, hJ1, hJ2, hJ3, hJ4⟩ := h_path_snap_write S T K R hs hR
  by_cases hrt : r = R ∧ tid = T
  · obtain ⟨rfl, rfl⟩ := hrt
    rw [if_pos ⟨rfl, rfl⟩]
    refine ⟨J, hJ1, ?_, ?_, ?_⟩
    · rw [h_participants_update_length]; split <;> omega
    · rw [h_participants_update_shard _ _ _ _ hJ1 hJ2]; exact hJ3
    · rw [h_participants_update_ops _ _ _ _ hJ1 hJ2]; split
      · exact wl_insert_hasWrite _ _ hJ4
      · exact hJ4
  · rw [if_neg hrt]
    exact ⟨J, hJ1, hJ2, hJ3, hJ4⟩

@[veil]
theorem ShardTxnRead_sh_gamma (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (txid : Type) [txid_dec_eq : DecidableEq.{1} txid]
    [txid_inhabited : Inhabited.{1} txid] (router : Type) [router_dec_eq : DecidableEq.{1} router]
    [router_inhabited : Inhabited.{1} router] (shard : Type) [shard_dec_eq : DecidableEq.{1} shard]
    [shard_inhabited : Inhabited.{1} shard] (operation : Type) [operation_dec_eq : DecidableEq.{1} operation]
    [operation_inhabited : Inhabited.{1} operation] (commitStamp : Type)
    [commitStamp_dec_eq : DecidableEq.{1} commitStamp] [commitStamp_inhabited : Inhabited.{1} commitStamp]
    (versionValue : Type) [versionValue_dec_eq : DecidableEq.{1} versionValue]
    [versionValue_inhabited : Inhabited.{1} versionValue] (participantSeq : Type)
    [participantSeq_dec_eq : DecidableEq.{1} participantSeq] [participantSeq_inhabited : Inhabited.{1} participantSeq]
    (request : Type) [request_dec_eq : DecidableEq.{1} request] [request_inhabited : Inhabited.{1} request]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (writeMap : Type) [writeMap_dec_eq : DecidableEq.{1} writeMap] [writeMap_inhabited : Inhabited.{1} writeMap]
    (snapshotMap : Type) [snapshotMap_dec_eq : DecidableEq.{1} snapshotMap]
    [snapshotMap_inhabited : Inhabited.{1} snapshotMap] [writes : TLA.FinMap key versionValue writeMap] (status : Type)
    [status_dec_eq : DecidableEq.{1} status] [status_inhabited : Inhabited.{1} status]
    [status_Enum : @status_EnumClass status] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory key txid router shard operation (List operation) commitStamp (List txid) versionValue participantSeq
          (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap (Finset Int)
          (Finset commitStamp) status)
        ρ]
    [ShardTxnRead_dec_0 :
      veil_delta%
        @MongoDB.ShardTxnRead._veil_dec_type_0 shard txid key router operation (List operation) commitStamp (List txid)
          versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
          (Finset Int) (Finset commitStamp) status χ χ_rep]
    [ShardTxnRead_dec_1 :
      veil_delta%
        @MongoDB.ShardTxnRead._veil_dec_type_1 shard txid key router operation (List operation) commitStamp (List txid)
          versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
          (Finset Int) (Finset commitStamp) status χ (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited) χ_rep
          writes] :
    ∀ (s : shard) (tid : txid) (k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnRead.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub ShardTxnRead_dec_0 ShardTxnRead_dec_1 s tid k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@sh_gamma ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [sh_gamma, lrp_val, log_w_val, log_committed, life_active_not_committed, snap_valid, snap_ops] (assumptions := [version_injective, version_disjoint, op_append_length, op_append_before, op_append_last, operation_fields])
  intro hreq htxns hprep hop hcoord hkey hact hnp hab
  have hlog : v = th.logReadPrefix (st.log s) k (st.snapTs s tid) ↑(st.log s).length → v = th.txnVersion tid → False := by
    intro hv hvt
    rcases h_lrp_val (st.log s) k (st.snapTs s tid) (↑(st.log s).length) (Int.natCast_nonneg _) le_rfl with h | ⟨J, h1, h2, h3, h4, h5, h6⟩
    · exact h_version_disjoint tid (hvt ▸ hv ▸ h)
    · have e1 := h_log_w_val s k J h1 h2 h3 h4
      have e2 : th.logTxn (listNth (st.log s) J) = tid := by
        apply h_version_injective
        rw [← e1, ← h6, ← hv, hvt]
      have e3 := h_log_committed s J h1 h2 h3
      rw [e2] at e3
      have e4 := h_life_active_not_committed s tid hact
      rw [e3] at e4
      exact absurd e4 (by decide)
  have fin : (v = th.txnVersion tid → ∃ J, 1 ≤ J ∧ J ≤ ↑(st.shardOps s tid).length ∧ th.operationKind (listNth (st.shardOps s tid) J) = OpKind.write ∧ th.operationKey (listNth (st.shardOps s tid) J) = k) →
      ∀ (S : shard) (T : txid) (I : ℤ), 1 ≤ I →
        I ≤ ↑(if s = S ∧ tid = T then st.shardOps s tid ++ [th.makeOperation OpKind.read k v] else st.shardOps S T).length →
        th.operationKind (listNth (if s = S ∧ tid = T then st.shardOps s tid ++ [th.makeOperation OpKind.read k v] else st.shardOps S T) I) = OpKind.read →
        th.operationValue (listNth (if s = S ∧ tid = T then st.shardOps s tid ++ [th.makeOperation OpKind.read k v] else st.shardOps S T) I) = th.txnVersion T →
        ∃ J, 1 ≤ J ∧ J < I ∧ th.operationKind (listNth (if s = S ∧ tid = T then st.shardOps s tid ++ [th.makeOperation OpKind.read k v] else st.shardOps S T) J) = OpKind.write ∧
          th.operationKey (listNth (if s = S ∧ tid = T then st.shardOps s tid ++ [th.makeOperation OpKind.read k v] else st.shardOps S T) J) = th.operationKey (listNth (if s = S ∧ tid = T then st.shardOps s tid ++ [th.makeOperation OpKind.read k v] else st.shardOps S T) I) := by
    intro hw S T I hI1 hI2 hk hv'
    by_cases hc : s = S ∧ tid = T
    · obtain ⟨rfl, rfl⟩ := hc
      simp only [and_self, if_true] at hI2 hk hv' ⊢
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hI2
      by_cases hI : I ≤ ↑(st.shardOps s tid).length
      · rw [wl_nth_append_left _ _ I hI1 hI] at hk hv' ⊢
        obtain ⟨J, hJ1, hJ2, hJ3, hJ4⟩ := h_sh_gamma s tid I hI1 hI hk hv'
        refine ⟨J, hJ1, hJ2, ?_, ?_⟩
        · rw [wl_nth_append_left _ _ J hJ1 (by omega)]; exact hJ3
        · rw [wl_nth_append_left _ _ J hJ1 (by omega)]; exact hJ4
      · have hI' : I = ↑(st.shardOps s tid).length + 1 := by omega
        subst hI'
        rw [wl_nth_last] at hk hv' ⊢
        have hvv : v = th.txnVersion tid := by
          rw [(h_operation_fields _ _ _).2.2] at hv'; exact hv'
        obtain ⟨J, hJ1, hJ2, hJ3, hJ4⟩ := hw hvv
        refine ⟨J, hJ1, by omega, ?_, ?_⟩
        · rw [wl_nth_append_left _ _ J hJ1 hJ2]; exact hJ3
        · rw [wl_nth_append_left _ _ J hJ1 hJ2, (h_operation_fields _ _ _).2.1]; exact hJ4
    · simp only [if_neg hc] at hI2 hk hv' ⊢
      exact h_sh_gamma S T I hI1 hI2 hk hv'
  split
  · intro hv _
    have hfin := fin (fun hvt => (hlog hv hvt).elim)
    split <;> intro _ <;> exact hfin
  · rename_i hcond
    intro hv _
    have hw : v = th.txnVersion tid → ∃ J, 1 ≤ J ∧ J ≤ ↑(st.shardOps s tid).length ∧ th.operationKind (listNth (st.shardOps s tid) J) = OpKind.write ∧ th.operationKey (listNth (st.shardOps s tid) J) = k := by
      intro hvt
      by_cases hws : th.snapshotHasWrite (st.snapValues s tid) k = true
      · exact ((h_snap_ops s tid k hact hab).1 hws)
      · have hws' : th.snapshotHasWrite (st.snapValues s tid) k = false := by simpa using hws
        rcases h_snap_valid s tid k hact hws' with h | ⟨i, hne, hi1, hi2, x, hx1, hx2, hkp, hnp', htx, hts, hhas, _⟩
        · exact (hlog (hv.trans h) hvt).elim
        · exact (hcond ⟨th.logTxn (listNth (st.log s) i), hne, i, hi1, hi2, x, hx1, hx2, hkp, rfl, hnp', htx, hts, hhas, by simp [hws']⟩).elim
    have hfin := fin hw
    split <;> intro _ <;> exact hfin

@[veil]
theorem ShardTxnPrepare_snap_valid (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (txid : Type) [txid_dec_eq : DecidableEq.{1} txid]
    [txid_inhabited : Inhabited.{1} txid] (router : Type) [router_dec_eq : DecidableEq.{1} router]
    [router_inhabited : Inhabited.{1} router] (shard : Type) [shard_dec_eq : DecidableEq.{1} shard]
    [shard_inhabited : Inhabited.{1} shard] (operation : Type) [operation_dec_eq : DecidableEq.{1} operation]
    [operation_inhabited : Inhabited.{1} operation] (commitStamp : Type)
    [commitStamp_dec_eq : DecidableEq.{1} commitStamp] [commitStamp_inhabited : Inhabited.{1} commitStamp]
    (versionValue : Type) [versionValue_dec_eq : DecidableEq.{1} versionValue]
    [versionValue_inhabited : Inhabited.{1} versionValue] (participantSeq : Type)
    [participantSeq_dec_eq : DecidableEq.{1} participantSeq] [participantSeq_inhabited : Inhabited.{1} participantSeq]
    (request : Type) [request_dec_eq : DecidableEq.{1} request] [request_inhabited : Inhabited.{1} request]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (writeMap : Type) [writeMap_dec_eq : DecidableEq.{1} writeMap] [writeMap_inhabited : Inhabited.{1} writeMap]
    (snapshotMap : Type) [snapshotMap_dec_eq : DecidableEq.{1} snapshotMap]
    [snapshotMap_inhabited : Inhabited.{1} snapshotMap] [writes : TLA.FinMap key versionValue writeMap] (status : Type)
    [status_dec_eq : DecidableEq.{1} status] [status_inhabited : Inhabited.{1} status]
    [status_Enum : @status_EnumClass status] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory key txid router shard operation (List operation) commitStamp (List txid) versionValue participantSeq
          (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap (Finset Int)
          (Finset commitStamp) status)
        ρ]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited) χ_rep]
    [ShardTxnPrepare_dec_1 :
      veil_delta%
        @MongoDB.ShardTxnPrepare._veil_dec_type_1 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnPrepare.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub ShardTxnPrepare_dec_0 ShardTxnPrepare_dec_1 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@snap_valid ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [snap_valid, lrp_append] (assumptions := [log_read_miss, prepare_fields])
  intro _ _ _ _ mx hmx _ _ _ _ ma _ _ S T K hTa hnw
  by_cases hc : s = S
  · subst hc
    simp only [if_true]
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    rcases h_snap_valid s T K hTa hnw with h | ⟨i, hA, hi1, hi2, x, hx1, hx2, hk1, hk2, ht, hts, hhas, hnw'⟩
    · left
      have hm := h_log_read_miss (st.log s ++ [th.makePrepare (mx+1) tid]) K (st.snapTs s T) (((st.log s).length : ℤ) + 1) (by omega) (by simp)
        (fun hk => absurd (by rw [pk_nth_append_last]; exact (h_prepare_fields _ _).1) hk)
      rw [h]
      rw [hm, add_sub_cancel_right, h_lrp_append _ _ _ _ _ (Int.natCast_nonneg _) le_rfl]
    · right
      have e1 := pk_nth_append_left (st.log s) (th.makePrepare (mx+1) tid) i hi1 hi2
      have e2 := pk_nth_append_left (st.log s) (th.makePrepare (mx+1) tid) x hx1 hx2
      refine ⟨i, ?_, hi1, by omega, x, hx1, by omega, ?_, ?_, ?_, ?_, ?_, hnw'⟩
      · rw [e1]; exact hA
      · rw [e1]; exact hk1
      · rw [e2]; exact hk2
      · rw [e2, e1]; exact ht
      · rw [e2]; exact hts
      · rw [e2]; exact hhas
  · simp only [hc, if_false]
    exact h_snap_valid S T K hTa hnw

@[veil]
theorem ShardTxnCommit_ops_gamma (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (txid : Type) [txid_dec_eq : DecidableEq.{1} txid]
    [txid_inhabited : Inhabited.{1} txid] (router : Type) [router_dec_eq : DecidableEq.{1} router]
    [router_inhabited : Inhabited.{1} router] (shard : Type) [shard_dec_eq : DecidableEq.{1} shard]
    [shard_inhabited : Inhabited.{1} shard] (operation : Type) [operation_dec_eq : DecidableEq.{1} operation]
    [operation_inhabited : Inhabited.{1} operation] (commitStamp : Type)
    [commitStamp_dec_eq : DecidableEq.{1} commitStamp] [commitStamp_inhabited : Inhabited.{1} commitStamp]
    (versionValue : Type) [versionValue_dec_eq : DecidableEq.{1} versionValue]
    [versionValue_inhabited : Inhabited.{1} versionValue] (participantSeq : Type)
    [participantSeq_dec_eq : DecidableEq.{1} participantSeq] [participantSeq_inhabited : Inhabited.{1} participantSeq]
    (request : Type) [request_dec_eq : DecidableEq.{1} request] [request_inhabited : Inhabited.{1} request]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (writeMap : Type) [writeMap_dec_eq : DecidableEq.{1} writeMap] [writeMap_inhabited : Inhabited.{1} writeMap]
    (snapshotMap : Type) [snapshotMap_dec_eq : DecidableEq.{1} snapshotMap]
    [snapshotMap_inhabited : Inhabited.{1} snapshotMap] [writes : TLA.FinMap key versionValue writeMap] (status : Type)
    [status_dec_eq : DecidableEq.{1} status] [status_inhabited : Inhabited.{1} status]
    [status_Enum : @status_EnumClass status] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory key txid router shard operation (List operation) commitStamp (List txid) versionValue participantSeq
          (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap (Finset Int)
          (Finset commitStamp) status)
        ρ]
    [ShardTxnCommit_dec_0 :
      veil_delta%
        @MongoDB.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited) χ_rep]
    [ShardTxnCommit_dec_3 :
      veil_delta%
        @MongoDB.ShardTxnCommit._veil_dec_type_3 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 ShardTxnCommit_dec_3 s
          tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@ops_gamma ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ops_gamma, sh_gamma] (assumptions := [op_concat_length, op_concat_left, op_concat_right, op_length_nonneg])
  have core : ∀ (T : txid) (I : ℤ), 1 ≤ I →
      I ≤ ↑(if tid = T then st.ops tid ++ st.shardOps s tid else st.ops T).length →
      th.operationKind (listNth (if tid = T then st.ops tid ++ st.shardOps s tid else st.ops T) I) = OpKind.read →
      th.operationValue (listNth (if tid = T then st.ops tid ++ st.shardOps s tid else st.ops T) I) = th.txnVersion T →
      ∃ J, 1 ≤ J ∧ J < I ∧ th.operationKind (listNth (if tid = T then st.ops tid ++ st.shardOps s tid else st.ops T) J) = OpKind.write ∧
        th.operationKey (listNth (if tid = T then st.ops tid ++ st.shardOps s tid else st.ops T) J) = th.operationKey (listNth (if tid = T then st.ops tid ++ st.shardOps s tid else st.ops T) I) := by
    intro T I hI1 hI2 hk hv
    by_cases hc : tid = T
    · subst hc
      simp only [if_true] at hI2 hk hv ⊢
      simp only [List.length_append, Nat.cast_add] at hI2
      by_cases hI : I ≤ ↑(st.ops tid).length
      · rw [h_op_concat_left _ _ I hI1 hI] at hk hv ⊢
        obtain ⟨J, hJ1, hJ2, hJ3, hJ4⟩ := h_ops_gamma tid I hI1 hI hk hv
        refine ⟨J, hJ1, hJ2, ?_, ?_⟩
        · rw [h_op_concat_left _ _ J hJ1 (by omega)]; exact hJ3
        · rw [h_op_concat_left _ _ J hJ1 (by omega)]; exact hJ4
      · rw [h_op_concat_right _ _ I (by omega) (by simpa using hI2)] at hk hv ⊢
        obtain ⟨J, hJ1, hJ2, hJ3, hJ4⟩ := h_sh_gamma s tid (I - ↑(st.ops tid).length) (by omega) (by omega) hk hv
        refine ⟨J + ↑(st.ops tid).length, by omega, by omega, ?_, ?_⟩
        · rw [h_op_concat_right _ _ (J + ↑(st.ops tid).length) (by omega) (by omega)]
          have e : J + ↑(st.ops tid).length - ↑(st.ops tid).length = J := by omega
          rw [e]; exact hJ3
        · rw [h_op_concat_right _ _ (J + ↑(st.ops tid).length) (by omega) (by omega)]
          have e : J + ↑(st.ops tid).length - ↑(st.ops tid).length = J := by omega
          rw [e]; exact hJ4
    · simp only [if_neg hc] at hI2 hk hv ⊢
      exact h_ops_gamma T I hI1 hI2 hk hv
  intro _ a _
  split
  · intro _ _ _ _ _ _ _; exact core
  · intro _ _ _ _ _ _; exact core

@[veil]
theorem ShardTxnCommit_log_ct_rt (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (txid : Type) [txid_dec_eq : DecidableEq.{1} txid]
    [txid_inhabited : Inhabited.{1} txid] (router : Type) [router_dec_eq : DecidableEq.{1} router]
    [router_inhabited : Inhabited.{1} router] (shard : Type) [shard_dec_eq : DecidableEq.{1} shard]
    [shard_inhabited : Inhabited.{1} shard] (operation : Type) [operation_dec_eq : DecidableEq.{1} operation]
    [operation_inhabited : Inhabited.{1} operation] (commitStamp : Type)
    [commitStamp_dec_eq : DecidableEq.{1} commitStamp] [commitStamp_inhabited : Inhabited.{1} commitStamp]
    (versionValue : Type) [versionValue_dec_eq : DecidableEq.{1} versionValue]
    [versionValue_inhabited : Inhabited.{1} versionValue] (participantSeq : Type)
    [participantSeq_dec_eq : DecidableEq.{1} participantSeq] [participantSeq_inhabited : Inhabited.{1} participantSeq]
    (request : Type) [request_dec_eq : DecidableEq.{1} request] [request_inhabited : Inhabited.{1} request]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (writeMap : Type) [writeMap_dec_eq : DecidableEq.{1} writeMap] [writeMap_inhabited : Inhabited.{1} writeMap]
    (snapshotMap : Type) [snapshotMap_dec_eq : DecidableEq.{1} snapshotMap]
    [snapshotMap_inhabited : Inhabited.{1} snapshotMap] [writes : TLA.FinMap key versionValue writeMap] (status : Type)
    [status_dec_eq : DecidableEq.{1} status] [status_inhabited : Inhabited.{1} status]
    [status_Enum : @status_EnumClass status] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory key txid router shard operation (List operation) commitStamp (List txid) versionValue participantSeq
          (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap (Finset Int)
          (Finset commitStamp) status)
        ρ]
    [ShardTxnCommit_dec_0 :
      veil_delta%
        @MongoDB.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited) χ_rep]
    [ShardTxnCommit_dec_3 :
      veil_delta%
        @MongoDB.ShardTxnCommit._veil_dec_type_3 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 ShardTxnCommit_dec_3 s
          tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@log_ct_rt ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [log_ct_rt, maxex, snap_prep_gt] (assumptions := [commit_fields, durable_commit_fields])
  intro _ a _
  by_cases ha0 : a = th.noCommitStamp
  · simp only [ha0, if_true]
    intro mx hmx _ hact _ _ _ S I h1 h2 h3
    have hle := pick_max (fun y => (∃ i, 1 ≤ i ∧ i ≤ ((st.log s).length:ℤ) ∧ th.logTs (listNth (st.log s) i) = y) ∨ ∃ t, (if st.snapActive s t = true then st.snapTs s t else 0) = y) mx th.emptyMaxChoice (by convert h_maxex s) (by convert hmx)
    by_cases hS : s = S
    · subst hS
      simp only [if_true] at h2 h3 ⊢
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at h2 h3 ⊢
      by_cases hI : I ≤ ((st.log s).length : ℤ)
      · rw [pk_nth_append_left _ _ I h1 hI] at h3 ⊢
        exact h_log_ct_rt s I h1 hI h3
      · have hI' : I = ((st.log s).length : ℤ) + 1 := by omega
        subst hI'
        rw [pk_nth_append_last]
        obtain ⟨_, f2, f3, _⟩ := h_commit_fields (th.snapshotWrites (st.snapValues s tid)) (mx + 1) tid
        rw [f2, f3]
        have := hle (st.snapTs s tid) (Or.inr ⟨tid, by simp [hact]⟩)
        omega
    · simp only [hS, if_false] at h2 h3 ⊢
      exact h_log_ct_rt S I h1 h2 h3
  · simp only [ha0, if_false]
    intro _ hact hprep _ hge _ S I h1 h2 h3
    by_cases hS : s = S
    · subst hS
      simp only [if_true] at h2 h3 ⊢
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at h2 h3 ⊢
      by_cases hI : I ≤ ((st.log s).length : ℤ)
      · rw [pk_nth_append_left _ _ I h1 hI] at h3 ⊢
        exact h_log_ct_rt s I h1 hI h3
      · have hI' : I = ((st.log s).length : ℤ) + 1 := by omega
        subst hI'
        rw [pk_nth_append_last]
        obtain ⟨_, f2, f3, _⟩ := h_durable_commit_fields (th.snapshotWrites (st.snapValues s tid)) (th.stampValue a) tid (th.stampValue a)
        rw [f2, f3]
        have := h_snap_prep_gt s tid hact hprep
        omega
    · simp only [hS, if_false] at h2 h3 ⊢
      exact h_log_ct_rt S I h1 h2 h3

@[veil]
theorem ShardTxnCommit_log_w_ops (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (txid : Type) [txid_dec_eq : DecidableEq.{1} txid]
    [txid_inhabited : Inhabited.{1} txid] (router : Type) [router_dec_eq : DecidableEq.{1} router]
    [router_inhabited : Inhabited.{1} router] (shard : Type) [shard_dec_eq : DecidableEq.{1} shard]
    [shard_inhabited : Inhabited.{1} shard] (operation : Type) [operation_dec_eq : DecidableEq.{1} operation]
    [operation_inhabited : Inhabited.{1} operation] (commitStamp : Type)
    [commitStamp_dec_eq : DecidableEq.{1} commitStamp] [commitStamp_inhabited : Inhabited.{1} commitStamp]
    (versionValue : Type) [versionValue_dec_eq : DecidableEq.{1} versionValue]
    [versionValue_inhabited : Inhabited.{1} versionValue] (participantSeq : Type)
    [participantSeq_dec_eq : DecidableEq.{1} participantSeq] [participantSeq_inhabited : Inhabited.{1} participantSeq]
    (request : Type) [request_dec_eq : DecidableEq.{1} request] [request_inhabited : Inhabited.{1} request]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (writeMap : Type) [writeMap_dec_eq : DecidableEq.{1} writeMap] [writeMap_inhabited : Inhabited.{1} writeMap]
    (snapshotMap : Type) [snapshotMap_dec_eq : DecidableEq.{1} snapshotMap]
    [snapshotMap_inhabited : Inhabited.{1} snapshotMap] [writes : TLA.FinMap key versionValue writeMap] (status : Type)
    [status_dec_eq : DecidableEq.{1} status] [status_inhabited : Inhabited.{1} status]
    [status_Enum : @status_EnumClass status] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory key txid router shard operation (List operation) commitStamp (List txid) versionValue participantSeq
          (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap (Finset Int)
          (Finset commitStamp) status)
        ρ]
    [ShardTxnCommit_dec_0 :
      veil_delta%
        @MongoDB.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited) χ_rep]
    [ShardTxnCommit_dec_3 :
      veil_delta%
        @MongoDB.ShardTxnCommit._veil_dec_type_3 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 ShardTxnCommit_dec_3 s
          tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@log_w_ops ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [log_w_ops, snap_ops, life_active_not_committed] (assumptions := [log_append_length, log_append_before, log_append_last, op_concat_length, op_concat_left, op_concat_right, commit_fields, durable_commit_fields, snapshot_writes_domain])
  have old : ∀ (S : shard) (K : key) (I : ℤ), 1 ≤ I → I ≤ ↑(st.log S).length →
      ¬th.logKind (listNth (st.log S) I) = LogKind.prepare →
      FinMap.has K (th.logData (listNth (st.log S) I)) = true →
      ∃ i, 1 ≤ i ∧ i ≤ ↑(if tid = th.logTxn (listNth (st.log S) I) then st.ops tid ++ st.shardOps s tid else st.ops (th.logTxn (listNth (st.log S) I))).length ∧
        th.operationKind (listNth (if tid = th.logTxn (listNth (st.log S) I) then st.ops tid ++ st.shardOps s tid else st.ops (th.logTxn (listNth (st.log S) I))) i) = OpKind.write ∧
        th.operationKey (listNth (if tid = th.logTxn (listNth (st.log S) I) then st.ops tid ++ st.shardOps s tid else st.ops (th.logTxn (listNth (st.log S) I))) i) = K := by
    intro S K I hI1 hI2 hk hh
    obtain ⟨i, hi1, hi2, hi3, hi4⟩ := h_log_w_ops S K I hI1 hI2 hk hh
    by_cases ht : tid = th.logTxn (listNth (st.log S) I)
    · rw [if_pos ht]
      rw [← ht] at hi2 hi3 hi4
      refine ⟨i, hi1, by simp; omega, ?_, ?_⟩
      · rw [h_op_concat_left _ _ i hi1 hi2]; exact hi3
      · rw [h_op_concat_left _ _ i hi1 hi2]; exact hi4
    · rw [if_neg ht]
      exact ⟨i, hi1, hi2, hi3, hi4⟩
  have core : ∀ e : logEntry, ¬th.logKind e = LogKind.prepare → th.logTxn e = tid →
      th.logData e = th.snapshotWrites (st.snapValues s tid) → st.snapActive s tid = true → st.snapAborted s tid = false →
      ∀ (S : shard) (K : key) (I : ℤ), 1 ≤ I →
        I ≤ ↑(if s = S then st.log s ++ [e] else st.log S).length →
        ¬th.logKind (listNth (if s = S then st.log s ++ [e] else st.log S) I) = LogKind.prepare →
        FinMap.has K (th.logData (listNth (if s = S then st.log s ++ [e] else st.log S) I)) = true →
        ∃ i, 1 ≤ i ∧ i ≤ ↑(if tid = th.logTxn (listNth (if s = S then st.log s ++ [e] else st.log S) I) then st.ops tid ++ st.shardOps s tid else st.ops (th.logTxn (listNth (if s = S then st.log s ++ [e] else st.log S) I))).length ∧
          th.operationKind (listNth (if tid = th.logTxn (listNth (if s = S then st.log s ++ [e] else st.log S) I) then st.ops tid ++ st.shardOps s tid else st.ops (th.logTxn (listNth (if s = S then st.log s ++ [e] else st.log S) I))) i) = OpKind.write ∧
          th.operationKey (listNth (if tid = th.logTxn (listNth (if s = S then st.log s ++ [e] else st.log S) I) then st.ops tid ++ st.shardOps s tid else st.ops (th.logTxn (listNth (if s = S then st.log s ++ [e] else st.log S) I))) i) = K := by
    intro e hkind htxn hdata hact hab S K I hI1 hI2 hk hh
    by_cases hS : s = S
    · subst hS
      simp only [if_true] at hI2 hk hh ⊢
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hI2
      by_cases hI : I ≤ ↑(st.log s).length
      · rw [h_log_append_before _ _ I hI1 hI] at hk hh ⊢
        exact old s K I hI1 hI hk hh
      · have hI' : I = ↑(st.log s).length + 1 := by omega
        subst hI'
        rw [h_log_append_last] at hk hh ⊢
        rw [hdata, h_snapshot_writes_domain] at hh
        obtain ⟨i, hi1, hi2, hi3, hi4⟩ := (h_snap_ops s tid K hact hab).1 hh
        rw [htxn, if_pos rfl]
        refine ⟨i + ↑(st.ops tid).length, by omega, by simp; omega, ?_, ?_⟩
        · rw [h_op_concat_right _ _ (i + ↑(st.ops tid).length) (by omega) (by omega)]
          have e : i + ↑(st.ops tid).length - ↑(st.ops tid).length = i := by omega
          rw [e]; exact hi3
        · rw [h_op_concat_right _ _ (i + ↑(st.ops tid).length) (by omega) (by omega)]
          have e : i + ↑(st.ops tid).length - ↑(st.ops tid).length = i := by omega
          rw [e]; exact hi4
    · simp only [if_neg hS] at hI2 hk hh ⊢
      exact old S K I hI1 hI2 hk hh
  intro _ a _
  split
  · intro _ _ _ hact _ hab _
    exact core _ (by simp [(h_commit_fields _ _ _).1]) (h_commit_fields _ _ _).2.2.1 (h_commit_fields _ _ _).2.2.2 hact hab
  · intro _ hact _ hab _ _
    exact core _ (by simp [(h_durable_commit_fields _ _ _ _).1]) (h_durable_commit_fields _ _ _ _).2.2.1 (h_durable_commit_fields _ _ _ _).2.2.2.1 hact hab

@[veil]
theorem ShardTxnCommit_sh_read_val (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (txid : Type) [txid_dec_eq : DecidableEq.{1} txid]
    [txid_inhabited : Inhabited.{1} txid] (router : Type) [router_dec_eq : DecidableEq.{1} router]
    [router_inhabited : Inhabited.{1} router] (shard : Type) [shard_dec_eq : DecidableEq.{1} shard]
    [shard_inhabited : Inhabited.{1} shard] (operation : Type) [operation_dec_eq : DecidableEq.{1} operation]
    [operation_inhabited : Inhabited.{1} operation] (commitStamp : Type)
    [commitStamp_dec_eq : DecidableEq.{1} commitStamp] [commitStamp_inhabited : Inhabited.{1} commitStamp]
    (versionValue : Type) [versionValue_dec_eq : DecidableEq.{1} versionValue]
    [versionValue_inhabited : Inhabited.{1} versionValue] (participantSeq : Type)
    [participantSeq_dec_eq : DecidableEq.{1} participantSeq] [participantSeq_inhabited : Inhabited.{1} participantSeq]
    (request : Type) [request_dec_eq : DecidableEq.{1} request] [request_inhabited : Inhabited.{1} request]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (writeMap : Type) [writeMap_dec_eq : DecidableEq.{1} writeMap] [writeMap_inhabited : Inhabited.{1} writeMap]
    (snapshotMap : Type) [snapshotMap_dec_eq : DecidableEq.{1} snapshotMap]
    [snapshotMap_inhabited : Inhabited.{1} snapshotMap] [writes : TLA.FinMap key versionValue writeMap] (status : Type)
    [status_dec_eq : DecidableEq.{1} status] [status_inhabited : Inhabited.{1} status]
    [status_Enum : @status_EnumClass status] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory key txid router shard operation (List operation) commitStamp (List txid) versionValue participantSeq
          (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap (Finset Int)
          (Finset commitStamp) status)
        ρ]
    [ShardTxnCommit_dec_0 :
      veil_delta%
        @MongoDB.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited) χ_rep]
    [ShardTxnCommit_dec_3 :
      veil_delta%
        @MongoDB.ShardTxnCommit._veil_dec_type_3 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 ShardTxnCommit_dec_3 s
          tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@sh_read_val ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [sh_read_val, maxex, sh_pci, lrp_append] (assumptions := [commit_fields, durable_commit_fields, log_read_miss, snapshot_writes_domain])
  intro _ a _
  by_cases ha0 : a = th.noCommitStamp
  · simp only [ha0, if_true]
    intro mx hmx _ hact _ _ _ S T K I hne hTa hTab h1 h2 h3 h4
    have hle := pick_max (fun y => (∃ i, 1 ≤ i ∧ i ≤ ((st.log s).length:ℤ) ∧ th.logTs (listNth (st.log s) i) = y) ∨ ∃ t, (if st.snapActive s t = true then st.snapTs s t else 0) = y) mx th.emptyMaxChoice (by convert h_maxex s) (by convert hmx)
    rcases h_sh_read_val S T K I hTa hTab h1 h2 h3 h4 with h | h
    · left; exact h
    · right
      by_cases hS : s = S
      · subst hS
        simp only [if_true]
        have hT := hle (st.snapTs s T) (Or.inr ⟨T, by simp [hTa]⟩)
        have hm := h_log_read_miss (st.log s ++ [th.makeCommit (th.snapshotWrites (st.snapValues s tid)) (mx+1) tid]) K (st.snapTs s T) (((st.log s).length : ℤ) + 1) (by omega) (by simp)
          (fun _ _ => by rw [pk_nth_append_last, (h_commit_fields _ _ _).2.1]; omega)
        rw [h]
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
        rw [hm, add_sub_cancel_right, h_lrp_append _ _ _ _ _ (Int.natCast_nonneg _) le_rfl]
      · simp only [hS, if_false]
        exact h
  · simp only [ha0, if_false]
    intro _ hact hprep _ hge _ S T K I hne hTa hTab h1 h2 h3 h4
    rcases h_sh_read_val S T K I hTa hTab h1 h2 h3 h4 with h | h
    · left; exact h
    · by_cases hv : th.operationValue (listNth (st.shardOps S T) I) = th.txnVersion T
      · left; exact hv
      · right
        by_cases hS : s = S
        · subst hS
          have hne' : ¬ T = tid := fun e => hne rfl e.symm
          simp only [if_true]
          have hm := h_log_read_miss (st.log s ++ [th.makeDurableCommit (th.snapshotWrites (st.snapValues s tid)) (th.stampValue a) tid (th.stampValue a)]) K (st.snapTs s T) (((st.log s).length : ℤ) + 1) (by omega) (by simp)
            (fun _ hhas => by
              rw [pk_nth_append_last, (h_durable_commit_fields _ _ _ _).2.1]
              rw [pk_nth_append_last, (h_durable_commit_fields _ _ _ _).2.2.2.1, h_snapshot_writes_domain] at hhas
              have := h_sh_pci s T tid K I hne' hTa hTab hact hprep h1 h2 h3 h4 hv hhas
              omega)
          rw [h]
          simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
          rw [hm, add_sub_cancel_right, h_lrp_append _ _ _ _ _ (Int.natCast_nonneg _) le_rfl]
        · simp only [hS, if_false]
          exact h

@[veil]
theorem ShardTxnCommit_ops_w_log (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (txid : Type) [txid_dec_eq : DecidableEq.{1} txid]
    [txid_inhabited : Inhabited.{1} txid] (router : Type) [router_dec_eq : DecidableEq.{1} router]
    [router_inhabited : Inhabited.{1} router] (shard : Type) [shard_dec_eq : DecidableEq.{1} shard]
    [shard_inhabited : Inhabited.{1} shard] (operation : Type) [operation_dec_eq : DecidableEq.{1} operation]
    [operation_inhabited : Inhabited.{1} operation] (commitStamp : Type)
    [commitStamp_dec_eq : DecidableEq.{1} commitStamp] [commitStamp_inhabited : Inhabited.{1} commitStamp]
    (versionValue : Type) [versionValue_dec_eq : DecidableEq.{1} versionValue]
    [versionValue_inhabited : Inhabited.{1} versionValue] (participantSeq : Type)
    [participantSeq_dec_eq : DecidableEq.{1} participantSeq] [participantSeq_inhabited : Inhabited.{1} participantSeq]
    (request : Type) [request_dec_eq : DecidableEq.{1} request] [request_inhabited : Inhabited.{1} request]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (writeMap : Type) [writeMap_dec_eq : DecidableEq.{1} writeMap] [writeMap_inhabited : Inhabited.{1} writeMap]
    (snapshotMap : Type) [snapshotMap_dec_eq : DecidableEq.{1} snapshotMap]
    [snapshotMap_inhabited : Inhabited.{1} snapshotMap] [writes : TLA.FinMap key versionValue writeMap] (status : Type)
    [status_dec_eq : DecidableEq.{1} status] [status_inhabited : Inhabited.{1} status]
    [status_Enum : @status_EnumClass status] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory key txid router shard operation (List operation) commitStamp (List txid) versionValue participantSeq
          (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap (Finset Int)
          (Finset commitStamp) status)
        ρ]
    [ShardTxnCommit_dec_0 :
      veil_delta%
        @MongoDB.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited) χ_rep]
    [ShardTxnCommit_dec_3 :
      veil_delta%
        @MongoDB.ShardTxnCommit._veil_dec_type_3 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 ShardTxnCommit_dec_3 s
          tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@ops_w_log ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ops_w_log, snap_ops, sh_cat] (assumptions := [log_append_length, log_append_before, log_append_last, op_concat_length, op_concat_left, op_concat_right, commit_fields, durable_commit_fields, snapshot_writes_domain])
  have core : ∀ e : logEntry, ¬th.logKind e = LogKind.prepare → th.logTxn e = tid →
      th.logData e = th.snapshotWrites (st.snapValues s tid) → st.snapActive s tid = true → st.snapAborted s tid = false →
      ∀ (T : txid) (K : key) (x : ℤ), 1 ≤ x →
        x ≤ ↑(if tid = T then st.ops tid ++ st.shardOps s tid else st.ops T).length →
        th.operationKind (listNth (if tid = T then st.ops tid ++ st.shardOps s tid else st.ops T) x) = OpKind.write →
        th.operationKey (listNth (if tid = T then st.ops tid ++ st.shardOps s tid else st.ops T) x) = K →
        ∃ I, 1 ≤ I ∧ I ≤ ↑(if s = st.catalog K then st.log s ++ [e] else st.log (st.catalog K)).length ∧
          ¬th.logKind (listNth (if s = st.catalog K then st.log s ++ [e] else st.log (st.catalog K)) I) = LogKind.prepare ∧
          th.logTxn (listNth (if s = st.catalog K then st.log s ++ [e] else st.log (st.catalog K)) I) = T ∧
          FinMap.has K (th.logData (listNth (if s = st.catalog K then st.log s ++ [e] else st.log (st.catalog K)) I)) = true := by
    intro e hkind htxn hdata hact hab
    have oldlog : ∀ (K : key) (T : txid) (I : ℤ), 1 ≤ I → I ≤ ↑(st.log (st.catalog K)).length →
        ¬th.logKind (listNth (st.log (st.catalog K)) I) = LogKind.prepare →
        th.logTxn (listNth (st.log (st.catalog K)) I) = T →
        FinMap.has K (th.logData (listNth (st.log (st.catalog K)) I)) = true →
        ∃ I', 1 ≤ I' ∧ I' ≤ ↑(if s = st.catalog K then st.log s ++ [e] else st.log (st.catalog K)).length ∧
          ¬th.logKind (listNth (if s = st.catalog K then st.log s ++ [e] else st.log (st.catalog K)) I') = LogKind.prepare ∧
          th.logTxn (listNth (if s = st.catalog K then st.log s ++ [e] else st.log (st.catalog K)) I') = T ∧
          FinMap.has K (th.logData (listNth (if s = st.catalog K then st.log s ++ [e] else st.log (st.catalog K)) I')) = true := by
      intro K T I hI1 hI2 h3 h4 h5
      by_cases hs : s = st.catalog K
      · rw [if_pos hs]
        rw [← hs] at hI2 h3 h4 h5
        refine ⟨I, hI1, by simp; omega, ?_, ?_, ?_⟩
        · rw [h_log_append_before _ _ I hI1 hI2]; exact h3
        · rw [h_log_append_before _ _ I hI1 hI2]; exact h4
        · rw [h_log_append_before _ _ I hI1 hI2]; exact h5
      · rw [if_neg hs]; exact ⟨I, hI1, hI2, h3, h4, h5⟩
    intro T K x hx1 hx2 hk hkey
    by_cases hc : tid = T
    · subst hc
      simp only [if_true] at hx2 hk hkey
      simp only [List.length_append, Nat.cast_add] at hx2
      by_cases hx : x ≤ ↑(st.ops tid).length
      · rw [h_op_concat_left _ _ x hx1 hx] at hk hkey
        obtain ⟨I, hI1, hI2, hI3, hI4, hI5⟩ := h_ops_w_log tid K x hx1 hx hk hkey
        exact oldlog K tid I hI1 hI2 hI3 hI4 hI5
      · rw [h_op_concat_right _ _ x (by omega) (by omega)] at hk hkey
        have hcat := h_sh_cat s tid (x - ↑(st.ops tid).length) (by omega) (by omega)
        rw [hkey] at hcat
        have hhas : th.snapshotHasWrite (st.snapValues s tid) K = true :=
          (h_snap_ops s tid K hact hab).2 ⟨x - ↑(st.ops tid).length, by omega, by omega, hk, hkey⟩
        rw [if_pos hcat.symm]
        refine ⟨↑(st.log s).length + 1, by omega, by simp, ?_, ?_, ?_⟩
        · rw [h_log_append_last]; exact hkind
        · rw [h_log_append_last]; exact htxn
        · rw [h_log_append_last, hdata, h_snapshot_writes_domain]; exact hhas
    · rw [if_neg hc] at hx2 hk hkey
      obtain ⟨I, hI1, hI2, hI3, hI4, hI5⟩ := h_ops_w_log T K x hx1 hx2 hk hkey
      exact oldlog K T I hI1 hI2 hI3 hI4 hI5
  intro _ a _
  split
  · intro _ _ _ hact _ hab _
    exact core _ (by simp [(h_commit_fields _ _ _).1]) (h_commit_fields _ _ _).2.2.1 (h_commit_fields _ _ _).2.2.2 hact hab
  · intro _ hact _ hab _ _
    exact core _ (by simp [(h_durable_commit_fields _ _ _ _).1]) (h_durable_commit_fields _ _ _ _).2.2.1 (h_durable_commit_fields _ _ _ _).2.2.2.1 hact hab

@[veil]
theorem ShardTxnCommit_path_ck_ss (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (txid : Type) [txid_dec_eq : DecidableEq.{1} txid]
    [txid_inhabited : Inhabited.{1} txid] (router : Type) [router_dec_eq : DecidableEq.{1} router]
    [router_inhabited : Inhabited.{1} router] (shard : Type) [shard_dec_eq : DecidableEq.{1} shard]
    [shard_inhabited : Inhabited.{1} shard] (operation : Type) [operation_dec_eq : DecidableEq.{1} operation]
    [operation_inhabited : Inhabited.{1} operation] (commitStamp : Type)
    [commitStamp_dec_eq : DecidableEq.{1} commitStamp] [commitStamp_inhabited : Inhabited.{1} commitStamp]
    (versionValue : Type) [versionValue_dec_eq : DecidableEq.{1} versionValue]
    [versionValue_inhabited : Inhabited.{1} versionValue] (participantSeq : Type)
    [participantSeq_dec_eq : DecidableEq.{1} participantSeq] [participantSeq_inhabited : Inhabited.{1} participantSeq]
    (request : Type) [request_dec_eq : DecidableEq.{1} request] [request_inhabited : Inhabited.{1} request]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (writeMap : Type) [writeMap_dec_eq : DecidableEq.{1} writeMap] [writeMap_inhabited : Inhabited.{1} writeMap]
    (snapshotMap : Type) [snapshotMap_dec_eq : DecidableEq.{1} snapshotMap]
    [snapshotMap_inhabited : Inhabited.{1} snapshotMap] [writes : TLA.FinMap key versionValue writeMap] (status : Type)
    [status_dec_eq : DecidableEq.{1} status] [status_inhabited : Inhabited.{1} status]
    [status_Enum : @status_EnumClass status] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory key txid router shard operation (List operation) commitStamp (List txid) versionValue participantSeq
          (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap (Finset Int)
          (Finset commitStamp) status)
        ρ]
    [ShardTxnCommit_dec_0 :
      veil_delta%
        @MongoDB.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited) χ_rep]
    [ShardTxnCommit_dec_3 :
      veil_delta%
        @MongoDB.ShardTxnCommit._veil_dec_type_3 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 ShardTxnCommit_dec_3 s
          tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@path_ck_ss ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [path_ck_ss, path_nc, path_snap_write] (assumptions := [log_append_length, log_append_before, log_append_last, commit_fields, durable_commit_fields, snapshot_writes_domain])
  have core : ∀ e : logEntry,
      (th.logKind e = LogKind.commit → ∀ (K : key), FinMap.has K (th.logData e) = true → ∀ (R : router),
        ¬st.rTxnReadTs R (th.logTxn e) = th.noCommitStamp →
        th.participantsLen (st.rParticipants R (th.logTxn e)) = 1 ∧ th.participantShard (st.rParticipants R (th.logTxn e)) 1 = s) →
      ∀ (S : shard) (K : key) (R : router) (I : ℤ), 1 ≤ I →
        I ≤ ↑(if s = S then st.log s ++ [e] else st.log S).length →
        th.logKind (listNth (if s = S then st.log s ++ [e] else st.log S) I) = LogKind.commit →
        FinMap.has K (th.logData (listNth (if s = S then st.log s ++ [e] else st.log S) I)) = true →
        ¬st.rTxnReadTs R (th.logTxn (listNth (if s = S then st.log s ++ [e] else st.log S) I)) = th.noCommitStamp →
        th.participantsLen (st.rParticipants R (th.logTxn (listNth (if s = S then st.log s ++ [e] else st.log S) I))) = 1 ∧
        th.participantShard (st.rParticipants R (th.logTxn (listNth (if s = S then st.log s ++ [e] else st.log S) I))) 1 = S := by
    intro e hnew S K R I hI1 hI2 hk hh hR
    by_cases hS : s = S
    · subst hS
      simp only [if_true] at hI2 hk hh hR ⊢
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hI2
      by_cases hI : I ≤ ↑(st.log s).length
      · rw [h_log_append_before _ _ I hI1 hI] at hk hh hR ⊢
        exact h_path_ck_ss s K R I hI1 hI hk hh hR
      · have hI' : I = ↑(st.log s).length + 1 := by omega
        subst hI'
        rw [h_log_append_last] at hk hh hR ⊢
        exact hnew hk K hh R hR
    · simp only [if_neg hS] at hI2 hk hh hR ⊢
      exact h_path_ck_ss S K R I hI1 hI2 hk hh hR
  intro _ a ha
  split
  · rename_i hanc
    intro _ _ _ hact hnp hab _
    apply core
    intro _ K hh R hR
    rw [(h_commit_fields _ _ _).2.2.1] at hR ⊢
    rw [(h_commit_fields _ _ _).2.2.2, h_snapshot_writes_domain] at hh
    have hnc : th.noCommitStamp ∈ st.commitMessages s tid := by rw [← hanc]; exact ha
    rcases h_path_nc s tid R hnc hR with h | h | h
    · exact h
    · obtain ⟨J, hJ1, hJ2, hJ3, hJ4⟩ := h_path_snap_write s tid K R hh hR
      rw [h J hJ1 hJ2, wl_singleton_read_noWrite] at hJ4
      exact absurd hJ4 (by decide)
    · have := hnp hact
      rw [this] at h
      exact absurd h (by decide)
  · intro _ _ _ _ _ _
    apply core
    intro hk
    rw [(h_durable_commit_fields _ _ _ _).1] at hk
    exact absurd hk (by decide)

@[veil]
theorem ShardTxnCommit_ops_read_val (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (txid : Type) [txid_dec_eq : DecidableEq.{1} txid]
    [txid_inhabited : Inhabited.{1} txid] (router : Type) [router_dec_eq : DecidableEq.{1} router]
    [router_inhabited : Inhabited.{1} router] (shard : Type) [shard_dec_eq : DecidableEq.{1} shard]
    [shard_inhabited : Inhabited.{1} shard] (operation : Type) [operation_dec_eq : DecidableEq.{1} operation]
    [operation_inhabited : Inhabited.{1} operation] (commitStamp : Type)
    [commitStamp_dec_eq : DecidableEq.{1} commitStamp] [commitStamp_inhabited : Inhabited.{1} commitStamp]
    (versionValue : Type) [versionValue_dec_eq : DecidableEq.{1} versionValue]
    [versionValue_inhabited : Inhabited.{1} versionValue] (participantSeq : Type)
    [participantSeq_dec_eq : DecidableEq.{1} participantSeq] [participantSeq_inhabited : Inhabited.{1} participantSeq]
    (request : Type) [request_dec_eq : DecidableEq.{1} request] [request_inhabited : Inhabited.{1} request]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (writeMap : Type) [writeMap_dec_eq : DecidableEq.{1} writeMap] [writeMap_inhabited : Inhabited.{1} writeMap]
    (snapshotMap : Type) [snapshotMap_dec_eq : DecidableEq.{1} snapshotMap]
    [snapshotMap_inhabited : Inhabited.{1} snapshotMap] [writes : TLA.FinMap key versionValue writeMap] (status : Type)
    [status_dec_eq : DecidableEq.{1} status] [status_inhabited : Inhabited.{1} status]
    [status_Enum : @status_EnumClass status] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory key txid router shard operation (List operation) commitStamp (List txid) versionValue participantSeq
          (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap (Finset Int)
          (Finset commitStamp) status)
        ρ]
    [ShardTxnCommit_dec_0 :
      veil_delta%
        @MongoDB.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited) χ_rep]
    [ShardTxnCommit_dec_3 :
      veil_delta%
        @MongoDB.ShardTxnCommit._veil_dec_type_3 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 ShardTxnCommit_dec_3 s
          tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@ops_read_val ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ops_read_val, maxex, ops_pci, ops_cat, log_of_committed, log_ct_rt, sh_read_val, life_active_not_committed, snap_prep_gt, sh_cat, lrp_append] (assumptions := [commit_fields, durable_commit_fields, log_read_miss, snapshot_writes_domain, op_concat_left, op_concat_right])
  intro _ a _
  by_cases ha0 : a = th.noCommitStamp
  · simp only [ha0, if_true]
    intro mx hmx _ hact _ hab _
    have hle := pick_max (fun y => (∃ i, 1 ≤ i ∧ i ≤ ((st.log s).length:ℤ) ∧ th.logTs (listNth (st.log s) i) = y) ∨ ∃ t, (if st.snapActive s t = true then st.snapTs s t else 0) = y) mx th.emptyMaxChoice (by convert h_maxex s) (by convert hmx)
    have H1 : ∀ (T : txid) (K : key) (I : ℤ), ¬T = tid → 1 ≤ I → I ≤ ((st.ops T).length : ℤ) → th.operationKind (listNth (st.ops T) I) = OpKind.read → th.operationKey (listNth (st.ops T) I) = K → s = st.catalog K → ¬ th.operationValue (listNth (st.ops T) I) = th.txnVersion T → (¬ th.logKind (th.makeCommit (th.snapshotWrites (st.snapValues s tid)) (mx+1) tid) = LogKind.prepare → FinMap.has K (th.logData (th.makeCommit (th.snapshotWrites (st.snapValues s tid)) (mx+1) tid)) = true → st.snapTs s T < th.logTs (th.makeCommit (th.snapshotWrites (st.snapValues s tid)) (mx+1) tid)) := by
      intro T K I _ h1 h2 h3 h4 hs _ _ _
      rw [(h_commit_fields _ _ _).2.1]
      have hc := h_ops_cat T I h1 h2
      rw [h4, ← hs] at hc
      obtain ⟨J, hJ1, hJ2, hJ3, hJ4⟩ := h_log_of_committed s T hc
      have hct := h_log_ct_rt s J hJ1 hJ2 hJ3
      rw [hJ4] at hct
      have := hle (th.logTs (listNth (st.log s) J)) (Or.inl ⟨J, hJ1, hJ2, rfl⟩)
      omega
    have H2 : ∀ (K : key), (¬ th.logKind (th.makeCommit (th.snapshotWrites (st.snapValues s tid)) (mx+1) tid) = LogKind.prepare → FinMap.has K (th.logData (th.makeCommit (th.snapshotWrites (st.snapValues s tid)) (mx+1) tid)) = true → st.snapTs s tid < th.logTs (th.makeCommit (th.snapshotWrites (st.snapValues s tid)) (mx+1) tid)) := by
      intro K _ _
      rw [(h_commit_fields _ _ _).2.1]
      have := hle (st.snapTs s tid) (Or.inr ⟨tid, by simp [hact]⟩)
      omega
    generalize th.makeCommit (th.snapshotWrites (st.snapValues s tid)) (mx+1) tid = e at H1 H2 ⊢
    have hkey : ∀ (K : key) (ts : ℤ), (¬ th.logKind e = LogKind.prepare → FinMap.has K (th.logData e) = true → ts < th.logTs e) → th.logReadPrefix (st.log s ++ [e]) K ts (((st.log s).length : ℤ) + 1) = th.logReadPrefix (st.log s) K ts ((st.log s).length : ℤ) := by
      intro K ts hc
      have hm := h_log_read_miss (st.log s ++ [e]) K ts (((st.log s).length : ℤ) + 1) (by omega) (by simp) (fun hk hh => by rw [pk_nth_append_last] at hk hh ⊢; exact hc hk hh)
      rw [hm, add_sub_cancel_right]
      exact h_lrp_append _ _ _ _ _ (Int.natCast_nonneg _) le_rfl
    intro T K I h1 h2 h3 h4
    by_cases hT : tid = T
    · subst hT
      simp only [if_true] at h2 h3 h4 ⊢
      simp only [List.length_append, Nat.cast_add] at h2
      by_cases hI : I ≤ ((st.ops tid).length : ℤ)
      · rw [h_op_concat_left _ _ I h1 hI] at h3 h4 ⊢
        rcases h_ops_read_val tid K I h1 hI h3 h4 with h | h
        · left; exact h
        · right
          have hcat : ¬ s = st.catalog K := by
            intro hc
            have := h_ops_cat tid I h1 hI
            rw [h4, ← hc, h_life_active_not_committed s tid hact] at this
            exact Bool.false_ne_true this
          simp only [hcat, if_false]
          exact h
      · rw [h_op_concat_right _ _ I (by omega) (by omega)] at h3 h4 ⊢
        by_cases hv : th.operationValue (listNth (st.shardOps s tid) (I - ((st.ops tid).length : ℤ))) = th.txnVersion tid
        · left; exact hv
        · right
          rcases h_sh_read_val s tid K (I - ((st.ops tid).length : ℤ)) hact hab (by omega) (by omega) h3 h4 with h | h
          · exact absurd h hv
          · have hcK : st.catalog K = s := by rw [← h4]; exact h_sh_cat s tid _ (by omega) (by omega)
            rw [hcK]
            simp only [if_true]
            rw [h]
            simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
            rw [hkey K _ (H2 K)]
    · simp only [hT, if_false] at h2 h3 h4 ⊢
      rcases h_ops_read_val T K I h1 h2 h3 h4 with h | h
      · left; exact h
      · by_cases hv : th.operationValue (listNth (st.ops T) I) = th.txnVersion T
        · left; exact hv
        · right
          by_cases hs : s = st.catalog K
          · rw [← hs] at h ⊢
            simp only [if_true]
            rw [h]
            simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
            rw [hkey K _ (H1 T K I (fun e => hT e.symm) h1 h2 h3 h4 hs hv)]
          · simp only [hs, if_false]
            exact h
  · simp only [ha0, if_false]
    intro _ hact hprep hab hge _
    have H1 : ∀ (T : txid) (K : key) (I : ℤ), ¬T = tid → 1 ≤ I → I ≤ ((st.ops T).length : ℤ) → th.operationKind (listNth (st.ops T) I) = OpKind.read → th.operationKey (listNth (st.ops T) I) = K → s = st.catalog K → ¬ th.operationValue (listNth (st.ops T) I) = th.txnVersion T → (¬ th.logKind (th.makeDurableCommit (th.snapshotWrites (st.snapValues s tid)) (th.stampValue a) tid (th.stampValue a)) = LogKind.prepare → FinMap.has K (th.logData (th.makeDurableCommit (th.snapshotWrites (st.snapValues s tid)) (th.stampValue a) tid (th.stampValue a))) = true → st.snapTs s T < th.logTs (th.makeDurableCommit (th.snapshotWrites (st.snapValues s tid)) (th.stampValue a) tid (th.stampValue a))) := by
      intro T K I hT h1 h2 h3 h4 hs hv _ hhas
      rw [(h_durable_commit_fields _ _ _ _).2.1]
      rw [(h_durable_commit_fields _ _ _ _).2.2.2.1, h_snapshot_writes_domain] at hhas
      have hact' : st.snapActive (st.catalog K) tid = true := by rw [← hs]; exact hact
      have hprep' : st.snapPrepared (st.catalog K) tid = true := by rw [← hs]; exact hprep
      have hhas' : th.snapshotHasWrite (st.snapValues (st.catalog K) tid) K = true := by rw [← hs]; exact hhas
      have := h_ops_pci T tid K I hT h1 h2 h3 h4 hv hact' hprep' hhas'
      rw [← hs] at this
      omega
    have H2 : ∀ (K : key), (¬ th.logKind (th.makeDurableCommit (th.snapshotWrites (st.snapValues s tid)) (th.stampValue a) tid (th.stampValue a)) = LogKind.prepare → FinMap.has K (th.logData (th.makeDurableCommit (th.snapshotWrites (st.snapValues s tid)) (th.stampValue a) tid (th.stampValue a))) = true → st.snapTs s tid < th.logTs (th.makeDurableCommit (th.snapshotWrites (st.snapValues s tid)) (th.stampValue a) tid (th.stampValue a))) := by
      intro K _ _
      rw [(h_durable_commit_fields _ _ _ _).2.1]
      have := h_snap_prep_gt s tid hact hprep
      omega
    generalize th.makeDurableCommit (th.snapshotWrites (st.snapValues s tid)) (th.stampValue a) tid (th.stampValue a) = e at H1 H2 ⊢
    have hkey : ∀ (K : key) (ts : ℤ), (¬ th.logKind e = LogKind.prepare → FinMap.has K (th.logData e) = true → ts < th.logTs e) → th.logReadPrefix (st.log s ++ [e]) K ts (((st.log s).length : ℤ) + 1) = th.logReadPrefix (st.log s) K ts ((st.log s).length : ℤ) := by
      intro K ts hc
      have hm := h_log_read_miss (st.log s ++ [e]) K ts (((st.log s).length : ℤ) + 1) (by omega) (by simp) (fun hk hh => by rw [pk_nth_append_last] at hk hh ⊢; exact hc hk hh)
      rw [hm, add_sub_cancel_right]
      exact h_lrp_append _ _ _ _ _ (Int.natCast_nonneg _) le_rfl
    intro T K I h1 h2 h3 h4
    by_cases hT : tid = T
    · subst hT
      simp only [if_true] at h2 h3 h4 ⊢
      simp only [List.length_append, Nat.cast_add] at h2
      by_cases hI : I ≤ ((st.ops tid).length : ℤ)
      · rw [h_op_concat_left _ _ I h1 hI] at h3 h4 ⊢
        rcases h_ops_read_val tid K I h1 hI h3 h4 with h | h
        · left; exact h
        · right
          have hcat : ¬ s = st.catalog K := by
            intro hc
            have := h_ops_cat tid I h1 hI
            rw [h4, ← hc, h_life_active_not_committed s tid hact] at this
            exact Bool.false_ne_true this
          simp only [hcat, if_false]
          exact h
      · rw [h_op_concat_right _ _ I (by omega) (by omega)] at h3 h4 ⊢
        by_cases hv : th.operationValue (listNth (st.shardOps s tid) (I - ((st.ops tid).length : ℤ))) = th.txnVersion tid
        · left; exact hv
        · right
          rcases h_sh_read_val s tid K (I - ((st.ops tid).length : ℤ)) hact hab (by omega) (by omega) h3 h4 with h | h
          · exact absurd h hv
          · have hcK : st.catalog K = s := by rw [← h4]; exact h_sh_cat s tid _ (by omega) (by omega)
            rw [hcK]
            simp only [if_true]
            rw [h]
            simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
            rw [hkey K _ (H2 K)]
    · simp only [hT, if_false] at h2 h3 h4 ⊢
      rcases h_ops_read_val T K I h1 h2 h3 h4 with h | h
      · left; exact h
      · by_cases hv : th.operationValue (listNth (st.ops T) I) = th.txnVersion T
        · left; exact hv
        · right
          by_cases hs : s = st.catalog K
          · rw [← hs] at h ⊢
            simp only [if_true]
            rw [h]
            simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
            rw [hkey K _ (H1 T K I (fun e => hT e.symm) h1 h2 h3 h4 hs hv)]
          · simp only [hs, if_false]
            exact h

@[veil]
theorem SnapshotIsolation_derived (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (txid : Type) [txid_dec_eq : DecidableEq.{1} txid]
    [txid_inhabited : Inhabited.{1} txid] (router : Type) [router_dec_eq : DecidableEq.{1} router]
    [router_inhabited : Inhabited.{1} router] (shard : Type) [shard_dec_eq : DecidableEq.{1} shard]
    [shard_inhabited : Inhabited.{1} shard] (operation : Type) [operation_dec_eq : DecidableEq.{1} operation]
    [operation_inhabited : Inhabited.{1} operation] (commitStamp : Type)
    [commitStamp_dec_eq : DecidableEq.{1} commitStamp] [commitStamp_inhabited : Inhabited.{1} commitStamp]
    (versionValue : Type) [versionValue_dec_eq : DecidableEq.{1} versionValue]
    [versionValue_inhabited : Inhabited.{1} versionValue] (participantSeq : Type)
    [participantSeq_dec_eq : DecidableEq.{1} participantSeq] [participantSeq_inhabited : Inhabited.{1} participantSeq]
    (request : Type) [request_dec_eq : DecidableEq.{1} request] [request_inhabited : Inhabited.{1} request]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (writeMap : Type) [writeMap_dec_eq : DecidableEq.{1} writeMap] [writeMap_inhabited : Inhabited.{1} writeMap]
    (snapshotMap : Type) [snapshotMap_dec_eq : DecidableEq.{1} snapshotMap]
    [snapshotMap_inhabited : Inhabited.{1} snapshotMap] [writes : TLA.FinMap key versionValue writeMap] (status : Type)
    [status_dec_eq : DecidableEq.{1} status] [status_inhabited : Inhabited.{1} status]
    [status_Enum : @status_EnumClass status] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory key txid router shard operation (List operation) commitStamp (List txid) versionValue participantSeq
          (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap (Finset Int)
          (Finset commitStamp) status)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq router_inhabited
          shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited (List operation)
          (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub
          th) →
        (@fin_started ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
            router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
            (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
            (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
            (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
            (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
            participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
            (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
            (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
            (List request) (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
            (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
            (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
            snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
            (@_root_.MongoDB.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB.proof_inst.timestampSet_inhabited)
            (Finset commitStamp) (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
            (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
            (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
            (@_root_.MongoDB.proof_inst.timestampMembers)
            (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
            (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
            (@_root_.MongoDB.proof_inst.rq request request_inhabited)
            (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
            (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
            (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
            χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@rt_shard_router ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
              router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
              (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
              (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
              commitStamp_inhabited (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
              (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
              versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
              (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
              (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
              (List request) (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
              (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
              (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
              (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
              snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
              (@_root_.MongoDB.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB.proof_inst.timestampSet_inhabited)
              (Finset commitStamp) (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
              (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
              (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
              (@_root_.MongoDB.proof_inst.timestampMembers)
              (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
              (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
              (@_root_.MongoDB.proof_inst.rq request request_inhabited)
              (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
              (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
              (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
              χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@rt_snap_ts ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
                (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                commitStamp_inhabited (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                (List request) (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
                (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
                (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
                snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                (@_root_.MongoDB.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB.proof_inst.timestampSet_inhabited)
                (Finset commitStamp) (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
                (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
                (@_root_.MongoDB.proof_inst.timestampMembers)
                (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
                (@_root_.MongoDB.proof_inst.rq request request_inhabited)
                (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
                (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
                (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
                χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
              (@rt_unique ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                  router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
                  (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                  (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                  commitStamp_inhabited (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                  (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                  versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                  (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                  (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                  (List request) (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
                  (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
                  (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                  (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
                  snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                  (@_root_.MongoDB.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB.proof_inst.timestampSet_inhabited)
                  (Finset commitStamp) (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                  (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
                  (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
                  (@_root_.MongoDB.proof_inst.timestampMembers)
                  (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                  (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
                  (@_root_.MongoDB.proof_inst.rq request request_inhabited)
                  (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
                  (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
                  (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
                  χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                (@ops_write_val ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                    router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
                    (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                    (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                    commitStamp_inhabited (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                    (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                    versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                    (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                    (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                    (List request) (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
                    (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                    logEntry_inhabited (List logEntry)
                    (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                    (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
                    snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                    (@_root_.MongoDB.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB.proof_inst.timestampSet_inhabited)
                    (Finset commitStamp) (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                    (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
                    (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
                    (@_root_.MongoDB.proof_inst.timestampMembers)
                    (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                    (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
                    (@_root_.MongoDB.proof_inst.rq request request_inhabited)
                    (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
                    (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
                    (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                    status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                  (@ops_local_read ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                      router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
                      (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                      (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                      commitStamp_inhabited (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                      (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                      versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                      (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                      (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                      (List request) (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
                      (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                      logEntry_inhabited (List logEntry)
                      (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                      (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
                      snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                      (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
                      (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                      (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                      (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp)
                      (@_root_.MongoDB.proof_inst.timestamps)
                      (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
                      (@_root_.MongoDB.proof_inst.timestampMembers)
                      (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                      (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
                      (@_root_.MongoDB.proof_inst.rq request request_inhabited)
                      (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
                      (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
                      (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                      status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                    (@ops_read_val ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                        router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq
                        operation_inhabited (List operation)
                        (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                        (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                        commitStamp_inhabited (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                        (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                        versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited
                        (List shard) (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                        (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                        (List request) (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
                        (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                        logEntry_inhabited (List logEntry)
                        (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                        (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                        writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                        (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
                        (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                        (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                        (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp)
                        (@_root_.MongoDB.proof_inst.timestamps)
                        (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
                        (@_root_.MongoDB.proof_inst.timestampMembers)
                        (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                        (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
                        (@_root_.MongoDB.proof_inst.rq request request_inhabited)
                        (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
                        (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
                        (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                        status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                      (@ops_gamma ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq
                          operation_inhabited (List operation)
                          (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                          commitStamp_inhabited (List txid)
                          (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited
                          (List shard) (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                          (List request) (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
                          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                          logEntry_inhabited (List logEntry)
                          (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                          writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                          (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
                          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp)
                          (@_root_.MongoDB.proof_inst.timestamps)
                          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
                          (@_root_.MongoDB.proof_inst.timestampMembers)
                          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
                          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
                          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
                          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
                          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                          status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                        (@ops_cat ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                            router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq
                            operation_inhabited (List operation)
                            (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                            (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                            commitStamp_inhabited (List txid)
                            (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                            (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                            versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited
                            (List shard) (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                            (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                            request_inhabited (List request)
                            (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
                            (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                            logEntry_inhabited (List logEntry)
                            (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                            (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                            writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                            (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
                            (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                            (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                            (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp)
                            (@_root_.MongoDB.proof_inst.timestamps)
                            (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
                            (@_root_.MongoDB.proof_inst.timestampMembers)
                            (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                            (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
                            (@_root_.MongoDB.proof_inst.rq request request_inhabited)
                            (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
                            (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
                            (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                            status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                          (@ops_w_log ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                              router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation
                              operation_dec_eq operation_inhabited (List operation)
                              (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                              (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                              commitStamp_inhabited (List txid)
                              (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                              (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                              versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited
                              (List shard) (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                              (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                              request_inhabited (List request)
                              (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
                              (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                              logEntry_inhabited (List logEntry)
                              (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                              (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                              writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                              (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
                              (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                              (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                              (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp)
                              (@_root_.MongoDB.proof_inst.timestamps)
                              (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
                              (@_root_.MongoDB.proof_inst.timestampMembers)
                              (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                              (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
                              (@_root_.MongoDB.proof_inst.rq request request_inhabited)
                              (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
                              (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
                              (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                              status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                            (@log_committed ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                                router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation
                                operation_dec_eq operation_inhabited (List operation)
                                (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                                (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                                commitStamp_inhabited (List txid)
                                (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                                (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                                versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited
                                (List shard) (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                                (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                                request_inhabited (List request)
                                (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
                                (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                                logEntry_inhabited (List logEntry)
                                (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                                writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                                (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
                                (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                                (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                                (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp)
                                (@_root_.MongoDB.proof_inst.timestamps)
                                (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
                                (@_root_.MongoDB.proof_inst.timestampMembers)
                                (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                                (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
                                (@_root_.MongoDB.proof_inst.rq request request_inhabited)
                                (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
                                (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
                                (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq
                                status_inhabited status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                              (@log_ct_rt ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                                  router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation
                                  operation_dec_eq operation_inhabited (List operation)
                                  (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                                  (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                                  commitStamp_inhabited (List txid)
                                  (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                                  (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                                  versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited
                                  (List shard) (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                                  (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                                  request_inhabited (List request)
                                  (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
                                  (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                                  logEntry_inhabited (List logEntry)
                                  (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                  (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                                  writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                                  (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
                                  (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                                  (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                                  (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp)
                                  (@_root_.MongoDB.proof_inst.timestamps)
                                  (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
                                  (@_root_.MongoDB.proof_inst.timestampMembers)
                                  (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                                  (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
                                  (@_root_.MongoDB.proof_inst.rq request request_inhabited)
                                  (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
                                  (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
                                  (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq
                                  status_inhabited status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                (@log_fcw ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                                    router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation
                                    operation_dec_eq operation_inhabited (List operation)
                                    (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                                    (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp
                                    commitStamp_dec_eq commitStamp_inhabited (List txid)
                                    (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                                    (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue
                                    versionValue_dec_eq versionValue_inhabited participantSeq participantSeq_dec_eq
                                    participantSeq_inhabited (List shard)
                                    (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                                    (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                                    request_inhabited (List request)
                                    (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
                                    (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                                    logEntry_inhabited (List logEntry)
                                    (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                    (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                                    writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                                    (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
                                    (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                                    (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                                    (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp)
                                    (@_root_.MongoDB.proof_inst.timestamps)
                                    (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
                                    (@_root_.MongoDB.proof_inst.timestampMembers)
                                    (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                                    (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
                                    (@_root_.MongoDB.proof_inst.rq request request_inhabited)
                                    (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
                                    (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
                                    (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq
                                    status_inhabited status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                  (@log_w_val ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                                      router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation
                                      operation_dec_eq operation_inhabited (List operation)
                                      (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                                      (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp
                                      commitStamp_dec_eq commitStamp_inhabited (List txid)
                                      (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                                      (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue
                                      versionValue_dec_eq versionValue_inhabited participantSeq participantSeq_dec_eq
                                      participantSeq_inhabited (List shard)
                                      (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                                      (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                                      request_inhabited (List request)
                                      (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
                                      (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                                      logEntry_inhabited (List logEntry)
                                      (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                      (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                                      writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited
                                      (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
                                      (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                                      (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                                      (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp)
                                      (@_root_.MongoDB.proof_inst.timestamps)
                                      (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
                                      (@_root_.MongoDB.proof_inst.timestampMembers)
                                      (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                                      (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
                                      (@_root_.MongoDB.proof_inst.rq request request_inhabited)
                                      (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
                                      (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
                                      (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq
                                      status_inhabited status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                    (@log_w_ops ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                                        router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation
                                        operation_dec_eq operation_inhabited (List operation)
                                        (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                                        (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp
                                        commitStamp_dec_eq commitStamp_inhabited (List txid)
                                        (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                                        (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue
                                        versionValue_dec_eq versionValue_inhabited participantSeq participantSeq_dec_eq
                                        participantSeq_inhabited (List shard)
                                        (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                                        (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                                        request_inhabited (List request)
                                        (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
                                        (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry
                                        logEntry_dec_eq logEntry_inhabited (List logEntry)
                                        (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                        (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                                        writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited
                                        (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
                                        (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                                        (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                                        (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp)
                                        (@_root_.MongoDB.proof_inst.timestamps)
                                        (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
                                        (@_root_.MongoDB.proof_inst.timestampMembers)
                                        (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                                        (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
                                        (@_root_.MongoDB.proof_inst.rq request request_inhabited)
                                        (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
                                        (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
                                        (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq
                                        status_inhabited status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                      (@log_ct ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                                          router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation
                                          operation_dec_eq operation_inhabited (List operation)
                                          (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                                          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp
                                          commitStamp_dec_eq commitStamp_inhabited (List txid)
                                          (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                                          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue
                                          versionValue_dec_eq versionValue_inhabited participantSeq
                                          participantSeq_dec_eq participantSeq_inhabited (List shard)
                                          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                                          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                                          request_inhabited (List request)
                                          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
                                          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry
                                          logEntry_dec_eq logEntry_inhabited (List logEntry)
                                          (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap
                                          writeMap_dec_eq writeMap_inhabited snapshotMap snapshotMap_dec_eq
                                          snapshotMap_inhabited (Finset Int)
                                          (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
                                          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                                          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                                          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp)
                                          (@_root_.MongoDB.proof_inst.timestamps)
                                          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
                                          (@_root_.MongoDB.proof_inst.timestampMembers)
                                          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq)
                                          writes (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
                                          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
                                          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
                                          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
                                          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq
                                          status_inhabited status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                        (@SnapshotIsolation ρ σ key key_dec_eq key_inhabited txid txid_dec_eq
                                          txid_inhabited router router_dec_eq router_inhabited shard shard_dec_eq
                                          shard_inhabited operation operation_dec_eq operation_inhabited
                                          (List operation)
                                          (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                                          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp
                                          commitStamp_dec_eq commitStamp_inhabited (List txid)
                                          (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                                          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue
                                          versionValue_dec_eq versionValue_inhabited participantSeq
                                          participantSeq_dec_eq participantSeq_inhabited (List shard)
                                          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                                          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                                          request_inhabited (List request)
                                          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
                                          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry
                                          logEntry_dec_eq logEntry_inhabited (List logEntry)
                                          (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap
                                          writeMap_dec_eq writeMap_inhabited snapshotMap snapshotMap_dec_eq
                                          snapshotMap_inhabited (Finset Int)
                                          (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
                                          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                                          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                                          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp)
                                          (@_root_.MongoDB.proof_inst.timestamps)
                                          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
                                          (@_root_.MongoDB.proof_inst.timestampMembers)
                                          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq)
                                          writes (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
                                          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
                                          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
                                          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
                                          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq
                                          status_inhabited status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [fin_started, rt_shard_router, rt_snap_ts, ops_write_val, ops_local_read, ops_read_val, ops_gamma, ops_cat, ops_w_log, log_committed, log_ct_rt, log_fcw, log_w_val, log_w_ops, log_ct] (assumptions := [log_read_zero, log_read_hit, log_read_miss])
  classical
  obtain ⟨L, hL⟩ := h_fin_started
  obtain ⟨RT, hRT⟩ : ∃ RT : txid → ℤ, ∀ S t, st.snapCommitted S t = true → st.snapTs S t = RT t := by
    refine ⟨fun t => if h : ∃ R, ¬ st.rTxnReadTs R t = th.noCommitStamp then th.stampValue (st.rTxnReadTs (Classical.choose h) t) else 0, ?_⟩
    intro S t h
    obtain ⟨R, hR, _⟩ := h_rt_shard_router S t (Or.inr (Or.inl h))
    have hex : ∃ R, ¬ st.rTxnReadTs R t = th.noCommitStamp := ⟨R, hR⟩
    simp only [dif_pos hex]
    exact h_rt_snap_ts S t _ (Or.inr h) (Classical.choose_spec hex)
  obtain ⟨CT, hCT⟩ : ∃ CT : txid → ℤ, ∀ (S : shard) (K : key) (I : ℤ), 1 ≤ I → I ≤ ↑(st.log S).length →
      ¬th.logKind (listNth (st.log S) I) = LogKind.prepare → FinMap.has K (th.logData (listNth (st.log S) I)) = true →
      th.logTs (listNth (st.log S) I) = CT (th.logTxn (listNth (st.log S) I)) := by
    refine ⟨fun t => if h : ∃ x : ℤ, ∃ (S : shard) (K : key) (I : ℤ), 1 ≤ I ∧ I ≤ ↑(st.log S).length ∧
        ¬th.logKind (listNth (st.log S) I) = LogKind.prepare ∧ th.logTxn (listNth (st.log S) I) = t ∧
        FinMap.has K (th.logData (listNth (st.log S) I)) = true ∧ th.logTs (listNth (st.log S) I) = x
      then Classical.choose h else 0, ?_⟩
    intro S K I h1 h2 h3 h4
    dsimp only
    split
    · rename_i hex
      obtain ⟨S2, K2, I2, g1, g2, g3, g4, g5, g6⟩ := Classical.choose_spec hex
      rw [← g6]
      exact h_log_ct S S2 K K2 I I2 h1 h2 g1 g2 h3 g3 g4.symm h4 g5
    · rename_i hn
      exact absurd ⟨_, S, K, I, h1, h2, h3, rfl, h4, rfl⟩ hn
  obtain ⟨D, κ, hCTD, hκD, hκ⟩ : ∃ (D : txid → Prop) (κ : txid → ℤ),
      (∀ (S : shard) (K : key) (I : ℤ), 1 ≤ I → I ≤ ↑(st.log S).length →
        ¬th.logKind (listNth (st.log S) I) = LogKind.prepare → FinMap.has K (th.logData (listNth (st.log S) I)) = true →
        D (th.logTxn (listNth (st.log S) I))) ∧
      (∀ t, D t → κ t = 2 * CT t) ∧ (∀ t, ¬ st.ops t = [] → 2 * RT t < κ t) := by
    refine ⟨fun t => ∃ (S : shard) (K : key) (I : ℤ), 1 ≤ I ∧ I ≤ ↑(st.log S).length ∧
        ¬th.logKind (listNth (st.log S) I) = LogKind.prepare ∧ th.logTxn (listNth (st.log S) I) = t ∧
        FinMap.has K (th.logData (listNth (st.log S) I)) = true,
      fun t => if (∃ (S : shard) (K : key) (I : ℤ), 1 ≤ I ∧ I ≤ ↑(st.log S).length ∧
        ¬th.logKind (listNth (st.log S) I) = LogKind.prepare ∧ th.logTxn (listNth (st.log S) I) = t ∧
        FinMap.has K (th.logData (listNth (st.log S) I)) = true) then 2 * CT t else 2 * RT t + 1, ?_, ?_, ?_⟩
    · intro S K I h1 h2 h3 h4
      exact ⟨S, K, I, h1, h2, h3, rfl, h4⟩
    · intro t hD
      dsimp only at hD ⊢
      rw [if_pos hD]
    · intro t _
      dsimp only
      split
      · rename_i hD
        obtain ⟨S, K, I, h1, h2, h3, h4, h5⟩ := hD
        have e1 := h_log_ct_rt S I h1 h2 h3
        have e2 := hRT S _ (h_log_committed S I h1 h2 h3)
        have e3 := hCT S K I h1 h2 h3 h5
        subst h4
        omega
      · omega
  obtain ⟨s, hnd, hmem, hord, hcut⟩ := si_sort L (fun t => ¬ st.ops t = []) κ (by
    intro t ht
    have hlen : (1 : ℤ) ≤ ↑(st.ops t).length := by
      rcases hx : st.ops t with _ | ⟨a, l⟩
      · exact absurd hx ht
      · simp
    have hc := h_ops_cat t 1 (le_refl _) hlen
    obtain ⟨R, hR, _⟩ := h_rt_shard_router _ t (Or.inr (Or.inl hc))
    exact hL t R hR)
  exact ⟨s, hnd, hmem, si_core st.ops th.operationKind th.operationKey th.operationValue st.log th.logKind th.logTs
    th.logTxn th.logData (fun k w => FinMap.has k w) (fun w k => FinMap.lookup w k) st.catalog st.snapCommitted
    st.snapTs th.logReadPrefix th.noVersion th.txnVersion RT CT κ D s h_log_read_zero h_log_read_hit
    h_log_read_miss h_ops_write_val h_ops_local_read h_ops_read_val h_ops_gamma h_ops_cat h_ops_w_log
    h_log_committed h_log_fcw h_log_w_val h_log_w_ops h_log_ct_rt hRT
    (fun S K I h1 h2 h3 h4 => ⟨hCTD S K I h1 h2 h3 h4, hCT S K I h1 h2 h3 h4⟩) hκD hκ hnd hmem hord hcut⟩

@[veil]
theorem ShardTxnCommit_snap_valid (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (txid : Type) [txid_dec_eq : DecidableEq.{1} txid]
    [txid_inhabited : Inhabited.{1} txid] (router : Type) [router_dec_eq : DecidableEq.{1} router]
    [router_inhabited : Inhabited.{1} router] (shard : Type) [shard_dec_eq : DecidableEq.{1} shard]
    [shard_inhabited : Inhabited.{1} shard] (operation : Type) [operation_dec_eq : DecidableEq.{1} operation]
    [operation_inhabited : Inhabited.{1} operation] (commitStamp : Type)
    [commitStamp_dec_eq : DecidableEq.{1} commitStamp] [commitStamp_inhabited : Inhabited.{1} commitStamp]
    (versionValue : Type) [versionValue_dec_eq : DecidableEq.{1} versionValue]
    [versionValue_inhabited : Inhabited.{1} versionValue] (participantSeq : Type)
    [participantSeq_dec_eq : DecidableEq.{1} participantSeq] [participantSeq_inhabited : Inhabited.{1} participantSeq]
    (request : Type) [request_dec_eq : DecidableEq.{1} request] [request_inhabited : Inhabited.{1} request]
    (logEntry : Type) [logEntry_dec_eq : DecidableEq.{1} logEntry] [logEntry_inhabited : Inhabited.{1} logEntry]
    (writeMap : Type) [writeMap_dec_eq : DecidableEq.{1} writeMap] [writeMap_inhabited : Inhabited.{1} writeMap]
    (snapshotMap : Type) [snapshotMap_dec_eq : DecidableEq.{1} snapshotMap]
    [snapshotMap_inhabited : Inhabited.{1} snapshotMap] [writes : TLA.FinMap key versionValue writeMap] (status : Type)
    [status_dec_eq : DecidableEq.{1} status] [status_inhabited : Inhabited.{1} status]
    [status_Enum : @status_EnumClass status] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (State.Label.toCodomain key txid router shard operation (List operation) commitStamp (List txid) versionValue
            participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
            (Finset Int) (Finset commitStamp) status __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf
        (@Theory key txid router shard operation (List operation) commitStamp (List txid) versionValue participantSeq
          (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap (Finset Int)
          (Finset commitStamp) status)
        ρ]
    [ShardTxnCommit_dec_0 :
      veil_delta%
        @MongoDB.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited) χ_rep]
    [ShardTxnCommit_dec_3 :
      veil_delta%
        @MongoDB.ShardTxnCommit._veil_dec_type_3 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 ShardTxnCommit_dec_3 s
          tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub)
        (@snap_valid ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq versionValue_inhabited
          participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited (List request)
          (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited snapshotMap
          snapshotMap_dec_eq snapshotMap_inhabited (Finset Int) (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
          (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB.proof_inst.timestamps)
          (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB.proof_inst.timestampMembers)
          (@_root_.MongoDB.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ χ_rep
          χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [snap_valid, maxex, snap_prep_log, lrp_append] (assumptions := [commit_fields, durable_commit_fields, log_read_miss])
  intro _ a _
  by_cases ha0 : a = th.noCommitStamp
  · simp only [ha0, if_true]
    intro mx hmx _ hact _ hab _
    have hle := pick_max (fun y => (∃ i, 1 ≤ i ∧ i ≤ ((st.log s).length:ℤ) ∧ th.logTs (listNth (st.log s) i) = y) ∨ ∃ t, (if st.snapActive s t = true then st.snapTs s t else 0) = y) mx th.emptyMaxChoice (by convert h_maxex s) (by convert hmx)
    have HQ : ∀ (T : txid) (K : key), ¬ tid = T → st.snapActive s T = true → (¬ th.logKind (th.makeCommit (th.snapshotWrites (st.snapValues s tid)) (mx+1) tid) = LogKind.prepare ∧ FinMap.has K (th.logData (th.makeCommit (th.snapshotWrites (st.snapValues s tid)) (mx+1) tid)) = true ∧ th.logTs (th.makeCommit (th.snapshotWrites (st.snapValues s tid)) (mx+1) tid) ≤ st.snapTs s T) → ∃ I : ℤ, 1 ≤ I ∧ I ≤ ((st.log s).length : ℤ) ∧ th.logKind (listNth (st.log s) I) = LogKind.prepare ∧ th.logTxn (listNth (st.log s) I) = tid ∧ th.logTxn (th.makeCommit (th.snapshotWrites (st.snapValues s tid)) (mx+1) tid) = tid := by
      intro T K _ hTa hQ
      exfalso
      have := hle (st.snapTs s T) (Or.inr ⟨T, by simp [hTa]⟩)
      have h3 := hQ.2.2
      rw [(h_commit_fields _ _ _).2.1] at h3
      omega
    generalize th.makeCommit (th.snapshotWrites (st.snapValues s tid)) (mx+1) tid = e at HQ ⊢
    have hkey : ∀ (K : key) (ts : ℤ), (¬ th.logKind e = LogKind.prepare → FinMap.has K (th.logData e) = true → ts < th.logTs e) → th.logReadPrefix (st.log s ++ [e]) K ts (((st.log s).length : ℤ) + 1) = th.logReadPrefix (st.log s) K ts ((st.log s).length : ℤ) := by
      intro K ts hc
      have hm := h_log_read_miss (st.log s ++ [e]) K ts (((st.log s).length : ℤ) + 1) (by omega) (by simp) (fun hk hh => by rw [pk_nth_append_last] at hk hh ⊢; exact hc hk hh)
      rw [hm, add_sub_cancel_right]
      exact h_lrp_append _ _ _ _ _ (Int.natCast_nonneg _) le_rfl
    intro S T K hne hTa hnw
    by_cases hS : s = S
    · subst hS
      simp only [if_true]
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      have hne' : ¬ tid = T := hne rfl
      by_cases hQ : (¬ th.logKind e = LogKind.prepare ∧ FinMap.has K (th.logData e) = true ∧ th.logTs e ≤ st.snapTs s T)
      · right
        obtain ⟨I, hI1, hI2, hI3, hI4, hI5⟩ := HQ T K hne' hTa hQ
        refine ⟨I, ?_, hI1, by omega, ((st.log s).length : ℤ) + 1, by omega, by omega, ?_, ?_, ?_, ?_, ?_, hnw⟩
        · rw [pk_nth_append_left _ _ I hI1 hI2, hI4]; exact hne'
        · rw [pk_nth_append_left _ _ I hI1 hI2]; exact hI3
        · rw [pk_nth_append_last]; exact hQ.1
        · rw [pk_nth_append_last, pk_nth_append_left _ _ I hI1 hI2, hI4]; exact hI5
        · rw [pk_nth_append_last]; exact hQ.2.2
        · rw [pk_nth_append_last]; exact hQ.2.1
      · have hk := hkey K (st.snapTs s T) (fun hk hh => by
          by_contra hlt
          exact hQ ⟨hk, hh, by omega⟩)
        rcases h_snap_valid s T K hTa hnw with h | ⟨i, hA, hi1, hi2, x, hx1, hx2, hk1, hk2, ht, hts, hhas, hnw'⟩
        · left; rw [h, hk]
        · right
          have e1 := pk_nth_append_left (st.log s) e i hi1 hi2
          have e2 := pk_nth_append_left (st.log s) e x hx1 hx2
          refine ⟨i, ?_, hi1, by omega, x, hx1, by omega, ?_, ?_, ?_, ?_, ?_, hnw'⟩
          · rw [e1]; exact hA
          · rw [e1]; exact hk1
          · rw [e2]; exact hk2
          · rw [e2, e1]; exact ht
          · rw [e2]; exact hts
          · rw [e2]; exact hhas
    · simp only [hS, if_false]
      exact h_snap_valid S T K hTa hnw
  · simp only [ha0, if_false]
    intro _ hact hprep hab hge _
    have HQ : ∀ (T : txid) (K : key), ¬ tid = T → st.snapActive s T = true → (¬ th.logKind (th.makeDurableCommit (th.snapshotWrites (st.snapValues s tid)) (th.stampValue a) tid (th.stampValue a)) = LogKind.prepare ∧ FinMap.has K (th.logData (th.makeDurableCommit (th.snapshotWrites (st.snapValues s tid)) (th.stampValue a) tid (th.stampValue a))) = true ∧ th.logTs (th.makeDurableCommit (th.snapshotWrites (st.snapValues s tid)) (th.stampValue a) tid (th.stampValue a)) ≤ st.snapTs s T) → ∃ I : ℤ, 1 ≤ I ∧ I ≤ ((st.log s).length : ℤ) ∧ th.logKind (listNth (st.log s) I) = LogKind.prepare ∧ th.logTxn (listNth (st.log s) I) = tid ∧ th.logTxn (th.makeDurableCommit (th.snapshotWrites (st.snapValues s tid)) (th.stampValue a) tid (th.stampValue a)) = tid := by
      intro T K _ hTa hQ
      obtain ⟨I, hI1, hI2, hI3, hI4⟩ := h_snap_prep_log s tid hact hprep
      exact ⟨I, hI1, hI2, hI3, hI4, (h_durable_commit_fields _ _ _ _).2.2.1⟩
    generalize th.makeDurableCommit (th.snapshotWrites (st.snapValues s tid)) (th.stampValue a) tid (th.stampValue a) = e at HQ ⊢
    have hkey : ∀ (K : key) (ts : ℤ), (¬ th.logKind e = LogKind.prepare → FinMap.has K (th.logData e) = true → ts < th.logTs e) → th.logReadPrefix (st.log s ++ [e]) K ts (((st.log s).length : ℤ) + 1) = th.logReadPrefix (st.log s) K ts ((st.log s).length : ℤ) := by
      intro K ts hc
      have hm := h_log_read_miss (st.log s ++ [e]) K ts (((st.log s).length : ℤ) + 1) (by omega) (by simp) (fun hk hh => by rw [pk_nth_append_last] at hk hh ⊢; exact hc hk hh)
      rw [hm, add_sub_cancel_right]
      exact h_lrp_append _ _ _ _ _ (Int.natCast_nonneg _) le_rfl
    intro S T K hne hTa hnw
    by_cases hS : s = S
    · subst hS
      simp only [if_true]
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      have hne' : ¬ tid = T := hne rfl
      by_cases hQ : (¬ th.logKind e = LogKind.prepare ∧ FinMap.has K (th.logData e) = true ∧ th.logTs e ≤ st.snapTs s T)
      · right
        obtain ⟨I, hI1, hI2, hI3, hI4, hI5⟩ := HQ T K hne' hTa hQ
        refine ⟨I, ?_, hI1, by omega, ((st.log s).length : ℤ) + 1, by omega, by omega, ?_, ?_, ?_, ?_, ?_, hnw⟩
        · rw [pk_nth_append_left _ _ I hI1 hI2, hI4]; exact hne'
        · rw [pk_nth_append_left _ _ I hI1 hI2]; exact hI3
        · rw [pk_nth_append_last]; exact hQ.1
        · rw [pk_nth_append_last, pk_nth_append_left _ _ I hI1 hI2, hI4]; exact hI5
        · rw [pk_nth_append_last]; exact hQ.2.2
        · rw [pk_nth_append_last]; exact hQ.2.1
      · have hk := hkey K (st.snapTs s T) (fun hk hh => by
          by_contra hlt
          exact hQ ⟨hk, hh, by omega⟩)
        rcases h_snap_valid s T K hTa hnw with h | ⟨i, hA, hi1, hi2, x, hx1, hx2, hk1, hk2, ht, hts, hhas, hnw'⟩
        · left; rw [h, hk]
        · right
          have e1 := pk_nth_append_left (st.log s) e i hi1 hi2
          have e2 := pk_nth_append_left (st.log s) e x hx1 hx2
          refine ⟨i, ?_, hi1, by omega, x, hx1, by omega, ?_, ?_, ?_, ?_, ?_, hnw'⟩
          · rw [e1]; exact hA
          · rw [e1]; exact hk1
          · rw [e2]; exact hk2
          · rw [e2, e1]; exact ht
          · rw [e2]; exact hts
          · rw [e2]; exact hhas
    · simp only [hS, if_false]
      exact h_snap_valid S T K hTa hnw
end InVeilProofs

#shrink_vc_premises "results/ablation/abstraction/proofs/mongodb-distributed-transactions-direct/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end MongoDB
