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

-- lemma module mdb_snapshot_isolation
section
theorem mdb_listNth_eq {α : Type} [Inhabited α] (l : List α) (i : ℤ) (h1 : 1 ≤ i)
    (h2 : i ≤ (l.length : ℤ)) : TLA.listNth l i = l[(i - 1).toNat]'(by omega) := by
  rw [TLA.listNth_of_pos _ h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

theorem mdb_mem_iff_listNth {α : Type} [Inhabited α] (l : List α) (x : α) :
    x ∈ l ↔ ∃ i : ℤ, 1 ≤ i ∧ i ≤ (l.length : ℤ) ∧ TLA.listNth l i = x := by
  constructor
  · intro h
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp h
    refine ⟨(n : ℤ) + 1, by omega, by omega, ?_⟩
    rw [mdb_listNth_eq _ _ (by omega) (by omega)]
    congr 1
    omega
  · rintro ⟨i, h1, h2, rfl⟩
    rw [mdb_listNth_eq _ _ h1 h2]
    exact List.getElem_mem _

theorem mdb_int_max {P : ℤ → Prop} (B : ℤ) (hB : ∀ i, P i → i ≤ B) (hex : ∃ i, P i) :
    ∃ m, P m ∧ ∀ i, P i → i ≤ m := by
  classical
  have hex' : ∃ n : ℕ, P (B - n) := by
    obtain ⟨i, hi⟩ := hex
    refine ⟨(B - i).toNat, ?_⟩
    have := hB i hi
    have e : B - ((B - i).toNat : ℤ) = i := by omega
    rw [e]; exact hi
  refine ⟨B - Nat.find hex', Nat.find_spec hex', ?_⟩
  intro i hi
  have hle := hB i hi
  have := Nat.find_min' hex' (m := (B - i).toNat) (by
    have e : B - ((B - i).toNat : ℤ) = i := by omega
    rw [e]; exact hi)
  omega

theorem mdb_int_min {P : ℤ → Prop} (B : ℤ) (hB : ∀ i, P i → B ≤ i) (hex : ∃ i, P i) :
    ∃ m, P m ∧ ∀ i, P i → m ≤ i := by
  obtain ⟨m, hm, hmax⟩ := mdb_int_max (P := fun i => P (-i)) (-B)
    (fun i hi => by have := hB _ hi; omega) (by obtain ⟨i, hi⟩ := hex; exact ⟨-i, by simpa using hi⟩)
  refine ⟨-m, hm, fun i hi => ?_⟩
  have := hmax (-i) (by simpa using hi)
  omega

/-- A duplicate-free list with the members of `L`, sorted by `κ`. -/
theorem mdb_sorted_exists {α : Type} [Inhabited α] (κ : α → ℤ) (L : List α) :
    ∃ s : List α,
      (∀ a b : ℤ, 1 ≤ a → a ≤ (s.length : ℤ) → 1 ≤ b → b ≤ (s.length : ℤ) →
        TLA.listNth s a = TLA.listNth s b → a = b) ∧
      (∀ x, x ∈ L ↔ ∃ a : ℤ, 1 ≤ a ∧ a ≤ (s.length : ℤ) ∧ TLA.listNth s a = x) ∧
      (∀ a b : ℤ, 1 ≤ a → a ≤ (s.length : ℤ) → 1 ≤ b → b ≤ (s.length : ℤ) → a < b →
        κ (TLA.listNth s a) ≤ κ (TLA.listNth s b)) := by
  classical
  have hnd : (L.dedup.mergeSort (fun a b => decide (κ a ≤ κ b))).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_dedup L)
  have hp := List.pairwise_mergeSort (le := fun a b => decide (κ a ≤ κ b))
      (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) L.dedup
  have hmem : ∀ x, x ∈ L.dedup.mergeSort (fun a b => decide (κ a ≤ κ b)) ↔ x ∈ L := by
    intro x; simp [List.mem_mergeSort, List.mem_dedup]
  generalize L.dedup.mergeSort (fun a b => decide (κ a ≤ κ b)) = s at hnd hp hmem
  rw [List.pairwise_iff_getElem] at hp
  refine ⟨s, ?_, ?_, ?_⟩
  · intro a b ha1 ha2 hb1 hb2 heq
    rw [mdb_listNth_eq _ _ ha1 ha2, mdb_listNth_eq _ _ hb1 hb2] at heq
    have := (List.Nodup.getElem_inj_iff hnd).mp heq
    omega
  · intro x
    rw [← mdb_mem_iff_listNth, hmem]
  · intro a b ha1 ha2 hb1 hb2 hab
    rw [mdb_listNth_eq _ _ ha1 ha2, mdb_listNth_eq _ _ hb1 hb2]
    have := hp (a - 1).toNat (b - 1).toNat (by omega) (by omega) (by omega)
    simpa using this

/-- In a list sorted by `κ`, the entries below a threshold form a prefix. -/
theorem mdb_threshold {α : Type} [Inhabited α] (κ : α → ℤ) (s : List α)
    (hs : ∀ a b : ℤ, 1 ≤ a → a ≤ (s.length : ℤ) → 1 ≤ b → b ≤ (s.length : ℤ) → a < b →
        κ (TLA.listNth s a) ≤ κ (TLA.listNth s b)) (θ : ℤ) :
    ∃ n : ℤ, 0 ≤ n ∧ n ≤ (s.length : ℤ) ∧
      ∀ a : ℤ, 1 ≤ a → a ≤ (s.length : ℤ) → (a ≤ n ↔ κ (TLA.listNth s a) < θ) := by
  classical
  by_cases hex : ∃ a : ℤ, (1 ≤ a ∧ a ≤ (s.length : ℤ)) ∧ θ ≤ κ (TLA.listNth s a)
  · obtain ⟨a0, ⟨⟨h01, h02⟩, h0θ⟩, h0min⟩ := mdb_int_min (P := fun a => (1 ≤ a ∧ a ≤ (s.length : ℤ)) ∧ θ ≤ κ (TLA.listNth s a)) 1
      (fun i hi => hi.1.1) hex
    refine ⟨a0 - 1, by omega, by omega, ?_⟩
    intro a ha1 ha2
    constructor
    · intro hle
      by_contra hc
      have := h0min a ⟨⟨ha1, ha2⟩, by omega⟩
      omega
    · intro hlt
      by_contra hc
      rcases lt_or_eq_of_le (show a0 ≤ a by omega) with h | h
      · have := hs a0 a h01 h02 ha1 ha2 h
        omega
      · subst h
        omega
  · refine ⟨s.length, by omega, le_refl _, ?_⟩
    intro a ha1 ha2
    constructor
    · intro _
      by_contra hc
      exact hex ⟨a, ⟨ha1, ha2⟩, by omega⟩
    · intro _; exact ha2

/-- `logReadPrefix l k ts n` is the value of the last qualifying entry among the first `n`, or `noVersion`. -/
theorem mdb_logReadPrefix_char {key versionValue logEntry writeMap : Type} [Inhabited logEntry]
    [TLA.FinMap key versionValue writeMap]
    {noVersion : versionValue} {logKind : logEntry → MongoDBData.LogKind} {logTs : logEntry → ℤ}
    {logData : logEntry → writeMap} {logReadPrefix : List logEntry → key → ℤ → ℤ → versionValue}
    (h_log_read_zero : ∀ (l : List logEntry) (k : key) (ts : ℤ), logReadPrefix l k ts 0 = noVersion)
    (h_log_read_hit : ∀ (l : List logEntry) (k : key) (ts i : ℤ), 1 ≤ i → i ≤ ↑l.length →
      ¬logKind (TLA.listNth l i) = MongoDBData.LogKind.prepare →
      TLA.FinMap.has k (logData (TLA.listNth l i)) = true → logTs (TLA.listNth l i) ≤ ts →
      logReadPrefix l k ts i = TLA.FinMap.lookup (logData (TLA.listNth l i)) k)
    (h_log_read_miss : ∀ (l : List logEntry) (k : key) (ts i : ℤ), 1 ≤ i → i ≤ ↑l.length →
      (¬logKind (TLA.listNth l i) = MongoDBData.LogKind.prepare →
        TLA.FinMap.has k (logData (TLA.listNth l i)) = true → ts < logTs (TLA.listNth l i)) →
      logReadPrefix l k ts i = logReadPrefix l k ts (i - 1))
    (l : List logEntry) (k : key) (ts : ℤ) :
    ∀ n : ℕ, n ≤ l.length →
      ((∀ j : ℤ, 1 ≤ j → j ≤ n → ¬ (¬logKind (TLA.listNth l j) = MongoDBData.LogKind.prepare ∧
          TLA.FinMap.has k (logData (TLA.listNth l j)) = true ∧ logTs (TLA.listNth l j) ≤ ts)) ∧
        logReadPrefix l k ts n = noVersion) ∨
      (∃ i : ℤ, 1 ≤ i ∧ i ≤ n ∧ (¬logKind (TLA.listNth l i) = MongoDBData.LogKind.prepare ∧
          TLA.FinMap.has k (logData (TLA.listNth l i)) = true ∧ logTs (TLA.listNth l i) ≤ ts) ∧
        (∀ j : ℤ, 1 ≤ j → j ≤ n → (¬logKind (TLA.listNth l j) = MongoDBData.LogKind.prepare ∧
          TLA.FinMap.has k (logData (TLA.listNth l j)) = true ∧ logTs (TLA.listNth l j) ≤ ts) → j ≤ i) ∧
        logReadPrefix l k ts n = TLA.FinMap.lookup (logData (TLA.listNth l i)) k) := by
  intro n
  induction n with
  | zero =>
    intro _
    left
    exact ⟨fun j h1 h2 => by omega, by simpa using h_log_read_zero l k ts⟩
  | succ n ih =>
    intro hn
    have ih := ih (by omega)
    by_cases hq : (¬logKind (TLA.listNth l ((n : ℤ) + 1)) = MongoDBData.LogKind.prepare ∧
        TLA.FinMap.has k (logData (TLA.listNth l ((n : ℤ) + 1))) = true ∧
        logTs (TLA.listNth l ((n : ℤ) + 1)) ≤ ts)
    · right
      refine ⟨(n : ℤ) + 1, by omega, by push_cast; omega, hq, fun j _ hj _ => by push_cast at hj; omega, ?_⟩
      push_cast
      exact h_log_read_hit l k ts ((n : ℤ) + 1) (by omega) (by omega) hq.1 hq.2.1 hq.2.2
    · have hm : logReadPrefix l k ts ((n + 1 : ℕ) : ℤ) = logReadPrefix l k ts n := by
        have := h_log_read_miss l k ts ((n : ℤ) + 1) (by omega) (by omega) (by
          intro h1 h2
          by_contra h3
          exact hq ⟨h1, h2, by omega⟩)
        push_cast
        simpa using this
      rcases ih with ⟨hnone, hv⟩ | ⟨i, hi1, hi2, hiq, himax, hv⟩
      · left
        refine ⟨fun j h1 h2 hjq => ?_, by rw [hm, hv]⟩
        rcases (show j ≤ n ∨ j = (n : ℤ) + 1 by push_cast at h2; omega) with h | h
        · exact hnone j h1 h hjq
        · subst h; exact hq hjq
      · right
        refine ⟨i, hi1, by push_cast; omega, hiq, fun j h1 h2 hjq => ?_, by rw [hm, hv]⟩
        rcases (show j ≤ n ∨ j = (n : ℤ) + 1 by push_cast at h2; omega) with h | h
        · exact himax j h1 h hjq
        · subst h; exact absurd hjq hq

theorem mdb_si_core {key txid router shard operation commitStamp versionValue participantSeq
      logEntry writeMap snapshotMap : Type}
    [Inhabited txid] [Inhabited operation] [Inhabited logEntry]
    [TLA.FinMap key versionValue writeMap]
    {noVersion : versionValue} {txnVersion : txid → versionValue}
    {participantsLen : participantSeq → ℤ} {participantShard : participantSeq → ℤ → shard}
    {participantOps : participantSeq → ℤ → MongoDBData.OpSet}
    {hasParticipant : participantSeq → shard → Bool}
    {logKind : logEntry → MongoDBData.LogKind} {logTs : logEntry → ℤ} {logTxn : logEntry → txid}
    {logData : logEntry → writeMap}
    {snapshotHasWrite : snapshotMap → key → Bool}
    {logReadPrefix : List logEntry → key → ℤ → ℤ → versionValue}
    {operationKind : operation → MongoDBData.OpKind} {operationKey : operation → key}
    {operationValue : operation → versionValue}
    {noCommitStamp : commitStamp} {stampValue : commitStamp → ℤ} {emptyMaxChoice : ℤ}
    {rTxnReadTs : router → txid → commitStamp} {rInCommit : router → txid → Bool}
    {rParticipants : router → txid → participantSeq}
    {shardOps : shard → txid → List operation} {ops : txid → List operation}
    {catalog : key → shard} {log : shard → List logEntry}
    {snapActive snapCommitted snapAborted snapPrepared : shard → txid → Bool}
    {snapTs snapPrepareTs : shard → txid → ℤ} {snapValues : shard → txid → snapshotMap}
    (h_has_participant : ∀ (p : participantSeq) (s : shard),
      hasParticipant p s = true ↔ ∃ i, 1 ≤ i ∧ i ≤ participantsLen p ∧ participantShard p i = s)
    (h_log_read_zero : ∀ (l : List logEntry) (k : key) (ts : ℤ), logReadPrefix l k ts 0 = noVersion)
    (h_log_read_hit : ∀ (l : List logEntry) (k : key) (ts i : ℤ), 1 ≤ i → i ≤ ↑l.length →
      ¬logKind (TLA.listNth l i) = MongoDBData.LogKind.prepare →
      TLA.FinMap.has k (logData (TLA.listNth l i)) = true → logTs (TLA.listNth l i) ≤ ts →
      logReadPrefix l k ts i = TLA.FinMap.lookup (logData (TLA.listNth l i)) k)
    (h_log_read_miss : ∀ (l : List logEntry) (k : key) (ts i : ℤ), 1 ≤ i → i ≤ ↑l.length →
      (¬logKind (TLA.listNth l i) = MongoDBData.LogKind.prepare →
        TLA.FinMap.has k (logData (TLA.listNth l i)) = true → ts < logTs (TLA.listNth l i)) →
      logReadPrefix l k ts i = logReadPrefix l k ts (i - 1))
    (h_AgR3 : ∀ (s : shard) (t : txid),
      snapActive s t = true ∨ snapCommitted s t = true ∨ snapAborted s t = true →
        ∃ r, ¬rTxnReadTs r t = noCommitStamp ∧
          hasParticipant (rParticipants r t) s = true ∧ snapTs s t = stampValue (rTxnReadTs r t))
    (h_AgC4 : ∃ q : List txid, ∀ (t : txid), ¬ops t = [] ↔ ∃ n, 1 ≤ n ∧ n ≤ ↑q.length ∧ TLA.listNth q n = t)
    (h_AgC1_committed : ∀ (t : txid) (i : ℤ), 1 ≤ i → i ≤ ↑(ops t).length →
      snapCommitted (catalog (operationKey (TLA.listNth (ops t) i))) t = true)
    (h_AgC1_shard_op : ∀ (t : txid) (i : ℤ), 1 ≤ i → i ≤ ↑(ops t).length →
      ∃ j, 1 ≤ j ∧ j ≤ ↑(shardOps (catalog (operationKey (TLA.listNth (ops t) i))) t).length ∧
        TLA.listNth (shardOps (catalog (operationKey (TLA.listNth (ops t) i))) t) j = TLA.listNth (ops t) i)
    (h_AgC1_version : ∀ (t : txid) (i : ℤ), 1 ≤ i → i ≤ ↑(ops t).length →
      operationKind (TLA.listNth (ops t) i) = MongoDBData.OpKind.write →
        operationValue (TLA.listNth (ops t) i) = txnVersion t)
    (h_AgC2 : ∀ (s : shard) (t : txid), snapCommitted s t = true →
      ∀ (j : ℤ), 1 ≤ j → j ≤ ↑(shardOps s t).length →
        ∃ i, 1 ≤ i ∧ i ≤ ↑(ops t).length ∧ TLA.listNth (ops t) i = TLA.listNth (shardOps s t) j)
    (h_AgO2_shard : ∀ (s : shard) (t : txid) (i : ℤ), 1 ≤ i → i ≤ ↑(shardOps s t).length →
      catalog (operationKey (TLA.listNth (shardOps s t) i)) = s)
    (h_AgS4 : ∀ (s : shard) (i : ℤ), 1 ≤ i → i ≤ ↑(log s).length →
      ¬logKind (TLA.listNth (log s) i) = MongoDBData.LogKind.prepare →
        snapCommitted s (logTxn (TLA.listNth (log s) i)) = true)
    (h_AgS5 : ∀ (s : shard) (t : txid), snapCommitted s t = true →
      ∃ i, 1 ≤ i ∧ i ≤ ↑(log s).length ∧
        ¬logKind (TLA.listNth (log s) i) = MongoDBData.LogKind.prepare ∧ logTxn (TLA.listNth (log s) i) = t)
    (h_AgS10_has : ∀ (s : shard) (i : ℤ), 1 ≤ i → i ≤ ↑(log s).length →
      ¬logKind (TLA.listNth (log s) i) = MongoDBData.LogKind.prepare →
        ∀ (k : key), TLA.FinMap.has k (logData (TLA.listNth (log s) i)) = true →
          snapshotHasWrite (snapValues s (logTxn (TLA.listNth (log s) i))) k = true)
    (h_AgS10_write : ∀ (s : shard) (i : ℤ), 1 ≤ i → i ≤ ↑(log s).length →
      ¬logKind (TLA.listNth (log s) i) = MongoDBData.LogKind.prepare →
        ∀ (k : key), snapshotHasWrite (snapValues s (logTxn (TLA.listNth (log s) i))) k = true →
          TLA.FinMap.has k (logData (TLA.listNth (log s) i)) = true)
    (h_AgS10_version : ∀ (s : shard) (i : ℤ), 1 ≤ i → i ≤ ↑(log s).length →
      ¬logKind (TLA.listNth (log s) i) = MongoDBData.LogKind.prepare →
        ∀ (k : key), TLA.FinMap.has k (logData (TLA.listNth (log s) i)) = true →
          TLA.FinMap.lookup (logData (TLA.listNth (log s) i)) k = txnVersion (logTxn (TLA.listNth (log s) i)))
    (h_AgS3_not_aborted : ∀ (s : shard) (t : txid), snapCommitted s t = true → snapAborted s t = false)
    (h_AgR1 : ∀ (t : txid) (r1 r2 : router), ¬rTxnReadTs r1 t = noCommitStamp →
      ¬rTxnReadTs r2 t = noCommitStamp → r1 = r2)
    (h_AgR4 : ∀ (s : shard) (t : txid),
      snapActive s t = true ∨ snapCommitted s t = true ∨ snapAborted s t = true →
        ∀ (x : key), snapshotHasWrite (snapValues s t) x = true →
          ∃ r, ¬rTxnReadTs r t = noCommitStamp ∧
            ∃ i, 1 ≤ i ∧ i ≤ participantsLen (rParticipants r t) ∧
              participantShard (rParticipants r t) i = s ∧ (participantOps (rParticipants r t) i).hasWrite = true)
    (h_AgC3_own : ∀ (t : txid) (i : ℤ), 1 ≤ i → i ≤ ↑(ops t).length →
      operationKind (TLA.listNth (ops t) i) = MongoDBData.OpKind.read →
        ∀ (x : ℤ), 1 ≤ x → x ≤ i - 1 → operationKind (TLA.listNth (ops t) x) = MongoDBData.OpKind.write →
          operationKey (TLA.listNth (ops t) x) = operationKey (TLA.listNth (ops t) i) →
            operationValue (TLA.listNth (ops t) i) = txnVersion t)
    (h_AgC3_srv : ∀ (t : txid) (i : ℤ), 1 ≤ i → i ≤ ↑(ops t).length →
      operationKind (TLA.listNth (ops t) i) = MongoDBData.OpKind.read →
        (∀ (x : ℤ), 1 ≤ x → x ≤ i - 1 → operationKind (TLA.listNth (ops t) x) = MongoDBData.OpKind.write →
          ¬operationKey (TLA.listNth (ops t) x) = operationKey (TLA.listNth (ops t) i)) →
        operationValue (TLA.listNth (ops t) i) =
          logReadPrefix (log (catalog (operationKey (TLA.listNth (ops t) i))))
            (operationKey (TLA.listNth (ops t) i))
            (snapTs (catalog (operationKey (TLA.listNth (ops t) i))) t)
            ↑(log (catalog (operationKey (TLA.listNth (ops t) i)))).length)
    (h_AgO3_op : ∀ (s : shard) (t : txid),
      snapActive s t = true ∨ snapCommitted s t = true ∨ snapAborted s t = true →
        snapAborted s t = false → ∀ (k : key), snapshotHasWrite (snapValues s t) k = true →
          ∃ i, 1 ≤ i ∧ i ≤ ↑(shardOps s t).length ∧
            operationKind (TLA.listNth (shardOps s t) i) = MongoDBData.OpKind.write ∧
              operationKey (TLA.listNth (shardOps s t) i) = k)
    (h_AgO3_snap : ∀ (s : shard) (t : txid),
      snapActive s t = true ∨ snapCommitted s t = true ∨ snapAborted s t = true →
        snapAborted s t = false → ∀ (k : key) (x : ℤ), 1 ≤ x → x ≤ ↑(shardOps s t).length →
          operationKind (TLA.listNth (shardOps s t) x) = MongoDBData.OpKind.write →
            operationKey (TLA.listNth (shardOps s t) x) = k → snapshotHasWrite (snapValues s t) k = true)
    (h_AgS6 : ∀ (s : shard) (i : ℤ), 1 ≤ i → i ≤ ↑(log s).length → ∀ (j : ℤ), 1 ≤ j → j ≤ ↑(log s).length →
      ¬logKind (TLA.listNth (log s) i) = MongoDBData.LogKind.prepare →
        ¬logKind (TLA.listNth (log s) j) = MongoDBData.LogKind.prepare →
          logTxn (TLA.listNth (log s) i) = logTxn (TLA.listNth (log s) j) → i = j)
    (h_AgS8 : ∀ (s : shard) (i : ℤ), 1 ≤ i → i ≤ ↑(log s).length →
      ¬logKind (TLA.listNth (log s) i) = MongoDBData.LogKind.prepare →
        snapTs s (logTxn (TLA.listNth (log s) i)) < logTs (TLA.listNth (log s) i))
    (h_AgS14 : ∀ (s : shard) (k : key) (i : ℤ), 1 ≤ i → i ≤ ↑(log s).length →
      ∀ (j : ℤ), 1 ≤ j → j ≤ ↑(log s).length → i < j →
        ¬logKind (TLA.listNth (log s) i) = MongoDBData.LogKind.prepare →
          TLA.FinMap.has k (logData (TLA.listNth (log s) i)) = true →
            ¬logKind (TLA.listNth (log s) j) = MongoDBData.LogKind.prepare →
              TLA.FinMap.has k (logData (TLA.listNth (log s) j)) = true →
                logTs (TLA.listNth (log s) i) ≤ snapTs s (logTxn (TLA.listNth (log s) j)))
    (h_AgK6 : ∀ (s : shard) (i : ℤ), 1 ≤ i → i ≤ ↑(log s).length →
      ¬logKind (TLA.listNth (log s) i) = MongoDBData.LogKind.prepare →
        ∃ r, ¬rTxnReadTs r (logTxn (TLA.listNth (log s) i)) = noCommitStamp ∧
          rInCommit r (logTxn (TLA.listNth (log s) i)) = true ∧
            (snapPrepared s (logTxn (TLA.listNth (log s) i)) = true →
                (∀ (p : shard), hasParticipant (rParticipants r (logTxn (TLA.listNth (log s) i))) p = true →
                    (snapActive p (logTxn (TLA.listNth (log s) i)) = true ∨
                        snapCommitted p (logTxn (TLA.listNth (log s) i)) = true ∨
                          snapAborted p (logTxn (TLA.listNth (log s) i)) = true) ∧
                      snapPrepared p (logTxn (TLA.listNth (log s) i)) = true) ∧
                  (((∃ p, hasParticipant (rParticipants r (logTxn (TLA.listNth (log s) i))) p = true ∧
                          snapPrepareTs p (logTxn (TLA.listNth (log s) i)) = logTs (TLA.listNth (log s) i)) ∧
                      ∀ (a : shard), hasParticipant (rParticipants r (logTxn (TLA.listNth (log s) i))) a = true →
                        snapPrepareTs a (logTxn (TLA.listNth (log s) i)) ≤ logTs (TLA.listNth (log s) i)) ∨
                    (∀ (x : shard), hasParticipant (rParticipants r (logTxn (TLA.listNth (log s) i))) x = true →
                        ∃ x_1, hasParticipant (rParticipants r (logTxn (TLA.listNth (log s) i))) x_1 = true ∧
                          snapPrepareTs x (logTxn (TLA.listNth (log s) i)) <
                            snapPrepareTs x_1 (logTxn (TLA.listNth (log s) i))) ∧
                      logTs (TLA.listNth (log s) i) = emptyMaxChoice)) ∧
              (snapPrepared s (logTxn (TLA.listNth (log s) i)) = false →
                participantsLen (rParticipants r (logTxn (TLA.listNth (log s) i))) = 1 ∨
                  ∀ (i_1 : ℤ), 1 ≤ i_1 → i_1 ≤ participantsLen (rParticipants r (logTxn (TLA.listNth (log s) i))) →
                    participantOps (rParticipants r (logTxn (TLA.listNth (log s) i))) i_1 =
                      MongoDBData.OpSet.singleton MongoDBData.ReqOp.read)) :
    ∃ s : List txid,
    (∀ (i j : ℤ), 1 ≤ i → i ≤ ↑s.length → 1 ≤ j → j ≤ ↑s.length → TLA.listNth s i = TLA.listNth s j → i = j) ∧
      (∀ (t : txid), ¬ops t = [] ↔ ∃ i, 1 ≤ i ∧ i ≤ ↑s.length ∧ TLA.listNth s i = t) ∧
        ∀ (j : ℤ), 1 ≤ j → j ≤ ↑s.length →
          ∃ cut, 0 ≤ cut ∧ cut ≤ j - 1 ∧
            (∀ (i : ℤ), 1 ≤ i → i ≤ ↑(ops (TLA.listNth s j)).length →
              operationKind (TLA.listNth (ops (TLA.listNth s j)) i) = MongoDBData.OpKind.read →
                (∃ j_1, 1 ≤ j_1 ∧ j_1 ≤ ↑(ops (TLA.listNth s j)).length ∧
                  (j_1 ≤ i - 1 ∧
                    (operationKind (TLA.listNth (ops (TLA.listNth s j)) j_1) = MongoDBData.OpKind.write ∧
                      operationKey (TLA.listNth (ops (TLA.listNth s j)) j_1) =
                        operationKey (TLA.listNth (ops (TLA.listNth s j)) i)) ∧
                    ∀ (j_2 : ℤ), 1 ≤ j_2 → j_2 ≤ ↑(ops (TLA.listNth s j)).length → j_2 ≤ i - 1 →
                      operationKind (TLA.listNth (ops (TLA.listNth s j)) j_2) = MongoDBData.OpKind.write →
                        operationKey (TLA.listNth (ops (TLA.listNth s j)) j_2) =
                          operationKey (TLA.listNth (ops (TLA.listNth s j)) i) → j_2 ≤ j_1) ∧
                  operationValue (TLA.listNth (ops (TLA.listNth s j)) i) =
                    operationValue (TLA.listNth (ops (TLA.listNth s j)) j_1)) ∨
                (∀ (x : ℤ), 1 ≤ x → x ≤ ↑(ops (TLA.listNth s j)).length → x < i →
                  operationKind (TLA.listNth (ops (TLA.listNth s j)) x) = MongoDBData.OpKind.write →
                    ¬operationKey (TLA.listNth (ops (TLA.listNth s j)) x) =
                      operationKey (TLA.listNth (ops (TLA.listNth s j)) i)) ∧
                  ((∀ (x : ℤ), 1 ≤ x → x ≤ cut → ∀ (x_1 : ℤ), 1 ≤ x_1 → x_1 ≤ ↑(ops (TLA.listNth s x)).length →
                      operationKind (TLA.listNth (ops (TLA.listNth s x)) x_1) = MongoDBData.OpKind.write →
                        ¬operationKey (TLA.listNth (ops (TLA.listNth s x)) x_1) =
                          operationKey (TLA.listNth (ops (TLA.listNth s j)) i)) ∧
                    operationValue (TLA.listNth (ops (TLA.listNth s j)) i) = noVersion ∨
                  ∃ j_1, 1 ≤ j_1 ∧ j_1 ≤ cut ∧
                    (∀ (other : ℤ), 1 ≤ other → other ≤ cut → ∀ (x : ℤ), 1 ≤ x →
                      x ≤ ↑(ops (TLA.listNth s other)).length →
                        operationKind (TLA.listNth (ops (TLA.listNth s other)) x) = MongoDBData.OpKind.write →
                          operationKey (TLA.listNth (ops (TLA.listNth s other)) x) =
                            operationKey (TLA.listNth (ops (TLA.listNth s j)) i) → other ≤ j_1) ∧
                    ∃ i_1, 1 ≤ i_1 ∧ i_1 ≤ ↑(ops (TLA.listNth s j_1)).length ∧
                      (i_1 ≤ ↑(ops (TLA.listNth s j_1)).length ∧
                        (operationKind (TLA.listNth (ops (TLA.listNth s j_1)) i_1) = MongoDBData.OpKind.write ∧
                          operationKey (TLA.listNth (ops (TLA.listNth s j_1)) i_1) =
                            operationKey (TLA.listNth (ops (TLA.listNth s j)) i)) ∧
                        ∀ (j_2 : ℤ), 1 ≤ j_2 → j_2 ≤ ↑(ops (TLA.listNth s j_1)).length →
                          operationKind (TLA.listNth (ops (TLA.listNth s j_1)) j_2) = MongoDBData.OpKind.write →
                            operationKey (TLA.listNth (ops (TLA.listNth s j_1)) j_2) =
                              operationKey (TLA.listNth (ops (TLA.listNth s j)) i) → j_2 ≤ i_1) ∧
                      operationValue (TLA.listNth (ops (TLA.listNth s j)) i) =
                        operationValue (TLA.listNth (ops (TLA.listNth s j_1)) i_1))) ∧
              ∀ (earlier : ℤ), cut + 1 ≤ earlier → earlier ≤ j - 1 →
                ∀ (k : key) (x : ℤ), 1 ≤ x → x ≤ ↑(ops (TLA.listNth s earlier)).length →
                  operationKind (TLA.listNth (ops (TLA.listNth s earlier)) x) = MongoDBData.OpKind.write →
                    operationKey (TLA.listNth (ops (TLA.listNth s earlier)) x) = k →
                      ∀ (x : ℤ), 1 ≤ x → x ≤ ↑(ops (TLA.listNth s j)).length →
                        operationKind (TLA.listNth (ops (TLA.listNth s j)) x) = MongoDBData.OpKind.write →
                          ¬operationKey (TLA.listNth (ops (TLA.listNth s j)) x) = k := by
  classical
  -- (F1) one read timestamp per transaction, on every shard it committed on
  have F1 : ∀ (sh1 sh2 : shard) (u : txid), snapCommitted sh1 u = true → snapCommitted sh2 u = true →
      snapTs sh1 u = snapTs sh2 u := by
    intro sh1 sh2 u h1 h2
    obtain ⟨r1, hr1, -, hts1⟩ := h_AgR3 sh1 u (Or.inr (Or.inl h1))
    obtain ⟨r2, hr2, -, hts2⟩ := h_AgR3 sh2 u (Or.inr (Or.inl h2))
    have e := h_AgR1 u r1 r2 hr1 hr2
    subst e
    rw [hts1, hts2]
  -- (F5a) a write of key k in ops u: u committed on catalog k, wrote k there, and its commit entry has k
  have F5a : ∀ (u : txid) (k : key) (i : ℤ), 1 ≤ i → i ≤ ((ops u).length : ℤ) →
      operationKind (TLA.listNth (ops u) i) = MongoDBData.OpKind.write →
      operationKey (TLA.listNth (ops u) i) = k →
      snapCommitted (catalog k) u = true ∧ snapshotHasWrite (snapValues (catalog k) u) k = true ∧
      ∃ a : ℤ, 1 ≤ a ∧ a ≤ ((log (catalog k)).length : ℤ) ∧
        ¬logKind (TLA.listNth (log (catalog k)) a) = MongoDBData.LogKind.prepare ∧
        logTxn (TLA.listNth (log (catalog k)) a) = u ∧
        TLA.FinMap.has k (logData (TLA.listNth (log (catalog k)) a)) = true := by
    intro u k i h1 h2 hw hk
    have hc := h_AgC1_committed u i h1 h2
    obtain ⟨j, hj1, hj2, hjeq⟩ := h_AgC1_shard_op u i h1 h2
    rw [hk] at hc hj2 hjeq
    have hsw : snapshotHasWrite (snapValues (catalog k) u) k = true :=
      h_AgO3_snap (catalog k) u (Or.inr (Or.inl hc)) (h_AgS3_not_aborted _ _ hc) k j hj1 hj2
        (by rw [hjeq]; exact hw) (by rw [hjeq]; exact hk)
    obtain ⟨a, ha1, ha2, hace, hatx⟩ := h_AgS5 _ _ hc
    refine ⟨hc, hsw, a, ha1, ha2, hace, hatx, ?_⟩
    apply h_AgS10_write _ a ha1 ha2 hace
    rw [hatx]; exact hsw
  -- (F5b) a commit entry whose data has k: k lives on that shard and the transaction writes k
  have F5b : ∀ (sh : shard) (a : ℤ), 1 ≤ a → a ≤ ((log sh).length : ℤ) →
      ¬logKind (TLA.listNth (log sh) a) = MongoDBData.LogKind.prepare →
      ∀ k : key, TLA.FinMap.has k (logData (TLA.listNth (log sh) a)) = true →
      catalog k = sh ∧ ∃ i : ℤ, 1 ≤ i ∧ i ≤ ((ops (logTxn (TLA.listNth (log sh) a))).length : ℤ) ∧
        operationKind (TLA.listNth (ops (logTxn (TLA.listNth (log sh) a))) i) = MongoDBData.OpKind.write ∧
        operationKey (TLA.listNth (ops (logTxn (TLA.listNth (log sh) a))) i) = k := by
    intro sh a ha1 ha2 hace k hk
    have hc := h_AgS4 sh a ha1 ha2 hace
    have hsw := h_AgS10_has sh a ha1 ha2 hace k hk
    obtain ⟨j, hj1, hj2, hjw, hjk⟩ :=
      h_AgO3_op sh _ (Or.inr (Or.inl hc)) (h_AgS3_not_aborted _ _ hc) k hsw
    have hcat := h_AgO2_shard sh _ j hj1 hj2
    rw [hjk] at hcat
    obtain ⟨i, hi1, hi2, hieq⟩ := h_AgC2 sh _ hc j hj1 hj2
    exact ⟨hcat, i, hi1, hi2, by rw [hieq]; exact hjw, by rw [hieq]; exact hjk⟩
  -- (F3) a transaction with a write has one commit timestamp on all shards
  have F3 : ∀ (u : txid) (sh0 : shard) (k0 : key), snapCommitted sh0 u = true →
      snapshotHasWrite (snapValues sh0 u) k0 = true →
      ∀ (sh1 : shard) (a1 : ℤ), 1 ≤ a1 → a1 ≤ ((log sh1).length : ℤ) →
        ¬logKind (TLA.listNth (log sh1) a1) = MongoDBData.LogKind.prepare →
        logTxn (TLA.listNth (log sh1) a1) = u →
      ∀ (sh2 : shard) (a2 : ℤ), 1 ≤ a2 → a2 ≤ ((log sh2).length : ℤ) →
        ¬logKind (TLA.listNth (log sh2) a2) = MongoDBData.LogKind.prepare →
        logTxn (TLA.listNth (log sh2) a2) = u →
      logTs (TLA.listNth (log sh1) a1) = logTs (TLA.listNth (log sh2) a2) := by
    intro u sh0 k0 hc0 hsw0 sh1 a1 h11 h12 hce1 htx1 sh2 a2 h21 h22 hce2 htx2
    obtain ⟨r1, hr1, -, hP1, hN1⟩ := h_AgK6 sh1 a1 h11 h12 hce1
    obtain ⟨r2, hr2, -, hP2, hN2⟩ := h_AgK6 sh2 a2 h21 h22 hce2
    rw [htx1] at hr1 hP1 hN1
    rw [htx2] at hr2 hP2 hN2
    have e12 := h_AgR1 u r1 r2 hr1 hr2
    subst e12
    obtain ⟨r0, hr0, iw, hiw1, hiw2, -, hiwW⟩ := h_AgR4 sh0 u (Or.inr (Or.inl hc0)) k0 hsw0
    have e01 := h_AgR1 u r0 r1 hr0 hr1
    subst e01
    have not_all_read : ¬ (∀ (i_1 : ℤ), 1 ≤ i_1 → i_1 ≤ participantsLen (rParticipants r0 u) →
        participantOps (rParticipants r0 u) i_1 = MongoDBData.OpSet.singleton MongoDBData.ReqOp.read) := by
      intro h
      have := h iw hiw1 hiw2
      rw [this] at hiwW
      simp [MongoDBData.OpSet.singleton] at hiwW
    have single : participantsLen (rParticipants r0 u) = 1 →
        logTs (TLA.listNth (log sh1) a1) = logTs (TLA.listNth (log sh2) a2) := by
      intro hlen
      have hsh : ∀ (sh : shard) (a : ℤ), 1 ≤ a → a ≤ ((log sh).length : ℤ) →
          ¬logKind (TLA.listNth (log sh) a) = MongoDBData.LogKind.prepare →
          logTxn (TLA.listNth (log sh) a) = u → participantShard (rParticipants r0 u) 1 = sh := by
        intro sh a ha1 ha2 hace hatx
        have hc := h_AgS4 sh a ha1 ha2 hace
        rw [hatx] at hc
        obtain ⟨r, hr, hpart, -⟩ := h_AgR3 sh u (Or.inr (Or.inl hc))
        have er := h_AgR1 u r r0 hr hr0
        subst er
        obtain ⟨i, hi1, hi2, hish⟩ := (h_has_participant _ _).mp hpart
        have hi : i = 1 := by omega
        subst hi
        exact hish
      have e1 := hsh sh1 a1 h11 h12 hce1 htx1
      have e2 := hsh sh2 a2 h21 h22 hce2 htx2
      rw [e1] at e2
      subst e2
      have := h_AgS6 sh1 a1 h11 h12 a2 h21 h22 hce1 hce2 (by rw [htx1, htx2])
      subst this
      rfl
    cases hp1 : snapPrepared sh1 u <;> cases hp2 : snapPrepared sh2 u
    · rcases hN1 hp1 with h | h
      · exact single h
      · exact absurd h not_all_read
    · rcases hN1 hp1 with h | h
      · exact single h
      · exact absurd h not_all_read
    · rcases hN2 hp2 with h | h
      · exact single h
      · exact absurd h not_all_read
    · obtain ⟨-, hm1⟩ := hP1 hp1
      obtain ⟨-, hm2⟩ := hP2 hp2
      rcases hm1 with ⟨⟨p1, hp1in, hp1ts⟩, hle1⟩ | ⟨hno1, he1⟩ <;>
        rcases hm2 with ⟨⟨p2, hp2in, hp2ts⟩, hle2⟩ | ⟨hno2, he2⟩
      · have := hle1 p2 hp2in; have := hle2 p1 hp1in; omega
      · obtain ⟨x, hxin, hxlt⟩ := hno2 p1 hp1in
        have := hle1 x hxin; omega
      · obtain ⟨x, hxin, hxlt⟩ := hno1 p2 hp2in
        have := hle2 x hxin; omega
      · rw [he1, he2]
  -- the commit timestamp `c u` and read timestamp `ρ u` of a transaction
  obtain ⟨c, hcspec⟩ : ∃ c : txid → ℤ, ∀ u, (∃ (sh : shard) (a : ℤ), 1 ≤ a ∧ a ≤ ((log sh).length : ℤ) ∧
      ¬logKind (TLA.listNth (log sh) a) = MongoDBData.LogKind.prepare ∧
      logTxn (TLA.listNth (log sh) a) = u) →
      ∃ (sh : shard) (a : ℤ), 1 ≤ a ∧ a ≤ ((log sh).length : ℤ) ∧
      ¬logKind (TLA.listNth (log sh) a) = MongoDBData.LogKind.prepare ∧
      logTxn (TLA.listNth (log sh) a) = u ∧ logTs (TLA.listNth (log sh) a) = c u := by
    refine ⟨fun u => Classical.epsilon (fun m => ∃ (sh : shard) (a : ℤ), 1 ≤ a ∧
      a ≤ ((log sh).length : ℤ) ∧
      ¬logKind (TLA.listNth (log sh) a) = MongoDBData.LogKind.prepare ∧
      logTxn (TLA.listNth (log sh) a) = u ∧ logTs (TLA.listNth (log sh) a) = m), ?_⟩
    rintro u ⟨sh, a, h1, h2, h3, h4⟩
    beta_reduce
    apply Classical.epsilon_spec (p := fun m => ∃ (sh : shard) (a : ℤ), 1 ≤ a ∧
      a ≤ ((log sh).length : ℤ) ∧
      ¬logKind (TLA.listNth (log sh) a) = MongoDBData.LogKind.prepare ∧
      logTxn (TLA.listNth (log sh) a) = u ∧ logTs (TLA.listNth (log sh) a) = m)
    exact ⟨_, sh, a, h1, h2, h3, h4, rfl⟩
  obtain ⟨ρ, hρspec⟩ : ∃ ρ : txid → ℤ, ∀ u (sh : shard), snapCommitted sh u = true →
      ∃ sh' : shard, snapCommitted sh' u = true ∧ snapTs sh' u = ρ u := by
    refine ⟨fun u => Classical.epsilon (fun r => ∃ sh' : shard, snapCommitted sh' u = true ∧ snapTs sh' u = r), ?_⟩
    intro u sh h
    beta_reduce
    apply Classical.epsilon_spec (p := fun r => ∃ sh' : shard, snapCommitted sh' u = true ∧ snapTs sh' u = r)
    exact ⟨_, sh, h, rfl⟩
  have F2 : ∀ (u : txid) (sh : shard), snapCommitted sh u = true → ρ u = snapTs sh u := by
    intro u sh h
    obtain ⟨sh', h', e⟩ := hρspec u sh h
    rw [← e]
    exact F1 sh' sh u h' h
  have F4 : ∀ (u : txid) (sh0 : shard) (k0 : key), snapCommitted sh0 u = true →
      snapshotHasWrite (snapValues sh0 u) k0 = true →
      ∀ (sh : shard) (a : ℤ), 1 ≤ a → a ≤ ((log sh).length : ℤ) →
        ¬logKind (TLA.listNth (log sh) a) = MongoDBData.LogKind.prepare →
        logTxn (TLA.listNth (log sh) a) = u → c u = logTs (TLA.listNth (log sh) a) := by
    intro u sh0 k0 hc0 hsw0 sh a h1 h2 h3 h4
    obtain ⟨sh', a', h1', h2', h3', h4', h5'⟩ := hcspec u ⟨sh, a, h1, h2, h3, h4⟩
    rw [← h5']
    exact F3 u sh0 k0 hc0 hsw0 sh' a' h1' h2' h3' h4' sh a h1 h2 h3 h4
  -- sort key: writers by commit timestamp, read-only transactions just after their read timestamp
  obtain ⟨κ, hκW, hκR⟩ : ∃ κ : txid → ℤ,
      (∀ u, (∃ i : ℤ, 1 ≤ i ∧ i ≤ ((ops u).length : ℤ) ∧
        operationKind (TLA.listNth (ops u) i) = MongoDBData.OpKind.write) → κ u = 2 * c u) ∧
      (∀ u, ¬ (∃ i : ℤ, 1 ≤ i ∧ i ≤ ((ops u).length : ℤ) ∧
        operationKind (TLA.listNth (ops u) i) = MongoDBData.OpKind.write) → κ u = 2 * ρ u + 1) :=
    ⟨fun u => if (∃ i : ℤ, 1 ≤ i ∧ i ≤ ((ops u).length : ℤ) ∧
        operationKind (TLA.listNth (ops u) i) = MongoDBData.OpKind.write) then 2 * c u else 2 * ρ u + 1,
      fun u h => by simp [h], fun u h => by simp [h]⟩
  -- a writer's key: twice the commit timestamp of each of its commit entries
  have F4' : ∀ (u : txid) (k : key) (i : ℤ), 1 ≤ i → i ≤ ((ops u).length : ℤ) →
      operationKind (TLA.listNth (ops u) i) = MongoDBData.OpKind.write →
      operationKey (TLA.listNth (ops u) i) = k →
      ∀ (sh : shard) (a : ℤ), 1 ≤ a → a ≤ ((log sh).length : ℤ) →
        ¬logKind (TLA.listNth (log sh) a) = MongoDBData.LogKind.prepare →
        logTxn (TLA.listNth (log sh) a) = u → κ u = 2 * logTs (TLA.listNth (log sh) a) := by
    intro u k i h1 h2 hw hk sh a ha1 ha2 hace hatx
    obtain ⟨hc, hsw, -⟩ := F5a u k i h1 h2 hw hk
    rw [hκW u ⟨i, h1, h2, hw⟩, F4 u _ k hc hsw sh a ha1 ha2 hace hatx]
  -- (F7) every key is at least 2 * read timestamp + 1
  have F7 : ∀ u, ¬ops u = [] → 2 * ρ u + 1 ≤ κ u := by
    intro u hne
    by_cases hW : ∃ i : ℤ, 1 ≤ i ∧ i ≤ ((ops u).length : ℤ) ∧
        operationKind (TLA.listNth (ops u) i) = MongoDBData.OpKind.write
    · obtain ⟨i, h1, h2, hw⟩ := hW
      obtain ⟨hc, hsw, a, ha1, ha2, hace, hatx, -⟩ := F5a u _ i h1 h2 hw rfl
      have h8 := h_AgS8 _ a ha1 ha2 hace
      rw [hatx] at h8
      rw [F4' u _ i h1 h2 hw rfl _ a ha1 ha2 hace hatx, F2 u _ hc]
      omega
    · rw [hκR u hW]
  -- the order: AgC4's list, sorted by κ
  obtain ⟨q, hq⟩ := h_AgC4
  obtain ⟨s, hinj, hmem, hsorted⟩ := mdb_sorted_exists κ q
  have hin : ∀ t, ¬ops t = [] ↔ ∃ a : ℤ, 1 ≤ a ∧ a ≤ (s.length : ℤ) ∧ TLA.listNth s a = t := by
    intro t
    rw [hq t, ← mdb_mem_iff_listNth, hmem t]
  -- a transaction that writes key k is somewhere in the order
  have hpos : ∀ (u : txid) (x : ℤ), 1 ≤ x → x ≤ ((ops u).length : ℤ) →
      ∃ a : ℤ, 1 ≤ a ∧ a ≤ (s.length : ℤ) ∧ TLA.listNth s a = u := by
    intro u x hx1 hx2
    apply (hin u).mp
    intro h
    rw [h] at hx2
    simp at hx2
    omega
  refine ⟨s, hinj, hin, ?_⟩
  intro j hj1 hj2
  have hne : ¬ops (TLA.listNth s j) = [] := (hin _).mpr ⟨j, hj1, hj2, rfl⟩
  obtain ⟨n, hn0, hnlen, hncut⟩ := mdb_threshold κ s hsorted (2 * ρ (TLA.listNth s j) + 1)
  have hkt := F7 _ hne
  refine ⟨n, hn0, ?_, ?_, ?_⟩
  · -- the transaction itself is past the cut
    by_contra hcon
    have := (hncut j hj1 hj2).mp (by omega)
    omega
  · intro i hi1 hi2 hread
    by_cases hown : ∃ x : ℤ, 1 ≤ x ∧ x ≤ i - 1 ∧
        operationKind (TLA.listNth (ops (TLA.listNth s j)) x) = MongoDBData.OpKind.write ∧
        operationKey (TLA.listNth (ops (TLA.listNth s j)) x) =
          operationKey (TLA.listNth (ops (TLA.listNth s j)) i)
    · -- a local write before the read: it reads the transaction's own version
      left
      obtain ⟨j1, ⟨hj1a, hj1b, hj1w, hj1k⟩, hj1max⟩ := mdb_int_max (i - 1) (fun x hx => hx.2.1) hown
      refine ⟨j1, hj1a, by omega, ⟨hj1b, ⟨hj1w, hj1k⟩,
        fun j2 h21 h22 h23 h24 h25 => hj1max j2 ⟨h21, h23, h24, h25⟩⟩, ?_⟩
      rw [h_AgC3_own _ i hi1 hi2 hread j1 hj1a hj1b hj1w hj1k, h_AgC1_version _ j1 hj1a (by omega) hj1w]
    · right
      have hown' : ∀ (x : ℤ), 1 ≤ x → x ≤ i - 1 →
          operationKind (TLA.listNth (ops (TLA.listNth s j)) x) = MongoDBData.OpKind.write →
          ¬operationKey (TLA.listNth (ops (TLA.listNth s j)) x) =
            operationKey (TLA.listNth (ops (TLA.listNth s j)) i) := by
        intro x h1 h2 h3 h4; exact hown ⟨x, h1, h2, h3, h4⟩
      refine ⟨fun x h1 _ h3 h4 => hown' x h1 (by omega) h4, ?_⟩
      have hv := h_AgC3_srv _ i hi1 hi2 hread hown'
      have hct := h_AgC1_committed _ i hi1 hi2
      have hρt := F2 _ _ hct
      generalize operationKey (TLA.listNth (ops (TLA.listNth s j)) i) = k at hv hct hρt ⊢
      generalize operationValue (TLA.listNth (ops (TLA.listNth s j)) i) = v at hv ⊢
      rw [← hρt] at hv
      rcases mdb_logReadPrefix_char h_log_read_zero h_log_read_hit h_log_read_miss
          (log (catalog k)) k (ρ (TLA.listNth s j)) (log (catalog k)).length (le_refl _) with
        ⟨hnone, hvn⟩ | ⟨ist, hist1, hist2, ⟨histce, histk, histts⟩, histmax, hvl⟩
      · -- no committed write of k at or below the read timestamp: no writer of k before the cut
        left
        refine ⟨?_, by rw [hv, hvn]⟩
        intro x hx1 hxn x1 hx11 hx12 hx1w hx1k
        obtain ⟨-, -, au, hau1, hau2, hauce, hautx, hauk⟩ := F5a _ k x1 hx11 hx12 hx1w hx1k
        have hκu := F4' _ k x1 hx11 hx12 hx1w hx1k _ au hau1 hau2 hauce hautx
        have hlt := (hncut x hx1 (by omega)).mp hxn
        exact hnone au hau1 hau2 ⟨hauce, hauk, by omega⟩
      · -- the last such entry belongs to the last writer of k before the cut
        right
        obtain ⟨w, hw⟩ : ∃ w, logTxn (TLA.listNth (log (catalog k)) ist) = w := ⟨_, rfl⟩
        obtain ⟨-, x1, hx11, hx12, hx1w, hx1k⟩ := F5b _ ist hist1 hist2 histce k histk
        rw [hw] at hx12 hx1w hx1k
        have hκw := F4' w k x1 hx11 hx12 hx1w hx1k _ ist hist1 hist2 histce hw
        obtain ⟨pw, hpw1, hpw2, hpwe⟩ := hpos w x1 hx11 hx12
        have hpwn : pw ≤ n := (hncut pw hpw1 hpw2).mpr (by rw [hpwe]; omega)
        have hPw : ∃ x2 : ℤ, 1 ≤ x2 ∧ x2 ≤ ((ops (TLA.listNth s pw)).length : ℤ) ∧
            operationKind (TLA.listNth (ops (TLA.listNth s pw)) x2) = MongoDBData.OpKind.write ∧
            operationKey (TLA.listNth (ops (TLA.listNth s pw)) x2) = k := by
          rw [hpwe]; exact ⟨x1, hx11, hx12, hx1w, hx1k⟩
        obtain ⟨pst, ⟨hpst1, hpstn, x2, hx21, hx22, hx2w, hx2k⟩, hpstmax⟩ :=
          mdb_int_max (P := fun p => 1 ≤ p ∧ p ≤ n ∧ ∃ x2 : ℤ, 1 ≤ x2 ∧
            x2 ≤ ((ops (TLA.listNth s p)).length : ℤ) ∧
            operationKind (TLA.listNth (ops (TLA.listNth s p)) x2) = MongoDBData.OpKind.write ∧
            operationKey (TLA.listNth (ops (TLA.listNth s p)) x2) = k) n (fun p hp => hp.2.1)
            ⟨pw, hpw1, hpwn, hPw⟩
        have huw : TLA.listNth s pst = w := by
          by_contra hneq
          obtain ⟨-, -, au, hau1, hau2, hauce, hautx, hauk⟩ := F5a _ k x2 hx21 hx22 hx2w hx2k
          have hκu := F4' _ k x2 hx21 hx22 hx2w hx2k _ au hau1 hau2 hauce hautx
          have hlt := (hncut pst hpst1 (by omega)).mp hpstn
          have hle := histmax au hau1 hau2 ⟨hauce, hauk, by omega⟩
          have hne_a : au ≠ ist := by
            intro h
            subst h
            exact hneq (hautx.symm.trans hw)
          have h14 := h_AgS14 _ k au hau1 hau2 ist hist1 hist2 (by omega) hauce hauk histce histk
          have h8 := h_AgS8 _ ist hist1 hist2 histce
          rw [hw] at h14 h8
          have hpw_le := hpstmax pw ⟨hpw1, hpwn, hPw⟩
          rcases lt_or_eq_of_le hpw_le with hlt' | heq
          · have := hsorted pw pst hpw1 hpw2 hpst1 (by omega) hlt'
            rw [hpwe] at this
            omega
          · subst heq
            exact hneq hpwe
        refine ⟨pst, hpst1, hpstn,
          fun other ho1 ho2 x hx1 hx2 hxw hxk => hpstmax other ⟨ho1, ho2, x, hx1, hx2, hxw, hxk⟩, ?_⟩
        obtain ⟨i1, ⟨hi11, hi12, hi1w, hi1k⟩, hi1max⟩ :=
          mdb_int_max (P := fun x => 1 ≤ x ∧ x ≤ ((ops (TLA.listNth s pst)).length : ℤ) ∧
            operationKind (TLA.listNth (ops (TLA.listNth s pst)) x) = MongoDBData.OpKind.write ∧
            operationKey (TLA.listNth (ops (TLA.listNth s pst)) x) = k) _ (fun x hx => hx.2.1)
            ⟨x2, hx21, hx22, hx2w, hx2k⟩
        refine ⟨i1, hi11, hi12, ⟨hi12, ⟨hi1w, hi1k⟩,
          fun j2 h21 h22 h23 h24 => hi1max j2 ⟨h21, h22, h23, h24⟩⟩, ?_⟩
        rw [hv, hvl, h_AgS10_version _ ist hist1 hist2 histce k histk,
          h_AgC1_version _ i1 hi11 hi12 hi1w, hw, huw]
  · -- earlier transactions past the cut write no key the transaction writes
    intro e he1 he2 k x hx1 hx2 hxw hxk y hy1 hy2 hyw hyk
    have he_pos : 1 ≤ e := by omega
    have he_len : e ≤ (s.length : ℤ) := by omega
    have hκe : ¬ κ (TLA.listNth s e) < 2 * ρ (TLA.listNth s j) + 1 := by
      intro h; have := (hncut e he_pos he_len).mpr h; omega
    have hκej := hsorted e j he_pos he_len hj1 hj2 (by omega)
    have hne_ej : TLA.listNth s e ≠ TLA.listNth s j := by
      intro h; have := hinj e j he_pos he_len hj1 hj2 h; omega
    obtain ⟨-, -, au, hau1, hau2, hauce, hautx, hauk⟩ := F5a _ k x hx1 hx2 hxw hxk
    obtain ⟨hct, -, at_, hat1, hat2, hatce, hattx, hatk⟩ := F5a _ k y hy1 hy2 hyw hyk
    have hκu := F4' _ k x hx1 hx2 hxw hxk _ au hau1 hau2 hauce hautx
    have hκt := F4' _ k y hy1 hy2 hyw hyk _ at_ hat1 hat2 hatce hattx
    have hρt := F2 _ _ hct
    rcases lt_trichotomy au at_ with h | h | h
    · have h14 := h_AgS14 _ k au hau1 hau2 at_ hat1 hat2 h hauce hauk hatce hatk
      rw [hattx] at h14
      omega
    · subst h
      exact hne_ej (hautx.symm.trans hattx)
    · have h14 := h_AgS14 _ k at_ hat1 hat2 au hau1 hau2 h hatce hatk hauce hauk
      have h8 := h_AgS8 _ au hau1 hau2 hauce
      rw [hautx] at h14 h8
      omega
end

-- lemma module mdb_lists
section
theorem mdb_listNth_eq' {α : Type} [Inhabited α] (l : List α) (i : ℤ) (h1 : 1 ≤ i)
    (h2 : i ≤ (l.length : ℤ)) : TLA.listNth l i = l[(i - 1).toNat]'(by omega) := by
  rw [TLA.listNth_of_pos _ h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

theorem mdb_nth_append_lt {α : Type} [Inhabited α] (l : List α) (x : α) (j : ℤ)
    (h1 : 1 ≤ j) (h2 : j ≤ (l.length : ℤ)) : TLA.listNth (l ++ [x]) j = TLA.listNth l j :=
  TLA.listLawful.nth_append_lt l x j h1 h2

theorem mdb_nth_append_last {α : Type} [Inhabited α] (l : List α) (x : α) :
    TLA.listNth (l ++ [x]) ((l.length : ℤ) + 1) = x :=
  TLA.listLawful.nth_append_last l x

theorem mdb_nth_append_last' {α : Type} [Inhabited α] (l : List α) (x : α) (j : ℤ)
    (h : j = (l.length : ℤ) + 1) : TLA.listNth (l ++ [x]) j = x := by
  subst h; exact mdb_nth_append_last l x

theorem mdb_nth_concat_left {α : Type} [Inhabited α] (l m : List α) (j : ℤ)
    (h1 : 1 ≤ j) (h2 : j ≤ (l.length : ℤ)) : TLA.listNth (l ++ m) j = TLA.listNth l j :=
  TLA.listLawful.nth_concat_left l m j h1 h2

theorem mdb_nth_concat_right {α : Type} [Inhabited α] (l m : List α) (j : ℤ)
    (h1 : (l.length : ℤ) < j) (h2 : j ≤ (l.length : ℤ) + (m.length : ℤ)) :
    TLA.listNth (l ++ m) j = TLA.listNth m (j - l.length) :=
  TLA.listLawful.nth_concat_right l m j h1 h2

theorem mdb_nth_tail {α : Type} [Inhabited α] (l : List α) (i : ℤ)
    (h1 : 1 ≤ i) (h2 : i ≤ (l.length : ℤ) - 1) : TLA.listNth l.tail i = TLA.listNth l (i + 1) :=
  TLA.listLawful.nth_tail l i (by show (0:ℤ) < l.length; omega) h1 h2

theorem mdb_list_bound (L : List ℤ) : ∃ B : ℤ, ∀ x ∈ L, x ≤ B := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a L ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max a B, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_max_left _ _
    · exact le_trans (hB x h) (le_max_right _ _)

theorem mdb_finite_max (L : List ℤ) (p : ℤ → Prop) (hsub : ∀ x, p x → x ∈ L) (hne : ∃ x, p x) :
    ∃ m, p m ∧ ∀ y, p y → y ≤ m := by
  classical
  obtain ⟨B, hB⟩ := mdb_list_bound L
  have hex' : ∃ n : ℕ, p (B - n) := by
    obtain ⟨i, hi⟩ := hne
    refine ⟨(B - i).toNat, ?_⟩
    have := hB i (hsub i hi)
    have e : B - ((B - i).toNat : ℤ) = i := by omega
    rw [e]; exact hi
  refine ⟨B - Nat.find hex', Nat.find_spec hex', ?_⟩
  intro i hi
  have hle := hB i (hsub i hi)
  have := Nat.find_min' hex' (m := (B - i).toNat) (by
    have e : B - ((B - i).toNat : ℤ) = i := by omega
    rw [e]; exact hi)
  omega

/-- The candidate timestamps of a prepare or a one-phase commit (the log's timestamps and the
active read timestamps, `0` for inactive transactions) are finitely many when the active
transactions are listed: the pick is their maximum. -/
theorem mdb_candidate_max {txid logEntry : Type} [Inhabited logEntry] [Inhabited txid]
    (lg : List logEntry) (logTs : logEntry → ℤ) (act : txid → Bool) (ts : txid → ℤ)
    (q : List txid) (hq : ∀ t, act t = true → ∃ n, 1 ≤ n ∧ n ≤ (q.length : ℤ) ∧ TLA.listNth q n = t)
    (mx e : ℤ)
    (hmx : (((∃ i, 1 ≤ i ∧ i ≤ (lg.length : ℤ) ∧ logTs (TLA.listNth lg i) = mx) ∨
              ∃ t, (if act t = true then ts t else 0) = mx) ∧
            ∀ (x : ℤ), ((∃ i, 1 ≤ i ∧ i ≤ (lg.length : ℤ) ∧ logTs (TLA.listNth lg i) = x) ∨
              ∃ t, (if act t = true then ts t else 0) = x) → x ≤ mx) ∨
          (∀ (x : ℤ), ((∃ i, 1 ≤ i ∧ i ≤ (lg.length : ℤ) ∧ logTs (TLA.listNth lg i) = x) ∨
              ∃ t, (if act t = true then ts t else 0) = x) →
            ∃ x_1, ((∃ i, 1 ≤ i ∧ i ≤ (lg.length : ℤ) ∧ logTs (TLA.listNth lg i) = x_1) ∨
              ∃ t, (if act t = true then ts t else 0) = x_1) ∧ x < x_1) ∧ mx = e) :
    (∀ i, 1 ≤ i → i ≤ (lg.length : ℤ) → logTs (TLA.listNth lg i) ≤ mx) ∧
    (∀ t, act t = true → ts t ≤ mx) ∧ (∀ t, act t = false → 0 ≤ mx) ∧
    ((∃ i, 1 ≤ i ∧ i ≤ (lg.length : ℤ) ∧ logTs (TLA.listNth lg i) = mx) ∨
      ∃ t, (if act t = true then ts t else 0) = mx) := by
  classical
  have hfirst : ((∃ i, 1 ≤ i ∧ i ≤ (lg.length : ℤ) ∧ logTs (TLA.listNth lg i) = mx) ∨
              ∃ t, (if act t = true then ts t else 0) = mx) ∧
            ∀ (x : ℤ), ((∃ i, 1 ≤ i ∧ i ≤ (lg.length : ℤ) ∧ logTs (TLA.listNth lg i) = x) ∨
              ∃ t, (if act t = true then ts t else 0) = x) → x ≤ mx := by
    rcases hmx with h | ⟨hunb, -⟩
    · exact h
    · exfalso
      obtain ⟨m, hm, hmax⟩ := mdb_finite_max (lg.map logTs ++ (q.map ts ++ [0]))
        (fun x => (∃ i, 1 ≤ i ∧ i ≤ (lg.length : ℤ) ∧ logTs (TLA.listNth lg i) = x) ∨
              ∃ t, (if act t = true then ts t else 0) = x)
        (by
          intro x hx
          rcases hx with ⟨i, h1, h2, rfl⟩ | ⟨t, rfl⟩
          · apply List.mem_append_left
            apply List.mem_map.mpr
            refine ⟨TLA.listNth lg i, ?_, rfl⟩
            rw [mdb_listNth_eq' lg i h1 h2]
            exact List.getElem_mem _
          · apply List.mem_append_right
            by_cases ha : act t = true
            · simp only [ha, ↓reduceIte]
              apply List.mem_append_left
              obtain ⟨n, hn1, hn2, hn⟩ := hq t ha
              apply List.mem_map.mpr
              refine ⟨t, ?_, rfl⟩
              rw [← hn, mdb_listNth_eq' q n hn1 hn2]
              exact List.getElem_mem _
            · simp only [ha]
              simp)
        ⟨_, Or.inr ⟨default, rfl⟩⟩
      obtain ⟨x1, hx1, hlt⟩ := hunb m hm
      have := hmax x1 hx1
      omega
  obtain ⟨hc, hle⟩ := hfirst
  refine ⟨fun i h1 h2 => hle _ (Or.inl ⟨i, h1, h2, rfl⟩), fun t ht => ?_, fun t ht => ?_, hc⟩
  · have := hle _ (Or.inr ⟨t, rfl⟩)
    simpa [ht] using this
  · have := hle _ (Or.inr ⟨t, rfl⟩)
    simpa [ht] using this

/-- The read-timestamp pick: its bound holds when the active transactions are listed. -/
theorem mdb_read_max {txid : Type} [Inhabited txid] (act : txid → Bool) (ts : txid → ℤ)
    (q : List txid) (hq : ∀ t, act t = true → ∃ n, 1 ≤ n ∧ n ≤ (q.length : ℤ) ∧ TLA.listNth q n = t)
    (ma e : ℤ)
    (hma : ((∃ t, (if act t = true then ts t else 0) = ma) ∧
        ∀ (a : txid), (if act a = true then ts a else 0) ≤ ma) ∨
      (∀ (x : txid), ∃ x_1, (if act x = true then ts x else 0) < if act x_1 = true then ts x_1 else 0) ∧
        ma = e) :
    ∀ t, act t = true → ts t ≤ ma := by
  classical
  rcases hma with ⟨-, hle⟩ | ⟨hunb, -⟩
  · intro t ht
    have := hle t
    simpa [ht] using this
  · exfalso
    obtain ⟨m, ⟨t0, rfl⟩, hmax⟩ := mdb_finite_max (q.map ts ++ [0])
      (fun x => ∃ t, (if act t = true then ts t else 0) = x)
      (by
        rintro x ⟨t, rfl⟩
        by_cases ha : act t = true
        · simp only [ha, ↓reduceIte]
          apply List.mem_append_left
          obtain ⟨n, hn1, hn2, hn⟩ := hq t ha
          apply List.mem_map.mpr
          refine ⟨t, ?_, rfl⟩
          rw [← hn, mdb_listNth_eq' q n hn1 hn2]
          exact List.getElem_mem _
        · simp only [ha]
          simp)
      ⟨_, default, rfl⟩
    obtain ⟨x1, hlt⟩ := hunb t0
    have := hmax _ ⟨x1, rfl⟩
    omega
end

-- lemma module mdb_lists2
section
/-- The candidate timestamps of a prepare or a one-phase commit (the log's timestamps and the
active read timestamps, `0` for inactive transactions) are finitely many when the active
transactions are listed: the pick is their maximum. -/
theorem mdb_candidate_max_c {txid logEntry : Type} [Inhabited logEntry] [Inhabited txid]
    (lg : List logEntry) (logTs : logEntry → ℤ) (act : txid → Bool) (ts : txid → ℤ)
    (q : List txid) (hq : ∀ t, act t = true → ∃ n, 1 ≤ n ∧ n ≤ (q.length : ℤ) ∧ TLA.listNth q n = t)
    (mx e : ℤ)
    (hmx : (((∃ i, 1 ≤ i ∧ i ≤ (lg.length : ℤ) ∧ logTs (TLA.listNth lg i) = mx) ∨
              ∃ t, (@ite ℤ (act t = true) (Classical.propDecidable (act t = true)) (ts t) 0) = mx) ∧
            ∀ (x : ℤ), ((∃ i, 1 ≤ i ∧ i ≤ (lg.length : ℤ) ∧ logTs (TLA.listNth lg i) = x) ∨
              ∃ t, (@ite ℤ (act t = true) (Classical.propDecidable (act t = true)) (ts t) 0) = x) → x ≤ mx) ∨
          (∀ (x : ℤ), ((∃ i, 1 ≤ i ∧ i ≤ (lg.length : ℤ) ∧ logTs (TLA.listNth lg i) = x) ∨
              ∃ t, (@ite ℤ (act t = true) (Classical.propDecidable (act t = true)) (ts t) 0) = x) →
            ∃ x_1, ((∃ i, 1 ≤ i ∧ i ≤ (lg.length : ℤ) ∧ logTs (TLA.listNth lg i) = x_1) ∨
              ∃ t, (@ite ℤ (act t = true) (Classical.propDecidable (act t = true)) (ts t) 0) = x_1) ∧ x < x_1) ∧ mx = e) :
    (∀ i, 1 ≤ i → i ≤ (lg.length : ℤ) → logTs (TLA.listNth lg i) ≤ mx) ∧
    (∀ t, act t = true → ts t ≤ mx) ∧ (∀ t, act t = false → 0 ≤ mx) ∧
    ((∃ i, 1 ≤ i ∧ i ≤ (lg.length : ℤ) ∧ logTs (TLA.listNth lg i) = mx) ∨
      ∃ t, (@ite ℤ (act t = true) (Classical.propDecidable (act t = true)) (ts t) 0) = mx) := by
  classical
  have hfirst : ((∃ i, 1 ≤ i ∧ i ≤ (lg.length : ℤ) ∧ logTs (TLA.listNth lg i) = mx) ∨
              ∃ t, (@ite ℤ (act t = true) (Classical.propDecidable (act t = true)) (ts t) 0) = mx) ∧
            ∀ (x : ℤ), ((∃ i, 1 ≤ i ∧ i ≤ (lg.length : ℤ) ∧ logTs (TLA.listNth lg i) = x) ∨
              ∃ t, (@ite ℤ (act t = true) (Classical.propDecidable (act t = true)) (ts t) 0) = x) → x ≤ mx := by
    rcases hmx with h | ⟨hunb, -⟩
    · exact h
    · exfalso
      obtain ⟨m, hm, hmax⟩ := mdb_finite_max (lg.map logTs ++ (q.map ts ++ [0]))
        (fun x => (∃ i, 1 ≤ i ∧ i ≤ (lg.length : ℤ) ∧ logTs (TLA.listNth lg i) = x) ∨
              ∃ t, (@ite ℤ (act t = true) (Classical.propDecidable (act t = true)) (ts t) 0) = x)
        (by
          intro x hx
          rcases hx with ⟨i, h1, h2, rfl⟩ | ⟨t, rfl⟩
          · apply List.mem_append_left
            apply List.mem_map.mpr
            refine ⟨TLA.listNth lg i, ?_, rfl⟩
            rw [mdb_listNth_eq' lg i h1 h2]
            exact List.getElem_mem _
          · apply List.mem_append_right
            by_cases ha : act t = true
            · simp only [ha, ↓reduceIte]
              apply List.mem_append_left
              obtain ⟨n, hn1, hn2, hn⟩ := hq t ha
              apply List.mem_map.mpr
              refine ⟨t, ?_, rfl⟩
              rw [← hn, mdb_listNth_eq' q n hn1 hn2]
              exact List.getElem_mem _
            · simp only [ha]
              simp)
        ⟨_, Or.inr ⟨default, rfl⟩⟩
      obtain ⟨x1, hx1, hlt⟩ := hunb m hm
      have := hmax x1 hx1
      omega
  obtain ⟨hc, hle⟩ := hfirst
  refine ⟨fun i h1 h2 => hle _ (Or.inl ⟨i, h1, h2, rfl⟩), fun t ht => ?_, fun t ht => ?_, hc⟩
  · have := hle _ (Or.inr ⟨t, rfl⟩)
    simpa [ht] using this
  · have := hle _ (Or.inr ⟨t, rfl⟩)
    simpa [ht] using this

/-- The read-timestamp pick: its bound holds when the active transactions are listed. -/
theorem mdb_read_max_c {txid : Type} [Inhabited txid] (act : txid → Bool) (ts : txid → ℤ)
    (q : List txid) (hq : ∀ t, act t = true → ∃ n, 1 ≤ n ∧ n ≤ (q.length : ℤ) ∧ TLA.listNth q n = t)
    (ma e : ℤ)
    (hma : ((∃ t, (@ite ℤ (act t = true) (Classical.propDecidable (act t = true)) (ts t) 0) = ma) ∧
        ∀ (a : txid), (@ite ℤ (act a = true) (Classical.propDecidable (act a = true)) (ts a) 0) ≤ ma) ∨
      (∀ (x : txid), ∃ x_1, (@ite ℤ (act x = true) (Classical.propDecidable (act x = true)) (ts x) 0) < @ite ℤ (act x_1 = true) (Classical.propDecidable (act x_1 = true)) (ts x_1) 0) ∧
        ma = e) :
    ∀ t, act t = true → ts t ≤ ma := by
  classical
  rcases hma with ⟨-, hle⟩ | ⟨hunb, -⟩
  · intro t ht
    have := hle t
    simpa [ht] using this
  · exfalso
    obtain ⟨m, ⟨t0, rfl⟩, hmax⟩ := mdb_finite_max (q.map ts ++ [0])
      (fun x => ∃ t, (@ite ℤ (act t = true) (Classical.propDecidable (act t = true)) (ts t) 0) = x)
      (by
        rintro x ⟨t, rfl⟩
        by_cases ha : act t = true
        · simp only [ha, ↓reduceIte]
          apply List.mem_append_left
          obtain ⟨n, hn1, hn2, hn⟩ := hq t ha
          apply List.mem_map.mpr
          refine ⟨t, ?_, rfl⟩
          rw [← hn, mdb_listNth_eq' q n hn1 hn2]
          exact List.getElem_mem _
        · simp only [ha]
          simp)
      ⟨_, default, rfl⟩
    obtain ⟨x1, hlt⟩ := hunb t0
    have := hmax _ ⟨x1, rfl⟩
    omega
end

-- lemma module mdb_lrp
section
/-- Appending an entry does not change the read prefix over the old entries. -/
theorem mdb_lrp_append_prefix {key versionValue logEntry writeMap : Type} [Inhabited logEntry]
    [TLA.FinMap key versionValue writeMap]
    {noVersion : versionValue} {logKind : logEntry → MongoDBData.LogKind} {logTs : logEntry → ℤ}
    {logData : logEntry → writeMap} {logReadPrefix : List logEntry → key → ℤ → ℤ → versionValue}
    (h_log_read_zero : ∀ (l : List logEntry) (k : key) (ts : ℤ), logReadPrefix l k ts 0 = noVersion)
    (h_log_read_hit : ∀ (l : List logEntry) (k : key) (ts i : ℤ), 1 ≤ i → i ≤ ↑l.length →
      ¬logKind (TLA.listNth l i) = MongoDBData.LogKind.prepare →
      TLA.FinMap.has k (logData (TLA.listNth l i)) = true → logTs (TLA.listNth l i) ≤ ts →
      logReadPrefix l k ts i = TLA.FinMap.lookup (logData (TLA.listNth l i)) k)
    (h_log_read_miss : ∀ (l : List logEntry) (k : key) (ts i : ℤ), 1 ≤ i → i ≤ ↑l.length →
      (¬logKind (TLA.listNth l i) = MongoDBData.LogKind.prepare →
        TLA.FinMap.has k (logData (TLA.listNth l i)) = true → ts < logTs (TLA.listNth l i)) →
      logReadPrefix l k ts i = logReadPrefix l k ts (i - 1))
    (l : List logEntry) (x : logEntry) (k : key) (ts : ℤ) :
    ∀ n : ℕ, n ≤ l.length → logReadPrefix (l ++ [x]) k ts n = logReadPrefix l k ts n := by
  intro n
  induction n with
  | zero =>
    intro _
    have e0 : ((0 : ℕ) : ℤ) = 0 := rfl
    rw [e0, h_log_read_zero, h_log_read_zero]
  | succ n ih =>
    intro hn
    have hn' : ((n : ℤ) + 1) ≤ (l.length : ℤ) := by omega
    have hn'' : ((n : ℤ) + 1) ≤ ((l ++ [x]).length : ℤ) := by simp; omega
    have he : TLA.listNth (l ++ [x]) ((n : ℤ) + 1) = TLA.listNth l ((n : ℤ) + 1) :=
      TLA.listLawful.nth_append_lt l x ((n : ℤ) + 1) (by omega) hn'
    push_cast
    by_cases hq : (¬logKind (TLA.listNth l ((n : ℤ) + 1)) = MongoDBData.LogKind.prepare ∧
        TLA.FinMap.has k (logData (TLA.listNth l ((n : ℤ) + 1))) = true ∧
        logTs (TLA.listNth l ((n : ℤ) + 1)) ≤ ts)
    · rw [h_log_read_hit (l ++ [x]) k ts _ (by omega) hn'' (by rw [he]; exact hq.1)
          (by rw [he]; exact hq.2.1) (by rw [he]; exact hq.2.2),
        h_log_read_hit l k ts _ (by omega) hn' hq.1 hq.2.1 hq.2.2, he]
    · have hm : ¬logKind (TLA.listNth l ((n : ℤ) + 1)) = MongoDBData.LogKind.prepare →
          TLA.FinMap.has k (logData (TLA.listNth l ((n : ℤ) + 1))) = true →
          ts < logTs (TLA.listNth l ((n : ℤ) + 1)) := by
        intro h1 h2
        by_contra h3
        exact hq ⟨h1, h2, by omega⟩
      rw [h_log_read_miss (l ++ [x]) k ts _ (by omega) hn'' (by rw [he]; exact hm),
        h_log_read_miss l k ts _ (by omega) hn' hm]
      have := ih (by omega)
      simpa using this

/-- An appended entry that does not qualify leaves the read value unchanged. -/
theorem mdb_lrp_append_nq {key versionValue logEntry writeMap : Type} [Inhabited logEntry]
    [TLA.FinMap key versionValue writeMap]
    {noVersion : versionValue} {logKind : logEntry → MongoDBData.LogKind} {logTs : logEntry → ℤ}
    {logData : logEntry → writeMap} {logReadPrefix : List logEntry → key → ℤ → ℤ → versionValue}
    (h_log_read_zero : ∀ (l : List logEntry) (k : key) (ts : ℤ), logReadPrefix l k ts 0 = noVersion)
    (h_log_read_hit : ∀ (l : List logEntry) (k : key) (ts i : ℤ), 1 ≤ i → i ≤ ↑l.length →
      ¬logKind (TLA.listNth l i) = MongoDBData.LogKind.prepare →
      TLA.FinMap.has k (logData (TLA.listNth l i)) = true → logTs (TLA.listNth l i) ≤ ts →
      logReadPrefix l k ts i = TLA.FinMap.lookup (logData (TLA.listNth l i)) k)
    (h_log_read_miss : ∀ (l : List logEntry) (k : key) (ts i : ℤ), 1 ≤ i → i ≤ ↑l.length →
      (¬logKind (TLA.listNth l i) = MongoDBData.LogKind.prepare →
        TLA.FinMap.has k (logData (TLA.listNth l i)) = true → ts < logTs (TLA.listNth l i)) →
      logReadPrefix l k ts i = logReadPrefix l k ts (i - 1))
    (l : List logEntry) (x : logEntry) (k : key) (ts : ℤ)
    (hx : ¬logKind x = MongoDBData.LogKind.prepare → TLA.FinMap.has k (logData x) = true → ts < logTs x) :
    logReadPrefix (l ++ [x]) k ts ((l ++ [x]).length : ℤ) = logReadPrefix l k ts (l.length : ℤ) := by
  have hlast : TLA.listNth (l ++ [x]) ((l.length : ℤ) + 1) = x := TLA.listLawful.nth_append_last l x
  have hlen : ((l ++ [x]).length : ℤ) = (l.length : ℤ) + 1 := by simp
  rw [hlen, h_log_read_miss (l ++ [x]) k ts _ (by omega) (by rw [hlen]) (by rw [hlast]; exact hx)]
  have := mdb_lrp_append_prefix h_log_read_zero h_log_read_hit h_log_read_miss l x k ts l.length (le_refl _)
  simpa using this

/-- An appended entry that qualifies is the read value. -/
theorem mdb_lrp_append_q {key versionValue logEntry writeMap : Type} [Inhabited logEntry]
    [TLA.FinMap key versionValue writeMap]
    {logKind : logEntry → MongoDBData.LogKind} {logTs : logEntry → ℤ}
    {logData : logEntry → writeMap} {logReadPrefix : List logEntry → key → ℤ → ℤ → versionValue}
    (h_log_read_hit : ∀ (l : List logEntry) (k : key) (ts i : ℤ), 1 ≤ i → i ≤ ↑l.length →
      ¬logKind (TLA.listNth l i) = MongoDBData.LogKind.prepare →
      TLA.FinMap.has k (logData (TLA.listNth l i)) = true → logTs (TLA.listNth l i) ≤ ts →
      logReadPrefix l k ts i = TLA.FinMap.lookup (logData (TLA.listNth l i)) k)
    (l : List logEntry) (x : logEntry) (k : key) (ts : ℤ)
    (h1 : ¬logKind x = MongoDBData.LogKind.prepare) (h2 : TLA.FinMap.has k (logData x) = true)
    (h3 : logTs x ≤ ts) :
    logReadPrefix (l ++ [x]) k ts ((l ++ [x]).length : ℤ) = TLA.FinMap.lookup (logData x) k := by
  have hlast : TLA.listNth (l ++ [x]) ((l.length : ℤ) + 1) = x := TLA.listLawful.nth_append_last l x
  have hlen : ((l ++ [x]).length : ℤ) = (l.length : ℤ) + 1 := by simp
  rw [hlen, h_log_read_hit (l ++ [x]) k ts _ (by omega) (by rw [hlen]) (by rw [hlast]; exact h1)
    (by rw [hlast]; exact h2) (by rw [hlast]; exact h3), hlast]
end

invariant [AgTypeOK_2]
  ∀ (r : router) (k : key), rCatalog r k = catalog k

-- AgTypeOK_5, split: each clause below is one conjunct of the source clause.
invariant [AgTypeOK_5_ts]
  ∀ (s : shard) (i : Int), 1 ≤ i → i ≤ TSeq.len (log s) →
    0 ≤ logTs (TSeq.nth (log s) i)

invariant [AgTypeOK_5_durable]
  ∀ (s : shard) (i : Int), 1 ≤ i → i ≤ TSeq.len (log s) →
    logKind (TSeq.nth (log s) i) = LogKind.commitDurable → 0 ≤ logDurableTs (TSeq.nth (log s) i)

-- AgTypeOK_7, split: each clause below is one conjunct of the source clause.
invariant [AgTypeOK_7_ts]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  ∀ (s : shard) (t : txid), agStarted s t → 0 ≤ snapTs s t

invariant [AgTypeOK_7_prepare_ts]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  ∀ (s : shard) (t : txid), agStarted s t → 0 ≤ snapPrepareTs s t

invariant [AgTypeOK_10]
  ∀ (s : shard) (t : txid),
    TSeq.len (shardTxnReqs s t) = 0 ∨
    (TSeq.len (shardTxnReqs s t) = 1 ∧
      (isCoordEntry (TSeq.nth (shardTxnReqs s t) 1) ∨
        ((reqOp (TSeq.nth (shardTxnReqs s t) 1) = ReqOp.read ∨
          reqOp (TSeq.nth (shardTxnReqs s t) 1) = ReqOp.write) ∧
         0 ≤ reqReadTs (TSeq.nth (shardTxnReqs s t) 1))))

invariant [AgTypeOK_11]
  ∀ (r : router) (t : txid), rTxnReadTs r t ≠ noCommitStamp → Timestamps (stampValue (rTxnReadTs r t))

invariant [AgTypeOK_12]
  ∀ (r : router) (t : txid) (i : Int), 1 ≤ i → i ≤ participantsLen (rParticipants r t) →
    (participantOps (rParticipants r t) i).hasCoordCommit = false

invariant [AgTypeOK_15]
  ∀ (s : shard) (t : txid) (p : shard) (v : Int), coordCommitVotes s t p v → 0 ≤ v

-- AgS1, split: each clause below is one conjunct of the source clause.
invariant [AgS1_txn]
  ∀ (s : shard) (t : txid), shardTxns s t → snapActive s t

invariant [AgS1_active]
  ∀ (s : shard) (t : txid), snapActive s t → shardTxns s t

invariant [AgS2]
  ∀ s : shard, ∃ q : txnOrder,
    ∀ t : txid, shardTxns s t ↔ ∃ n : Int, 1 ≤ n ∧ n ≤ TSeq.len q ∧ TSeq.nth q n = t

-- AgS3, split: each clause below is one conjunct of the source clause.
invariant [AgS3_not_active]
  ∀ (s : shard) (t : txid), snapCommitted s t → ¬ snapActive s t

invariant [AgS3_not_aborted]
  ∀ (s : shard) (t : txid), snapCommitted s t → ¬ snapAborted s t

invariant [AgS4]
  let agIsCE (e : logEntry) : Prop := logKind e ≠ LogKind.prepare
  ∀ (s : shard) (i : Int), 1 ≤ i → i ≤ TSeq.len (log s) →
    agIsCE (TSeq.nth (log s) i) → snapCommitted s (logTxn (TSeq.nth (log s) i))

invariant [AgS5]
  let agIsCE (e : logEntry) : Prop := logKind e ≠ LogKind.prepare
  ∀ (s : shard) (t : txid), snapCommitted s t →
    ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len (log s) ∧ agIsCE (TSeq.nth (log s) i) ∧ logTxn (TSeq.nth (log s) i) = t

invariant [AgS6]
  let agIsCE (e : logEntry) : Prop := logKind e ≠ LogKind.prepare
  ∀ (s : shard) (i : Int), 1 ≤ i → i ≤ TSeq.len (log s) → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (log s) →
    agIsCE (TSeq.nth (log s) i) ∧ agIsCE (TSeq.nth (log s) j) ∧
      logTxn (TSeq.nth (log s) i) = logTxn (TSeq.nth (log s) j) → i = j

invariant [AgS7]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  let agIsPE (e : logEntry) : Prop := logKind e = LogKind.prepare
  ∀ (s : shard) (t : txid), agStarted s t ∧ snapPrepared s t →
    ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len (log s) ∧ agIsPE (TSeq.nth (log s) i) ∧ logTxn (TSeq.nth (log s) i) = t

invariant [AgS8]
  let agIsCE (e : logEntry) : Prop := logKind e ≠ LogKind.prepare
  ∀ (s : shard) (i : Int), 1 ≤ i → i ≤ TSeq.len (log s) →
    agIsCE (TSeq.nth (log s) i) → logTs (TSeq.nth (log s) i) > snapTs s (logTxn (TSeq.nth (log s) i))

invariant [AgS9]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  ∀ (s : shard) (t : txid), agStarted s t ∧ snapPrepared s t → snapPrepareTs s t > snapTs s t

-- AgS10, split: each clause below is one conjunct of the source clause.
invariant [AgS10_has]
  let agIsCE (e : logEntry) : Prop := logKind e ≠ LogKind.prepare
  ∀ (s : shard) (i : Int), 1 ≤ i → i ≤ TSeq.len (log s) →
    let e := TSeq.nth (log s) i
    agIsCE e →
      ∀ k : key, FinMap.has k (logData e) → snapshotHasWrite (snapValues s (logTxn e)) k

invariant [AgS10_write]
  let agIsCE (e : logEntry) : Prop := logKind e ≠ LogKind.prepare
  ∀ (s : shard) (i : Int), 1 ≤ i → i ≤ TSeq.len (log s) →
    let e := TSeq.nth (log s) i
    agIsCE e →
      ∀ k : key, snapshotHasWrite (snapValues s (logTxn e)) k → FinMap.has k (logData e)

invariant [AgS10_version]
  let agIsCE (e : logEntry) : Prop := logKind e ≠ LogKind.prepare
  ∀ (s : shard) (i : Int), 1 ≤ i → i ≤ TSeq.len (log s) →
    let e := TSeq.nth (log s) i
    agIsCE e →
      ∀ k : key, FinMap.has k (logData e) → FinMap.lookup (logData e) k = txnVersion (logTxn e)

invariant [AgS11]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  ∀ (s : shard) (t : txid), agStarted s t →
    ∀ k : key, snapshotHasWrite (snapValues s t) k → snapshotAt (snapValues s t) k = txnVersion t

invariant [AgS12]
  ∀ (s : shard) (t1 t2 : txid) (k : key),
    t1 ≠ t2 ∧ snapActive s t1 ∧ snapActive s t2 ∧ snapshotHasWrite (snapValues s t1) k →
      ¬ snapshotHasWrite (snapValues s t2) k

invariant [AgS13]
  let agIsCE (e : logEntry) : Prop := logKind e ≠ LogKind.prepare
  ∀ (s : shard) (t : txid) (k : key), snapActive s t ∧ snapshotHasWrite (snapValues s t) k →
    ∀ i : Int, 1 ≤ i → i ≤ TSeq.len (log s) →
      agIsCE (TSeq.nth (log s) i) ∧ FinMap.has k (logData (TSeq.nth (log s) i)) →
        logTs (TSeq.nth (log s) i) ≤ snapTs s t

invariant [AgS14]
  let agIsCE (e : logEntry) : Prop := logKind e ≠ LogKind.prepare
  ∀ (s : shard) (k : key) (i : Int), 1 ≤ i → i ≤ TSeq.len (log s) → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (log s) →
    i < j ∧ agIsCE (TSeq.nth (log s) i) ∧ FinMap.has k (logData (TSeq.nth (log s) i)) ∧
      agIsCE (TSeq.nth (log s) j) ∧ FinMap.has k (logData (TSeq.nth (log s) j)) →
        logTs (TSeq.nth (log s) i) ≤ snapTs s (logTxn (TSeq.nth (log s) j))

invariant [AgS15]
  let agSRV (s : shard) (k : key) (r : Int) : versionValue := logReadPrefix (log s) k r (TSeq.len (log s))
  let agTrig (s : shard) (t : txid) (k : key) : Prop :=
    ∃ tOther : txid, tOther ≠ t ∧
      ∃ pmind : Int, 1 ≤ pmind ∧ pmind ≤ TSeq.len (log s) ∧
        ∃ cmind : Int, 1 ≤ cmind ∧ cmind ≤ TSeq.len (log s) ∧
          logKind (TSeq.nth (log s) pmind) = LogKind.prepare ∧
          logTxn (TSeq.nth (log s) pmind) = tOther ∧
          logKind (TSeq.nth (log s) cmind) ≠ LogKind.prepare ∧
          logTxn (TSeq.nth (log s) cmind) = tOther ∧
          logTs (TSeq.nth (log s) cmind) ≤ snapTs s t ∧
          FinMap.has k (logData (TSeq.nth (log s) cmind)) ∧
          ¬ snapshotHasWrite (snapValues s t) k
  ∀ (s : shard) (t : txid) (k : key),
    snapActive s t ∧ ¬ snapshotHasWrite (snapValues s t) k ∧ ¬ agTrig s t k →
      snapshotAt (snapValues s t) k = agSRV s k (snapTs s t)

invariant [AgO1]
  ∀ (s : shard) (t : txid), ¬ snapActive s t ∧ ¬ snapCommitted s t → shardOps s t = TSeq.empty

-- AgO2, split: each clause below is one conjunct of the source clause.
invariant [AgO2_shard]
  ∀ (s : shard) (t : txid) (i : Int), 1 ≤ i → i ≤ TSeq.len (shardOps s t) →
    catalog (operationKey (TSeq.nth (shardOps s t) i)) = s

invariant [AgO2_version]
  ∀ (s : shard) (t : txid) (i : Int), 1 ≤ i → i ≤ TSeq.len (shardOps s t) →
    operationKind (TSeq.nth (shardOps s t) i) = OpKind.write →
      operationValue (TSeq.nth (shardOps s t) i) = txnVersion t

-- AgO3, split: each clause below is one conjunct of the source clause.
invariant [AgO3_op]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  let agWK (sq : opSeq) (k : key) : Prop :=
    ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len sq ∧
      operationKind (TSeq.nth sq i) = OpKind.write ∧ operationKey (TSeq.nth sq i) = k
  ∀ (s : shard) (t : txid), agStarted s t ∧ ¬ snapAborted s t →
    ∀ k : key, snapshotHasWrite (snapValues s t) k → agWK (shardOps s t) k

invariant [AgO3_snap]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  let agWK (sq : opSeq) (k : key) : Prop :=
    ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len sq ∧
      operationKind (TSeq.nth sq i) = OpKind.write ∧ operationKey (TSeq.nth sq i) = k
  ∀ (s : shard) (t : txid), agStarted s t ∧ ¬ snapAborted s t →
    ∀ k : key, agWK (shardOps s t) k → snapshotHasWrite (snapValues s t) k

-- AgO4, split: each clause below is one conjunct of the source clause.
invariant [AgO4_own]
  let agSRV (s : shard) (k : key) (r : Int) : versionValue := logReadPrefix (log s) k r (TSeq.len (log s))
  ∀ (s : shard) (t : txid), ¬ snapAborted s t →
    ∀ i : Int, 1 ≤ i → i ≤ TSeq.len (shardOps s t) →
      let o := TSeq.nth (shardOps s t) i
      operationKind o = OpKind.read →
        (∃ j : Int, 1 ≤ j ∧ j ≤ i - 1 ∧
            operationKind (TSeq.nth (shardOps s t) j) = OpKind.write ∧
            operationKey (TSeq.nth (shardOps s t) j) = operationKey o) →
          operationValue o = txnVersion t

invariant [AgO4_srv]
  let agSRV (s : shard) (k : key) (r : Int) : versionValue := logReadPrefix (log s) k r (TSeq.len (log s))
  ∀ (s : shard) (t : txid), ¬ snapAborted s t →
    ∀ i : Int, 1 ≤ i → i ≤ TSeq.len (shardOps s t) →
      let o := TSeq.nth (shardOps s t) i
      operationKind o = OpKind.read →
        (¬ ∃ j : Int, 1 ≤ j ∧ j ≤ i - 1 ∧
            operationKind (TSeq.nth (shardOps s t) j) = OpKind.write ∧
            operationKey (TSeq.nth (shardOps s t) j) = operationKey o) →
          operationValue o = agSRV s (operationKey o) (snapTs s t)

invariant [AgO5]
  ∀ (s : shard) (t t2 : txid) (k : key),
    t ≠ t2 ∧
    (∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len (shardOps s t) ∧
      operationKind (TSeq.nth (shardOps s t) i) = OpKind.read ∧ operationKey (TSeq.nth (shardOps s t) i) = k) ∧
    snapActive s t2 ∧ snapPrepared s t2 ∧ snapshotHasWrite (snapValues s t2) k →
      snapPrepareTs s t2 > snapTs s t

-- AgC1, split: each clause below is one conjunct of the source clause.
invariant [AgC1_committed]
  ∀ (t : txid) (i : Int), 1 ≤ i → i ≤ TSeq.len (ops t) →
    let o := TSeq.nth (ops t) i
    snapCommitted (catalog (operationKey o)) t

invariant [AgC1_shard_op]
  ∀ (t : txid) (i : Int), 1 ≤ i → i ≤ TSeq.len (ops t) →
    let o := TSeq.nth (ops t) i
    ∃ j : Int, 1 ≤ j ∧ j ≤ TSeq.len (shardOps (catalog (operationKey o)) t) ∧
      TSeq.nth (shardOps (catalog (operationKey o)) t) j = o

invariant [AgC1_version]
  ∀ (t : txid) (i : Int), 1 ≤ i → i ≤ TSeq.len (ops t) →
    let o := TSeq.nth (ops t) i
    operationKind o = OpKind.write → operationValue o = txnVersion t

invariant [AgC2]
  ∀ (s : shard) (t : txid), snapCommitted s t →
    ∀ j : Int, 1 ≤ j → j ≤ TSeq.len (shardOps s t) →
      ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len (ops t) ∧ TSeq.nth (ops t) i = TSeq.nth (shardOps s t) j

-- AgC3, split: each clause below is one conjunct of the source clause.
invariant [AgC3_own]
  let agSRV (s : shard) (k : key) (r : Int) : versionValue := logReadPrefix (log s) k r (TSeq.len (log s))
  ∀ (t : txid) (i : Int), 1 ≤ i → i ≤ TSeq.len (ops t) →
    let o := TSeq.nth (ops t) i
    operationKind o = OpKind.read →
      (∃ j : Int, 1 ≤ j ∧ j ≤ i - 1 ∧
          operationKind (TSeq.nth (ops t) j) = OpKind.write ∧ operationKey (TSeq.nth (ops t) j) = operationKey o) →
        operationValue o = txnVersion t

invariant [AgC3_srv]
  let agSRV (s : shard) (k : key) (r : Int) : versionValue := logReadPrefix (log s) k r (TSeq.len (log s))
  ∀ (t : txid) (i : Int), 1 ≤ i → i ≤ TSeq.len (ops t) →
    let o := TSeq.nth (ops t) i
    operationKind o = OpKind.read →
      (¬ ∃ j : Int, 1 ≤ j ∧ j ≤ i - 1 ∧
          operationKind (TSeq.nth (ops t) j) = OpKind.write ∧ operationKey (TSeq.nth (ops t) j) = operationKey o) →
        operationValue o =
          agSRV (catalog (operationKey o)) (operationKey o) (snapTs (catalog (operationKey o)) t)

invariant [AgC4]
  ∃ q : txnOrder,
    ∀ t : txid, ops t ≠ TSeq.empty ↔ ∃ n : Int, 1 ≤ n ∧ n ≤ TSeq.len q ∧ TSeq.nth q n = t

invariant [AgR1]
  let agRtr (r : router) (t : txid) : Prop := rTxnReadTs r t ≠ noCommitStamp
  ∀ (t : txid) (r1 r2 : router), agRtr r1 t ∧ agRtr r2 t → r1 = r2

-- AgR2, split: each clause below is one conjunct of the source clause.
invariant [AgR2_participants]
  let agRtr (r : router) (t : txid) : Prop := rTxnReadTs r t ≠ noCommitStamp
  ∀ (r : router) (t : txid), ¬ agRtr r t → rParticipants r t = participantsEmpty

invariant [AgR2_commit]
  let agRtr (r : router) (t : txid) : Prop := rTxnReadTs r t ≠ noCommitStamp
  ∀ (r : router) (t : txid), ¬ agRtr r t → ¬ rInCommit r t

invariant [AgR3]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  let agRtr (r : router) (t : txid) : Prop := rTxnReadTs r t ≠ noCommitStamp
  ∀ (s : shard) (t : txid), agStarted s t →
    ∃ r : router, agRtr r t ∧ hasParticipant (rParticipants r t) s ∧
      snapTs s t = stampValue (rTxnReadTs r t)

invariant [AgR4]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  let agRtr (r : router) (t : txid) : Prop := rTxnReadTs r t ≠ noCommitStamp
  ∀ (s : shard) (t : txid), agStarted s t ∧ (∃ k : key, snapshotHasWrite (snapValues s t) k) →
    ∃ r : router, agRtr r t ∧
      ∃ i : Int, 1 ≤ i ∧ i ≤ participantsLen (rParticipants r t) ∧
        participantShard (rParticipants r t) i = s ∧ (participantOps (rParticipants r t) i).hasWrite = true

invariant [AgR5]
  let agRtr (r : router) (t : txid) : Prop := rTxnReadTs r t ≠ noCommitStamp
  let agReqOK (s : shard) (t : txid) (r : router) (q : request) : Prop :=
    (¬ isCoordEntry q ∧ (reqOp q = ReqOp.read ∨ reqOp q = ReqOp.write) ∧ 0 ≤ reqReadTs q ∧
      reqShard q = s ∧ catalog (reqKey q) = s ∧ reqReadTs q = stampValue (rTxnReadTs r t) ∧
      ∃ j : Int, 1 ≤ j ∧ j ≤ participantsLen (rParticipants r t) ∧
        participantShard (rParticipants r t) j = s ∧
        ((reqOp q = ReqOp.read ∧ (participantOps (rParticipants r t) j).hasRead = true) ∨
         (reqOp q = ReqOp.write ∧ (participantOps (rParticipants r t) j).hasWrite = true) ∨
         (reqOp q = ReqOp.coordCommit ∧ (participantOps (rParticipants r t) j).hasCoordCommit = true))) ∨
    (isCoordEntry q ∧ rInCommit r t ∧ reqParticipants q = participantShards (rParticipants r t))
  ∀ (s : shard) (t : txid), shardTxnReqs s t ≠ TSeq.empty →
    ∃ r : router, agRtr r t ∧ agReqOK s t r (TSeq.nth (shardTxnReqs s t) 1)

-- AgK1, split: each clause below is one conjunct of the source clause.
invariant [AgK1_votes]
  ∀ (s : shard) (t : txid), ¬ coordCommitting s t →
    ∀ (p : shard) (v : Int), ¬ coordCommitVotes s t p v

invariant [AgK1_self]
  ∀ (s : shard) (t : txid), ¬ coordCommitting s t →
    coordSelf s t → coordParticipants s t = TSeq.append TSeq.empty s

-- AgK2, split: each clause below is one conjunct of the source clause.
invariant [AgK2_started]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  let agRtr (r : router) (t : txid) : Prop := rTxnReadTs r t ≠ noCommitStamp
  ∀ (s : shard) (t : txid), coordCommitting s t → agStarted s t

invariant [AgK2_router]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  let agRtr (r : router) (t : txid) : Prop := rTxnReadTs r t ≠ noCommitStamp
  ∀ (s : shard) (t : txid), coordCommitting s t →
    ∃ r : router, agRtr r t ∧ rInCommit r t ∧ coordParticipants s t = participantShards (rParticipants r t)

-- AgK3, split: each clause below is one conjunct of the source clause.
invariant [AgK3_started]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  ∀ (s : shard) (t : txid) (p : shard) (v : Int), msgsVoteCommit s t p v → agStarted s t

invariant [AgK3_prepared]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  ∀ (s : shard) (t : txid) (p : shard) (v : Int), msgsVoteCommit s t p v → snapPrepared s t

invariant [AgK3_ts]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  ∀ (s : shard) (t : txid) (p : shard) (v : Int), msgsVoteCommit s t p v → v = snapPrepareTs s t

-- AgK4, split: each clause below is one conjunct of the source clause.
invariant [AgK4_started]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  ∀ (s : shard) (t : txid) (p : shard) (v : Int), coordCommitVotes s t p v → agStarted p t

invariant [AgK4_prepared]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  ∀ (s : shard) (t : txid) (p : shard) (v : Int), coordCommitVotes s t p v → snapPrepared p t

invariant [AgK4_ts]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  ∀ (s : shard) (t : txid) (p : shard) (v : Int), coordCommitVotes s t p v → v = snapPrepareTs p t

invariant [AgK5]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  let agRtr (r : router) (t : txid) : Prop := rTxnReadTs r t ≠ noCommitStamp
  let agOnePC (rp : participantSeq) : Prop :=
    participantsLen rp = 1 ∨
      ∀ i : Int, 1 ≤ i → i ≤ participantsLen rp → participantOps rp i = OpSet.singleton ReqOp.read
  let agAllPrep (rp : participantSeq) (t : txid) : Prop :=
    ∀ p : shard, hasParticipant rp p → agStarted p t ∧ snapPrepared p t
  let agTwoPCTs (rp : participantSeq) (t : txid) (m : Int) : Prop :=
    IsTimestampMaximum (fun ts => ∃ p : shard, hasParticipant rp p ∧ snapPrepareTs p t = ts) emptyMaxChoice m
  ∀ (s : shard) (t : txid) (c : commitStamp), msgsCommit s t c →
    ∃ r : router, agRtr r t ∧ rInCommit r t ∧ hasParticipant (rParticipants r t) s ∧
      ((c = noCommitStamp ∧ agOnePC (rParticipants r t)) ∨
       (agAllPrep (rParticipants r t) t ∧
        ∃ m : Int, agTwoPCTs (rParticipants r t) t m ∧
          c = (if timestamped m = noValueTs then noCommitStamp else timestamped m) ∧ 0 ≤ m))

invariant [AgK6]
  let agStarted (s : shard) (t : txid) : Prop := snapActive s t ∨ snapCommitted s t ∨ snapAborted s t
  let agIsCE (e : logEntry) : Prop := logKind e ≠ LogKind.prepare
  let agRtr (r : router) (t : txid) : Prop := rTxnReadTs r t ≠ noCommitStamp
  let agOnePC (rp : participantSeq) : Prop :=
    participantsLen rp = 1 ∨
      ∀ i : Int, 1 ≤ i → i ≤ participantsLen rp → participantOps rp i = OpSet.singleton ReqOp.read
  let agAllPrep (rp : participantSeq) (t : txid) : Prop :=
    ∀ p : shard, hasParticipant rp p → agStarted p t ∧ snapPrepared p t
  let agTwoPCTs (rp : participantSeq) (t : txid) (m : Int) : Prop :=
    IsTimestampMaximum (fun ts => ∃ p : shard, hasParticipant rp p ∧ snapPrepareTs p t = ts) emptyMaxChoice m
  ∀ (s : shard) (i : Int), 1 ≤ i → i ≤ TSeq.len (log s) →
    let e := TSeq.nth (log s) i
    agIsCE e →
      ∃ r : router, agRtr r (logTxn e) ∧ rInCommit r (logTxn e) ∧
        (snapPrepared s (logTxn e) →
          agAllPrep (rParticipants r (logTxn e)) (logTxn e) ∧
          ∃ m : Int, agTwoPCTs (rParticipants r (logTxn e)) (logTxn e) m ∧ logTs e = m) ∧
        (¬ snapPrepared s (logTxn e) → agOnePC (rParticipants r (logTxn e)))

-- The model's safety property, in one state from the given clauses (hand proof of
-- derive/SnapshotIsolation): order the completed transactions by commit timestamp
-- (writers) or read timestamp (read-only), cut each at its read timestamp.
derive [SnapshotIsolation] from [AgC4, AgC1_committed, AgC1_shard_op, AgC1_version, AgC2,
  AgC3_own, AgC3_srv, AgO2_shard, AgO3_op, AgO3_snap, AgS3_not_aborted, AgS4, AgS5, AgS6,
  AgS8, AgS10_has, AgS10_write, AgS10_version, AgS14, AgK6, AgR1, AgR3, AgR4]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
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
        (@AgC4 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq router_inhabited
            shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited (List operation)
            (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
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
          (@AgC1_committed ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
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
            (@AgC1_shard_op ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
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
              (@AgC1_version ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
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
                (@AgC2 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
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
                  (@AgC3_own ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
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
                    (@AgC3_srv ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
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
                      (@AgO2_shard ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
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
                        (@AgO3_op ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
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
                          (@AgO3_snap ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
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
                            (@AgS3_not_aborted ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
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
                              (@AgS4 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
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
                                (@AgS5 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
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
                                  (@AgS6 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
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
                                    (@AgS8 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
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
                                      (@AgS10_has ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited
                                          router router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited
                                          operation operation_dec_eq operation_inhabited (List operation)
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
                                        (@AgS10_write ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited
                                            router router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited
                                            operation operation_dec_eq operation_inhabited (List operation)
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
                                          (@AgS10_version ρ σ key key_dec_eq key_inhabited txid txid_dec_eq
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
                                              (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request
                                              request_dec_eq request_inhabited (List request)
                                              (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
                                              (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry
                                              logEntry_dec_eq logEntry_inhabited (List logEntry)
                                              (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                              (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap
                                              writeMap_dec_eq writeMap_inhabited snapshotMap snapshotMap_dec_eq
                                              snapshotMap_inhabited (Finset Int)
                                              (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
                                              (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                                              (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp
                                                commitStamp_dec_eq)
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
                                            (@AgS14 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited
                                                router router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited
                                                operation operation_dec_eq operation_inhabited (List operation)
                                                (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                                                (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp
                                                commitStamp_dec_eq commitStamp_inhabited (List txid)
                                                (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                                                (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue
                                                versionValue_dec_eq versionValue_inhabited participantSeq
                                                participantSeq_dec_eq participantSeq_inhabited (List shard)
                                                (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                                                (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request
                                                request_dec_eq request_inhabited (List request)
                                                (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
                                                (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry
                                                logEntry_dec_eq logEntry_inhabited (List logEntry)
                                                (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                                (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap
                                                writeMap_dec_eq writeMap_inhabited snapshotMap snapshotMap_dec_eq
                                                snapshotMap_inhabited (Finset Int)
                                                (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
                                                (@_root_.MongoDB.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                                                (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp
                                                  commitStamp_dec_eq)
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
                                              (@AgK6 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited
                                                  router router_dec_eq router_inhabited shard shard_dec_eq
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
                                                  (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request
                                                  request_dec_eq request_inhabited (List request)
                                                  (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request request_dec_eq)
                                                  (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry
                                                  logEntry_dec_eq logEntry_inhabited (List logEntry)
                                                  (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                                  (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap
                                                  writeMap_dec_eq writeMap_inhabited snapshotMap snapshotMap_dec_eq
                                                  snapshotMap_inhabited (Finset Int)
                                                  (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
                                                  (@_root_.MongoDB.proof_inst.timestampSet_inhabited)
                                                  (Finset commitStamp)
                                                  (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp
                                                    commitStamp_dec_eq)
                                                  (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp)
                                                  (@_root_.MongoDB.proof_inst.timestamps)
                                                  (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
                                                  (@_root_.MongoDB.proof_inst.timestampMembers)
                                                  (@_root_.MongoDB.proof_inst.stampMembers commitStamp
                                                    commitStamp_dec_eq)
                                                  writes (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
                                                  (@_root_.MongoDB.proof_inst.rq request request_inhabited)
                                                  (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
                                                  (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
                                                  (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status
                                                  status_dec_eq status_inhabited status_Enum χ χ_rep χ_rep_lawful σ_sub
                                                  ρ_sub th st) →
                                                (@AgR1 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited
                                                    router router_dec_eq router_inhabited shard shard_dec_eq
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
                                                    (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request
                                                    request_dec_eq request_inhabited (List request)
                                                    (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request
                                                      request_dec_eq)
                                                    (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry
                                                    logEntry_dec_eq logEntry_inhabited (List logEntry)
                                                    (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                                    (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap
                                                    writeMap_dec_eq writeMap_inhabited snapshotMap snapshotMap_dec_eq
                                                    snapshotMap_inhabited (Finset Int)
                                                    (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
                                                    (@_root_.MongoDB.proof_inst.timestampSet_inhabited)
                                                    (Finset commitStamp)
                                                    (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp
                                                      commitStamp_dec_eq)
                                                    (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp)
                                                    (@_root_.MongoDB.proof_inst.timestamps)
                                                    (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
                                                    (@_root_.MongoDB.proof_inst.timestampMembers)
                                                    (@_root_.MongoDB.proof_inst.stampMembers commitStamp
                                                      commitStamp_dec_eq)
                                                    writes (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
                                                    (@_root_.MongoDB.proof_inst.rq request request_inhabited)
                                                    (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
                                                    (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
                                                    (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status
                                                    status_dec_eq status_inhabited status_Enum χ χ_rep χ_rep_lawful
                                                    σ_sub ρ_sub th st) →
                                                  (@AgR3 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq
                                                      txid_inhabited router router_dec_eq router_inhabited shard
                                                      shard_dec_eq shard_inhabited operation operation_dec_eq
                                                      operation_inhabited (List operation)
                                                      (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation
                                                        operation_dec_eq)
                                                      (@_root_.MongoDB.proof_inst.opSeq_inhabited operation) commitStamp
                                                      commitStamp_dec_eq commitStamp_inhabited (List txid)
                                                      (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                                                      (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid) versionValue
                                                      versionValue_dec_eq versionValue_inhabited participantSeq
                                                      participantSeq_dec_eq participantSeq_inhabited (List shard)
                                                      (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                                                      (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request
                                                      request_dec_eq request_inhabited (List request)
                                                      (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request
                                                        request_dec_eq)
                                                      (@_root_.MongoDB.proof_inst.requestSeq_inhabited request) logEntry
                                                      logEntry_dec_eq logEntry_inhabited (List logEntry)
                                                      (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry
                                                        logEntry_dec_eq)
                                                      (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap
                                                      writeMap_dec_eq writeMap_inhabited snapshotMap snapshotMap_dec_eq
                                                      snapshotMap_inhabited (Finset Int)
                                                      (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
                                                      (@_root_.MongoDB.proof_inst.timestampSet_inhabited)
                                                      (Finset commitStamp)
                                                      (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp
                                                        commitStamp_dec_eq)
                                                      (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp)
                                                      (@_root_.MongoDB.proof_inst.timestamps)
                                                      (@_root_.MongoDB.proof_inst.stamps commitStamp commitStamp_dec_eq)
                                                      (@_root_.MongoDB.proof_inst.timestampMembers)
                                                      (@_root_.MongoDB.proof_inst.stampMembers commitStamp
                                                        commitStamp_dec_eq)
                                                      writes (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
                                                      (@_root_.MongoDB.proof_inst.rq request request_inhabited)
                                                      (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
                                                      (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
                                                      (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status
                                                      status_dec_eq status_inhabited status_Enum χ χ_rep χ_rep_lawful
                                                      σ_sub ρ_sub th st) →
                                                    (@AgR4 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq
                                                        txid_inhabited router router_dec_eq router_inhabited shard
                                                        shard_dec_eq shard_inhabited operation operation_dec_eq
                                                        operation_inhabited (List operation)
                                                        (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation
                                                          operation_dec_eq)
                                                        (@_root_.MongoDB.proof_inst.opSeq_inhabited operation)
                                                        commitStamp commitStamp_dec_eq commitStamp_inhabited (List txid)
                                                        (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                                                        (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid)
                                                        versionValue versionValue_dec_eq versionValue_inhabited
                                                        participantSeq participantSeq_dec_eq participantSeq_inhabited
                                                        (List shard)
                                                        (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                                                        (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request
                                                        request_dec_eq request_inhabited (List request)
                                                        (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request
                                                          request_dec_eq)
                                                        (@_root_.MongoDB.proof_inst.requestSeq_inhabited request)
                                                        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
                                                        (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry
                                                          logEntry_dec_eq)
                                                        (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap
                                                        writeMap_dec_eq writeMap_inhabited snapshotMap
                                                        snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                                                        (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
                                                        (@_root_.MongoDB.proof_inst.timestampSet_inhabited)
                                                        (Finset commitStamp)
                                                        (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp
                                                          commitStamp_dec_eq)
                                                        (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp)
                                                        (@_root_.MongoDB.proof_inst.timestamps)
                                                        (@_root_.MongoDB.proof_inst.stamps commitStamp
                                                          commitStamp_dec_eq)
                                                        (@_root_.MongoDB.proof_inst.timestampMembers)
                                                        (@_root_.MongoDB.proof_inst.stampMembers commitStamp
                                                          commitStamp_dec_eq)
                                                        writes (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
                                                        (@_root_.MongoDB.proof_inst.rq request request_inhabited)
                                                        (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
                                                        (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
                                                        (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status
                                                        status_dec_eq status_inhabited status_Enum χ χ_rep χ_rep_lawful
                                                        σ_sub ρ_sub th st) →
                                                      (@SnapshotIsolation ρ σ key key_dec_eq key_inhabited txid
                                                        txid_dec_eq txid_inhabited router router_dec_eq router_inhabited
                                                        shard shard_dec_eq shard_inhabited operation operation_dec_eq
                                                        operation_inhabited (List operation)
                                                        (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation
                                                          operation_dec_eq)
                                                        (@_root_.MongoDB.proof_inst.opSeq_inhabited operation)
                                                        commitStamp commitStamp_dec_eq commitStamp_inhabited (List txid)
                                                        (@_root_.MongoDB.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                                                        (@_root_.MongoDB.proof_inst.txnOrder_inhabited txid)
                                                        versionValue versionValue_dec_eq versionValue_inhabited
                                                        participantSeq participantSeq_dec_eq participantSeq_inhabited
                                                        (List shard)
                                                        (@_root_.MongoDB.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                                                        (@_root_.MongoDB.proof_inst.shardSeq_inhabited shard) request
                                                        request_dec_eq request_inhabited (List request)
                                                        (@_root_.MongoDB.proof_inst.requestSeq_dec_eq request
                                                          request_dec_eq)
                                                        (@_root_.MongoDB.proof_inst.requestSeq_inhabited request)
                                                        logEntry logEntry_dec_eq logEntry_inhabited (List logEntry)
                                                        (@_root_.MongoDB.proof_inst.logSeq_dec_eq logEntry
                                                          logEntry_dec_eq)
                                                        (@_root_.MongoDB.proof_inst.logSeq_inhabited logEntry) writeMap
                                                        writeMap_dec_eq writeMap_inhabited snapshotMap
                                                        snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                                                        (@_root_.MongoDB.proof_inst.timestampSet_dec_eq)
                                                        (@_root_.MongoDB.proof_inst.timestampSet_inhabited)
                                                        (Finset commitStamp)
                                                        (@_root_.MongoDB.proof_inst.stampSet_dec_eq commitStamp
                                                          commitStamp_dec_eq)
                                                        (@_root_.MongoDB.proof_inst.stampSet_inhabited commitStamp)
                                                        (@_root_.MongoDB.proof_inst.timestamps)
                                                        (@_root_.MongoDB.proof_inst.stamps commitStamp
                                                          commitStamp_dec_eq)
                                                        (@_root_.MongoDB.proof_inst.timestampMembers)
                                                        (@_root_.MongoDB.proof_inst.stampMembers commitStamp
                                                          commitStamp_dec_eq)
                                                        writes (@_root_.MongoDB.proof_inst.sq shard shard_inhabited)
                                                        (@_root_.MongoDB.proof_inst.rq request request_inhabited)
                                                        (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
                                                        (@_root_.MongoDB.proof_inst.oq operation operation_inhabited)
                                                        (@_root_.MongoDB.proof_inst.tq txid txid_inhabited) status
                                                        status_dec_eq status_inhabited status_Enum χ χ_rep χ_rep_lawful
                                                        σ_sub ρ_sub th st) := by
  unveil_named [AgC4, AgC1_committed, AgC1_shard_op, AgC1_version, AgC2, AgC3_own, AgC3_srv, AgO2_shard, AgO3_op, AgO3_snap, AgS3_not_aborted, AgS4, AgS5, AgS6, AgS8, AgS10_has, AgS10_write, AgS10_version, AgS14, AgK6, AgR1, AgR3, AgR4] (assumptions := [has_participant, log_read_zero, log_read_hit, log_read_miss])
  exact mdb_si_core h_has_participant h_log_read_zero h_log_read_hit h_log_read_miss h_AgR3 h_AgC4 h_AgC1_committed h_AgC1_shard_op h_AgC1_version h_AgC2 h_AgO2_shard h_AgS4 h_AgS5 h_AgS10_has h_AgS10_write h_AgS10_version h_AgS3_not_aborted h_AgR1 h_AgR4 h_AgC3_own h_AgC3_srv h_AgO3_op h_AgO3_snap h_AgS6 h_AgS8 h_AgS14 h_AgK6

@[veil]
theorem ShardTxnRead_AgC1_shard_op (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        (@AgC1_shard_op ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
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
  unveil_named [AgC1_shard_op]
  intros
  split_ifs <;> intros <;> rename_i t i h1 h2 <;>
  · obtain ⟨j, hj1, hj2, hj⟩ := h_AgC1_shard_op t i h1 h2
    refine ⟨j, hj1, ?_⟩
    split_ifs with hc
    · obtain ⟨hs, rfl⟩ := hc
      rw [← hs] at hj2 hj
      refine ⟨by simp; omega, ?_⟩
      rw [mdb_nth_append_lt _ _ _ hj1 hj2, hj]
    · exact ⟨hj2, hj⟩

@[veil]
theorem ShardTxnAbort_AgC1_shard_op (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnAbort.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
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
          χ_rep_lawful σ_sub ρ_sub s tid _k)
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
        (@AgC1_shard_op ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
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
  unveil_named [AgC1_shard_op, AgC1_committed, AgS3_not_active]
  intros
  rename_i t i h1 h2
  obtain ⟨j, hj1, hj2, hj⟩ := h_AgC1_shard_op t i h1 h2
  refine ⟨j, hj1, ?_⟩
  split_ifs with hc
  · obtain ⟨hs, rfl⟩ := hc
    have hcm := h_AgC1_committed _ i h1 h2
    rw [← hs] at hcm
    have := h_AgS3_not_active _ _ hcm
    simp_all
  · exact ⟨hj2, hj⟩

@[veil]
theorem ShardTxnRead_AgC2 (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        (@AgC2 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq router_inhabited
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
  unveil_named [AgC2, AgS3_not_active]
  intros
  split_ifs <;> intros <;> rename_i s' t hc j h1 h2 <;>
  · split_ifs at h2 ⊢ with hst
    · obtain ⟨rfl, rfl⟩ := hst
      have := h_AgS3_not_active _ _ hc
      simp_all
    · exact h_AgC2 s' t hc j h1 h2

@[veil]
theorem ShardTxnWrite_AgC1_shard_op (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
    [ShardTxnWrite_dec_0 :
      veil_delta%
        @MongoDB.ShardTxnWrite._veil_dec_type_0 shard txid key router operation (List operation) commitStamp (List txid)
          versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
          (Finset Int) (Finset commitStamp) status χ χ_rep (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          writes] :
    ∀ (s : shard) (tid : txid) (k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnWrite.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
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
          χ_rep_lawful σ_sub ρ_sub ShardTxnWrite_dec_0 s tid k)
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
        (@AgC1_shard_op ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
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
  unveil_named [AgC1_shard_op]
  intros
  rename_i t i h1 h2
  obtain ⟨j, hj1, hj2, hj⟩ := h_AgC1_shard_op t i h1 h2
  refine ⟨j, hj1, ?_⟩
  split_ifs with hc
  · obtain ⟨hs, rfl⟩ := hc
    rw [← hs] at hj2 hj
    refine ⟨by simp; omega, ?_⟩
    rw [mdb_nth_append_lt _ _ _ hj1 hj2, hj]
  · exact ⟨hj2, hj⟩

@[veil]
theorem ShardTxnAbort_AgC2 (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnAbort.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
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
          χ_rep_lawful σ_sub ρ_sub s tid _k)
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
        (@AgC2 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq router_inhabited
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
  unveil_named [AgC2, AgS3_not_active]
  intros
  rename_i s' t hc j h1 h2
  split_ifs at h2 ⊢ with hst
  · obtain ⟨rfl, rfl⟩ := hst
    have := h_AgS3_not_active _ _ hc
    simp_all
  · exact h_AgC2 s' t hc j h1 h2

@[veil]
theorem ShardTxnWrite_AgC2 (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
    [ShardTxnWrite_dec_0 :
      veil_delta%
        @MongoDB.ShardTxnWrite._veil_dec_type_0 shard txid key router operation (List operation) commitStamp (List txid)
          versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
          (Finset Int) (Finset commitStamp) status χ χ_rep (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited)
          writes] :
    ∀ (s : shard) (tid : txid) (k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnWrite.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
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
          χ_rep_lawful σ_sub ρ_sub ShardTxnWrite_dec_0 s tid k)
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
        (@AgC2 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq router_inhabited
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
  unveil_named [AgC2, AgS3_not_active]
  intros
  rename_i s' t hc j h1 h2
  split_ifs at h2 ⊢ with hst
  · obtain ⟨rfl, rfl⟩ := hst
    have := h_AgS3_not_active _ _ hc
    simp_all
  · exact h_AgC2 s' t hc j h1 h2

@[veil]
theorem ShardTxnCommit_AgC2 (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        (@AgC2 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq router_inhabited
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
  unveil_named [AgC2]
  intros
  split_ifs <;> intros <;> rename_i s' t hc j h1 h2 <;>
  · by_cases hst : s = s' ∧ tid = t
    · obtain ⟨rfl, rfl⟩ := hst
      refine ⟨((st.ops tid).length : ℤ) + j, by omega, ?_, ?_⟩
      · simp; omega
      · simp only [eq_self_iff_true, ↓reduceIte]
        rw [mdb_nth_concat_right _ _ _ (by omega) (by omega)]
        congr 1
        omega
    · have hc' := hc (fun h1 h2 => hst ⟨h1, h2⟩)
      obtain ⟨i, hi1, hi2, hi⟩ := h_AgC2 s' t hc' j h1 h2
      split_ifs with ht
      · subst ht
        exact ⟨i, hi1, by simp; omega, by rw [mdb_nth_concat_left _ _ _ hi1 hi2, hi]⟩
      · exact ⟨i, hi1, hi2, hi⟩

@[veil]
theorem ShardTxnCommit_AgC1_shard_op (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        (@AgC1_shard_op ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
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
  unveil_named [AgC1_shard_op, AgO2_shard]
  intros
  split_ifs <;> intros <;> rename_i t i h1 h2 <;>
  · split_ifs at h2 ⊢ with ht
    · subst ht
      have h2' : i ≤ ((st.ops tid).length : ℤ) + (st.shardOps s tid).length := by simpa using h2
      by_cases hi : i ≤ ((st.ops tid).length : ℤ)
      · rw [mdb_nth_concat_left _ _ _ h1 hi]
        exact h_AgC1_shard_op tid i h1 hi
      · rw [mdb_nth_concat_right _ _ _ (by omega) h2']
        have hcat := h_AgO2_shard s tid (i - (st.ops tid).length) (by omega) (by omega)
        rw [hcat]
        exact ⟨i - (st.ops tid).length, by omega, by omega, rfl⟩
    · exact h_AgC1_shard_op t i h1 h2

@[veil]
theorem ShardTxnAbort_AgS2 (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnAbort.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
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
          χ_rep_lawful σ_sub ρ_sub s tid _k)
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
        (@AgS2 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq router_inhabited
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
  unveil_named [AgS2]
  classical
  intros
  rename_i s'
  obtain ⟨q, hq⟩ := h_AgS2 s'
  by_cases hs : s = s'
  · subst hs
    refine ⟨q.filter (fun x => decide (x ≠ tid)), fun t => ?_⟩
    rw [← mdb_mem_iff_listNth, List.mem_filter]
    have := hq t
    rw [← mdb_mem_iff_listNth] at this
    rw [← this]
    by_cases ht : tid = t
    · subst ht; simp
    · simp [ht, Ne.symm ht]
  · refine ⟨q, fun t => ?_⟩
    rw [← hq t]
    simp [hs]

@[veil]
theorem ShardTxnStart_AgS2 (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
    [ShardTxnStart_dec_0 :
      veil_delta%
        @MongoDB.ShardTxnStart._veil_dec_type_0 shard txid key router operation (List operation) commitStamp (List txid)
          versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap snapshotMap
          (Finset Int) (Finset commitStamp) status χ (@_root_.MongoDB.proof_inst.lq logEntry logEntry_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep] :
    ∀ (s : shard) (tid : txid),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnStart.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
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
          χ_rep_lawful σ_sub ρ_sub ShardTxnStart_dec_0 ShardTxnStart_dec_1 s tid)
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
        (@AgS2 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq router_inhabited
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
  unveil_named [AgS2]
  intros
  rename_i s'
  obtain ⟨q, hq⟩ := h_AgS2 s'
  by_cases hs : s = s'
  · subst hs
    refine ⟨q ++ [tid], fun t => ?_⟩
    rw [← mdb_mem_iff_listNth]
    have := hq t
    rw [← mdb_mem_iff_listNth] at this
    rw [List.mem_append, List.mem_singleton, ← this]
    by_cases ht : tid = t
    · subst ht; simp
    · simp [ht, Ne.symm ht]
  · refine ⟨q, fun t => ?_⟩
    rw [← hq t]
    simp [hs]

@[veil]
theorem ShardTxnCommit_AgC4 (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        (@AgC4 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq router_inhabited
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
  unveil_named [AgC4]
  intros
  split_ifs <;> intros <;>
  · obtain ⟨q, hq⟩ := h_AgC4
    by_cases hsh : st.shardOps s tid = []
    · refine ⟨q, fun t => ?_⟩
      rw [← hq t]
      by_cases ht : tid = t
      · subst ht; simp [hsh]
      · simp [ht]
    · refine ⟨q ++ [tid], fun t => ?_⟩
      rw [← mdb_mem_iff_listNth, List.mem_append, List.mem_singleton]
      have := hq t
      rw [← mdb_mem_iff_listNth] at this
      rw [← this]
      by_cases ht : tid = t
      · subst ht; simp [hsh]
      · simp [ht, Ne.symm ht]

@[veil]
theorem ShardTxnCommit_AgS2 (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        (@AgS2 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq router_inhabited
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
  unveil_named [AgS2]
  classical
  intros
  split_ifs <;> intros <;> rename_i s' <;>
  · obtain ⟨q, hq⟩ := h_AgS2 s'
    by_cases hs : s = s'
    · subst hs
      refine ⟨q.filter (fun x => decide (x ≠ tid)), fun t => ?_⟩
      rw [← mdb_mem_iff_listNth, List.mem_filter]
      have := hq t
      rw [← mdb_mem_iff_listNth] at this
      rw [← this]
      by_cases ht : tid = t
      · subst ht; simp
      · simp [ht, Ne.symm ht]
    · refine ⟨q, fun t => ?_⟩
      rw [← hq t]
      simp [hs]

@[veil]
theorem ShardTxnPrepare_AgTypeOK_5_ts (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        (@AgTypeOK_5_ts ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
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
  unveil_named [AgTypeOK_5_ts, AgTypeOK_7_ts, AgS2, AgS1_active] (assumptions := [prepare_fields])
  intro _ _ _ _ mx hmx _ hact _ _ ma _ _ s1 i h1 h2
  obtain ⟨q, hq⟩ := h_AgS2 s
  __veil_neutralize_decidable_inst at hmx
  obtain ⟨-, hle, -, -⟩ := mdb_candidate_max_c (st.log s) th.logTs (st.snapActive s) (st.snapTs s) q
    (fun t ht => (hq t).mp (h_AgS1_active s t ht)) mx th.emptyMaxChoice hmx
  have := hle tid hact
  have h0 := h_AgTypeOK_7_ts s tid (Or.inl hact)
  split_ifs at h2 ⊢ with hs
  · subst hs
    have h2' : i ≤ ((st.log s).length : ℤ) + 1 := by simpa using h2
    by_cases hi : i ≤ ((st.log s).length : ℤ)
    · rw [mdb_nth_append_lt _ _ _ h1 hi]
      exact h_AgTypeOK_5_ts s i h1 hi
    · rw [mdb_nth_append_last' _ _ _ (by omega), (h_prepare_fields _ _).2.1]
      omega
  · exact h_AgTypeOK_5_ts s1 i h1 h2

@[veil]
theorem ShardTxnCommit_AgTypeOK_5_ts (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        (@AgTypeOK_5_ts ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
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
  unveil_named [AgTypeOK_5_ts, AgTypeOK_7_ts, AgTypeOK_7_prepare_ts, AgS2, AgS1_active] (assumptions := [commit_fields, durable_commit_fields])
  intro _ a _
  split_ifs with hnc
  · intro mx hmx _ hact _ _ _ s1 i h1 h2
    obtain ⟨q, hq⟩ := h_AgS2 s
    __veil_neutralize_decidable_inst at hmx
    obtain ⟨-, hle, -, -⟩ := mdb_candidate_max_c (st.log s) th.logTs (st.snapActive s) (st.snapTs s) q
      (fun t ht => (hq t).mp (h_AgS1_active s t ht)) mx th.emptyMaxChoice hmx
    have := hle tid hact
    have h0 := h_AgTypeOK_7_ts s tid (Or.inl hact)
    split_ifs at h2 ⊢ with hs
    · subst hs
      have h2' : i ≤ ((st.log s).length : ℤ) + 1 := by simpa using h2
      by_cases hi : i ≤ ((st.log s).length : ℤ)
      · rw [mdb_nth_append_lt _ _ _ h1 hi]
        exact h_AgTypeOK_5_ts s i h1 hi
      · rw [mdb_nth_append_last' _ _ _ (by omega), (h_commit_fields _ _ _).2.1]
        omega
    · exact h_AgTypeOK_5_ts s1 i h1 h2
  · intro _ hact hprep _ hpts _ s1 i h1 h2
    have h0 := h_AgTypeOK_7_prepare_ts s tid (Or.inl hact)
    split_ifs at h2 ⊢ with hs
    · subst hs
      have h2' : i ≤ ((st.log s).length : ℤ) + 1 := by simpa using h2
      by_cases hi : i ≤ ((st.log s).length : ℤ)
      · rw [mdb_nth_append_lt _ _ _ h1 hi]
        exact h_AgTypeOK_5_ts s i h1 hi
      · rw [mdb_nth_append_last' _ _ _ (by omega), (h_durable_commit_fields _ _ _ _).2.1]
        omega
    · exact h_AgTypeOK_5_ts s1 i h1 h2

@[veil]
theorem ShardTxnCommit_AgS8 (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        (@AgS8 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq router_inhabited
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
  unveil_named [AgS8, AgS9, AgS2, AgS1_active] (assumptions := [commit_fields, durable_commit_fields])
  intro _ a _
  split_ifs with hnc
  · intro mx hmx _ hact _ _ _ s1 i h1 h2 hce
    obtain ⟨q, hq⟩ := h_AgS2 s
    __veil_neutralize_decidable_inst at hmx
    obtain ⟨-, hle, -, -⟩ := mdb_candidate_max_c (st.log s) th.logTs (st.snapActive s) (st.snapTs s) q
      (fun t ht => (hq t).mp (h_AgS1_active s t ht)) mx th.emptyMaxChoice hmx
    have := hle tid hact
    split_ifs at h2 hce ⊢ with hs
    · subst hs
      have h2' : i ≤ ((st.log s).length : ℤ) + 1 := by simpa using h2
      by_cases hi : i ≤ ((st.log s).length : ℤ)
      · rw [mdb_nth_append_lt _ _ _ h1 hi] at hce ⊢
        exact h_AgS8 s i h1 hi hce
      · rw [mdb_nth_append_last' _ _ _ (by omega)]
        rw [(h_commit_fields _ _ _).2.1, (h_commit_fields _ _ _).2.2.1]
        omega
    · exact h_AgS8 s1 i h1 h2 hce
  · intro _ hact hprep _ hpts _ s1 i h1 h2 hce
    have h9 := h_AgS9 s tid (Or.inl hact) hprep
    split_ifs at h2 hce ⊢ with hs
    · subst hs
      have h2' : i ≤ ((st.log s).length : ℤ) + 1 := by simpa using h2
      by_cases hi : i ≤ ((st.log s).length : ℤ)
      · rw [mdb_nth_append_lt _ _ _ h1 hi] at hce ⊢
        exact h_AgS8 s i h1 hi hce
      · rw [mdb_nth_append_last' _ _ _ (by omega)]
        rw [(h_durable_commit_fields _ _ _ _).2.1, (h_durable_commit_fields _ _ _ _).2.2.1]
        omega
    · exact h_AgS8 s1 i h1 h2 hce

@[veil]
theorem ShardTxnPrepare_AgTypeOK_7_prepare_ts (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        (@AgTypeOK_7_prepare_ts ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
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
  unveil_named [AgTypeOK_7_prepare_ts, AgTypeOK_7_ts, AgS2, AgS1_active]
  intro _ _ _ _ mx hmx _ hact _ _ ma _ _ s1 t hst
  obtain ⟨q, hq⟩ := h_AgS2 s
  __veil_neutralize_decidable_inst at hmx
  obtain ⟨-, hle, -, -⟩ := mdb_candidate_max_c (st.log s) th.logTs (st.snapActive s) (st.snapTs s) q
    (fun t ht => (hq t).mp (h_AgS1_active s t ht)) mx th.emptyMaxChoice hmx
  have := hle tid hact
  have h0 := h_AgTypeOK_7_ts s tid (Or.inl hact)
  split_ifs with hs
  · omega
  · exact h_AgTypeOK_7_prepare_ts s1 t hst

@[veil]
theorem ShardTxnPrepare_AgS9 (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        (@AgS9 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq router_inhabited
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
  unveil_named [AgS9, AgS2, AgS1_active]
  intro _ _ _ _ mx hmx _ hact _ _ ma _ _ s1 t hst hp
  obtain ⟨q, hq⟩ := h_AgS2 s
  __veil_neutralize_decidable_inst at hmx
  obtain ⟨-, hle, -, -⟩ := mdb_candidate_max_c (st.log s) th.logTs (st.snapActive s) (st.snapTs s) q
    (fun t ht => (hq t).mp (h_AgS1_active s t ht)) mx th.emptyMaxChoice hmx
  have := hle tid hact
  split_ifs with hs
  · obtain ⟨rfl, rfl⟩ := hs
    omega
  · exact h_AgS9 s1 t hst (hp (fun h1 h2 => hs ⟨h1, h2⟩))

@[veil]
theorem ShardTxnPrepare_AgO4_srv (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        (@AgO4_srv ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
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
  unveil_named [AgO4_srv] (assumptions := [log_read_zero, log_read_hit, log_read_miss, prepare_fields])
  intro _ _ _ _ mx hmx _ hact _ _ ma _ _
  intro s1 t hab i h1 h2 hread hnow
  have hpre := h_AgO4_srv s1 t hab i h1 h2 hread hnow
  split_ifs with hs
  · subst hs
    rw [hpre, mdb_lrp_append_nq h_log_read_zero h_log_read_hit h_log_read_miss _ _ _ _
      (fun hce => absurd (h_prepare_fields _ _).1 hce)]
  · exact hpre

@[veil]
theorem ShardTxnPrepare_AgC3_srv (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        (@AgC3_srv ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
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
  unveil_named [AgC3_srv] (assumptions := [log_read_zero, log_read_hit, log_read_miss, prepare_fields])
  intro _ _ _ _ mx hmx _ hact _ _ ma _ _
  intro t i h1 h2 hread hnow
  have hpre := h_AgC3_srv t i h1 h2 hread hnow
  split_ifs with hs
  · rw [hpre, ← hs, mdb_lrp_append_nq h_log_read_zero h_log_read_hit h_log_read_miss _ _ _ _
      (fun hce => absurd (h_prepare_fields _ _).1 hce)]
  · exact hpre

@[veil]
theorem ShardTxnPrepare_AgS15 (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        (@AgS15 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq router_inhabited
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
  unveil_named [AgS15] (assumptions := [log_read_zero, log_read_hit, log_read_miss, prepare_fields])
  intro _ _ _ _ mx hmx _ hact _ _ ma _ _
  intro s1 t k hact1 hnw htrig
  split_ifs at htrig ⊢ with hs
  · subst hs
    have hpre := h_AgS15 s t k hact1 hnw (fun x hx1 hx2 hx3 x1 hx11 hx12 hx4 hx5 hx6 hx7 hx8 => by
      have e1 := mdb_nth_append_lt (st.log s) (th.makePrepare (mx + 1) tid) x hx2 hx3
      have e2 := mdb_nth_append_lt (st.log s) (th.makePrepare (mx + 1) tid) x1 hx11 hx12
      exact htrig x (by rw [e1]; exact hx1) hx2 (by simp; omega) x1 hx11 (by simp; omega)
        (by rw [e1]; exact hx4) (by rw [e2]; exact hx5) (by rw [e1, e2]; exact hx6)
        (by rw [e2]; exact hx7) (by rw [e2]; exact hx8))
    rw [hpre, mdb_lrp_append_nq h_log_read_zero h_log_read_hit h_log_read_miss _ _ _ _
      (fun hce => absurd (h_prepare_fields _ _).1 hce)]
  · exact h_AgS15 s1 t k hact1 hnw htrig

@[veil]
theorem ShardTxnPrepare_AgO5 (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        (@AgO5 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq router_inhabited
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
  unveil_named [AgO5, AgO1, AgS5, AgS8, AgS2, AgS1_active]
  intro _ _ _ _ mx hmx _ hact _ _ ma _ _
  intro s1 t t2 k hne x hx1 hx2 hread hkey hact2 hprep2 hsw
  obtain ⟨q, hq⟩ := h_AgS2 s
  __veil_neutralize_decidable_inst at hmx
  obtain ⟨hlog, hle, -, -⟩ := mdb_candidate_max_c (st.log s) th.logTs (st.snapActive s) (st.snapTs s) q
    (fun t ht => (hq t).mp (h_AgS1_active s t ht)) mx th.emptyMaxChoice hmx
  split_ifs with hs
  · obtain ⟨rfl, rfl⟩ := hs
    cases hta : st.snapActive s t
    · cases htc : st.snapCommitted s t
      · have h0 := h_AgO1 s t hta htc
        rw [h0] at hx2
        simp at hx2
        omega
      · obtain ⟨a, ha1, ha2, hace, hatx⟩ := h_AgS5 s t htc
        have h8 := h_AgS8 s a ha1 ha2 hace
        rw [hatx] at h8
        have := hlog a ha1 ha2
        omega
    · have := hle t hta
      omega
  · exact h_AgO5 s1 t t2 k hne x hx1 hx2 hread hkey hact2 (hprep2 (fun h1 h2 => hs ⟨h1, h2⟩)) hsw

@[veil]
theorem ShardTxnPrepare_AgK6 (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        (@AgK6 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq router_inhabited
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
  unveil_named [AgK6, AgR3, AgR1, AgS4, AgS3_not_active] (assumptions := [prepare_fields])
  intro _ _ _ _ mx hmx _ hact hnp _ ma _ _
  intro s1 i h1 h2 hce
  have hold : ∃ (h2' : i ≤ ((st.log s1).length : ℤ)),
      TLA.listNth (if s = s1 then st.log s ++ [th.makePrepare (mx + 1) tid] else st.log s1) i =
        TLA.listNth (st.log s1) i := by
    split_ifs at h2 hce ⊢ with hs
    · subst hs
      by_cases hi : i ≤ ((st.log s).length : ℤ)
      · exact ⟨hi, mdb_nth_append_lt _ _ _ h1 hi⟩
      · exfalso
        have hi' : i = (st.log s).length + 1 := by simp at h2; omega
        rw [mdb_nth_append_last' _ _ _ hi', (h_prepare_fields _ _).1] at hce
        exact hce rfl
    · exact ⟨h2, rfl⟩
  obtain ⟨h2', he⟩ := hold
  rw [he] at hce ⊢
  obtain ⟨r, hr, hrc, hP, hN⟩ := h_AgK6 s1 i h1 h2' hce
  refine ⟨r, hr, hrc, ?_⟩
  by_cases hu : th.logTxn (TLA.listNth (st.log s1) i) = tid
  · have hc1 := h_AgS4 s1 i h1 h2' hce
    rw [hu] at hc1 hr hrc hP hN ⊢
    have hs1 : s ≠ s1 := by
      intro hs
      subst hs
      have := h_AgS3_not_active s tid hc1
      simp [hact] at this
    have hnp1 : st.snapPrepared s1 tid = false := by
      cases hp1 : st.snapPrepared s1 tid
      · rfl
      · exfalso
        obtain ⟨hall, -⟩ := hP hp1
        obtain ⟨r', hr', hpart, -⟩ := h_AgR3 s tid (Or.inl hact)
        have er := h_AgR1 tid r' r hr' hr
        subst er
        have := (hall s hpart).2
        simp [hnp] at this
    constructor
    · intro hp'
      have := hp' (fun h => absurd h hs1)
      simp [hnp1] at this
    · intro _ _
      exact hN hnp1
  · have hne : ¬ tid = th.logTxn (TLA.listNth (st.log s1) i) := fun h => hu h.symm
    constructor
    · intro hp'
      obtain ⟨hall, htwo⟩ := hP (hp' (fun _ => hne))
      refine ⟨fun p hp => ⟨(hall p hp).1, fun _ => (hall p hp).2⟩, ?_⟩
      simp only [hne, and_false, ↓reduceIte]
      exact htwo
    · intro _ hnp'
      exact hN hnp'

@[veil]
theorem ShardTxnCommit_AgO4_srv (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        (@AgO4_srv ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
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
  unveil_named [AgO4_srv, AgO5, AgO1, AgS5, AgS8, AgS9, AgS2, AgS1_active] (assumptions := [log_read_zero, log_read_hit, log_read_miss, commit_fields, durable_commit_fields, snapshot_writes_domain])
  intro _ a _
  split_ifs with hnc
  · intro mx hmx _ hact hnp _ _
    obtain ⟨q, hq⟩ := h_AgS2 s
    __veil_neutralize_decidable_inst at hmx
    obtain ⟨hlog, hle, -, -⟩ := mdb_candidate_max_c (st.log s) th.logTs (st.snapActive s) (st.snapTs s) q
      (fun t ht => (hq t).mp (h_AgS1_active s t ht)) mx th.emptyMaxChoice hmx
    intro s1 t hab i h1 h2 hread hnow
    have hpre := h_AgO4_srv s1 t hab i h1 h2 hread hnow
    split_ifs with hs
    · subst hs
      have hts : st.snapTs s t ≤ mx := by
        cases hta : st.snapActive s t
        · cases htc : st.snapCommitted s t
          · have h0 := h_AgO1 s t hta htc
            rw [h0] at h2
            simp at h2
            omega
          · obtain ⟨e, he1, he2, hece, hetx⟩ := h_AgS5 s t htc
            have h8 := h_AgS8 s e he1 he2 hece
            rw [hetx] at h8
            have := hlog e he1 he2
            omega
        · exact hle t hta
      rw [hpre, mdb_lrp_append_nq h_log_read_zero h_log_read_hit h_log_read_miss _ _ _ _
        (fun _ _ => by rw [(h_commit_fields _ _ _).2.1]; omega)]
    · exact hpre
  · intro _ hact hprep _ hpts _
    intro s1 t hab i h1 h2 hread hnow
    have hpre := h_AgO4_srv s1 t hab i h1 h2 hread hnow
    split_ifs with hs
    · subst hs
      rw [hpre, mdb_lrp_append_nq h_log_read_zero h_log_read_hit h_log_read_miss _ _ _ _ ?_]
      intro _ hk
      rw [(h_durable_commit_fields _ _ _ _).2.1]
      rw [(h_durable_commit_fields _ _ _ _).2.2.2.1, h_snapshot_writes_domain] at hk
      by_cases htt : t = tid
      · subst htt
        have h9 := h_AgS9 s t (Or.inl hact) hprep
        omega
      · have h5 := h_AgO5 s t tid _ htt i h1 h2 hread rfl hact hprep hk
        omega
    · exact hpre

@[veil]
theorem ShardTxnCommit_AgS15 (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        (@AgS15 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq router_inhabited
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
  unveil_named [AgS15, AgS7, AgS2, AgS1_active] (assumptions := [log_read_zero, log_read_hit, log_read_miss, commit_fields, durable_commit_fields, snapshot_writes_domain])
  intro _ a _
  split_ifs with hnc
  · intro mx hmx _ hact hnp _ _
    obtain ⟨q, hq⟩ := h_AgS2 s
    __veil_neutralize_decidable_inst at hmx
    obtain ⟨-, hle, -, -⟩ := mdb_candidate_max_c (st.log s) th.logTs (st.snapActive s) (st.snapTs s) q
      (fun t ht => (hq t).mp (h_AgS1_active s t ht)) mx th.emptyMaxChoice hmx
    intro s1 t k hnt hact1 hnw htrig
    split_ifs at htrig ⊢ with hs
    · subst hs
      have hpre := h_AgS15 s t k hact1 hnw (fun x hx1 hx2 hx3 x1 hx11 hx12 hx4 hx5 hx6 hx7 hx8 => by
        have e1 := mdb_nth_append_lt (st.log s)
          (th.makeCommit (th.snapshotWrites (st.snapValues s tid)) (mx + 1) tid) x hx2 hx3
        have e2 := mdb_nth_append_lt (st.log s)
          (th.makeCommit (th.snapshotWrites (st.snapValues s tid)) (mx + 1) tid) x1 hx11 hx12
        exact htrig x (by rw [e1]; exact hx1) hx2 (by simp; omega) x1 hx11 (by simp; omega)
          (by rw [e1]; exact hx4) (by rw [e2]; exact hx5) (by rw [e1, e2]; exact hx6)
          (by rw [e2]; exact hx7) (by rw [e2]; exact hx8))
      have := hle t hact1
      rw [hpre, mdb_lrp_append_nq h_log_read_zero h_log_read_hit h_log_read_miss _ _ _ _
        (fun _ _ => by rw [(h_commit_fields _ _ _).2.1]; omega)]
    · exact h_AgS15 s1 t k hact1 hnw htrig
  · intro _ hact hprep _ hpts _
    intro s1 t k hnt hact1 hnw htrig
    split_ifs at htrig ⊢ with hs
    · subst hs
      have hpre := h_AgS15 s t k hact1 hnw (fun x hx1 hx2 hx3 x1 hx11 hx12 hx4 hx5 hx6 hx7 hx8 => by
        have e1 := mdb_nth_append_lt (st.log s)
          (th.makeDurableCommit (th.snapshotWrites (st.snapValues s tid)) (th.stampValue a) tid
            (th.stampValue a)) x hx2 hx3
        have e2 := mdb_nth_append_lt (st.log s)
          (th.makeDurableCommit (th.snapshotWrites (st.snapValues s tid)) (th.stampValue a) tid
            (th.stampValue a)) x1 hx11 hx12
        exact htrig x (by rw [e1]; exact hx1) hx2 (by simp; omega) x1 hx11 (by simp; omega)
          (by rw [e1]; exact hx4) (by rw [e2]; exact hx5) (by rw [e1, e2]; exact hx6)
          (by rw [e2]; exact hx7) (by rw [e2]; exact hx8))
      have htne : ¬ t = tid := fun h => hnt rfl h.symm
      rw [hpre, mdb_lrp_append_nq h_log_read_zero h_log_read_hit h_log_read_miss _ _ _ _ ?_]
      intro _ hk
      by_contra hle
      push_neg at hle
      obtain ⟨p, hp1, hp2, hpk, hptx⟩ := h_AgS7 s tid (Or.inl hact) hprep
      have hlast := mdb_nth_append_last (st.log s)
        (th.makeDurableCommit (th.snapshotWrites (st.snapValues s tid)) (th.stampValue a) tid (th.stampValue a))
      have ep := mdb_nth_append_lt (st.log s)
        (th.makeDurableCommit (th.snapshotWrites (st.snapValues s tid)) (th.stampValue a) tid (th.stampValue a))
        p hp1 hp2
      have := htrig p (by rw [ep, hptx]; exact fun h => htne h.symm) hp1 (by simp; omega)
        ((st.log s).length + 1) (by omega) (by simp)
        (by rw [ep]; exact hpk)
        (by rw [hlast, (h_durable_commit_fields _ _ _ _).1]; simp)
        (by rw [hlast, ep, hptx, (h_durable_commit_fields _ _ _ _).2.2.1])
        (by rw [hlast]; exact hle)
        (by rw [hlast]; exact hk)
      rw [hnw] at this
      exact absurd this (by simp)
    · exact h_AgS15 s1 t k hact1 hnw htrig

@[veil]
theorem ShardTxnCommit_AgC3_srv (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        (@AgC3_srv ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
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
  unveil_named [AgC3_srv, AgC1_committed, AgC1_shard_op, AgS3_not_active, AgO2_shard, AgO4_srv, AgO5, AgO1, AgS5, AgS8, AgS9, AgS2, AgS1_active] (assumptions := [log_read_zero, log_read_hit, log_read_miss, commit_fields, durable_commit_fields, snapshot_writes_domain])
  intro _ a _
  split_ifs with hnc
  · intro mx hmx _ hact hnp hab _
    obtain ⟨q, hq⟩ := h_AgS2 s
    __veil_neutralize_decidable_inst at hmx
    obtain ⟨hlog, hle, -, -⟩ := mdb_candidate_max_c (st.log s) th.logTs (st.snapActive s) (st.snapTs s) q
      (fun t ht => (hq t).mp (h_AgS1_active s t ht)) mx th.emptyMaxChoice hmx
    have hself := hle tid hact
    intro t i h1 h2 hread hnow
    by_cases htt : tid = t
    · subst htt
      simp only [eq_self_iff_true, ↓reduceIte] at h2 hread hnow ⊢
      have h2' : i ≤ ((st.ops tid).length : ℤ) + (st.shardOps s tid).length := by simpa using h2
      by_cases hi : i ≤ ((st.ops tid).length : ℤ)
      · have e := mdb_nth_concat_left (st.ops tid) (st.shardOps s tid) i h1 hi
        rw [e] at hread ⊢
        have hnow' : ∀ x, 1 ≤ x → x ≤ i - 1 →
            th.operationKind (TLA.listNth (st.ops tid) x) = MongoDBData.OpKind.write →
            ¬ th.operationKey (TLA.listNth (st.ops tid) x) = th.operationKey (TLA.listNth (st.ops tid) i) := by
          intro x hx1 hx2 hx3
          have ex := mdb_nth_concat_left (st.ops tid) (st.shardOps s tid) x hx1 (by omega)
          have := hnow x hx1 hx2 (by rw [ex]; exact hx3)
          rw [ex, e] at this
          exact this
        have hpre := h_AgC3_srv tid i h1 hi hread hnow'
        have hcs : ¬ s = st.catalog (th.operationKey (TLA.listNth (st.ops tid) i)) := by
          intro hs
          have hc := h_AgC1_committed tid i h1 hi
          rw [← hs] at hc
          have := h_AgS3_not_active s tid hc
          simp [hact] at this
        rw [if_neg hcs]
        exact hpre
      · have e := mdb_nth_concat_right (st.ops tid) (st.shardOps s tid) i (by omega) h2'
        rw [e] at hread ⊢
        have hi1 : 1 ≤ i - (st.ops tid).length := by omega
        have hi2 : i - (st.ops tid).length ≤ ((st.shardOps s tid).length : ℤ) := by omega
        have hnow' : ∀ x, 1 ≤ x → x ≤ i - (st.ops tid).length - 1 →
            th.operationKind (TLA.listNth (st.shardOps s tid) x) = MongoDBData.OpKind.write →
            ¬ th.operationKey (TLA.listNth (st.shardOps s tid) x) =
              th.operationKey (TLA.listNth (st.shardOps s tid) (i - (st.ops tid).length)) := by
          intro x hx1 hx2 hx3
          have ex := mdb_nth_concat_right (st.ops tid) (st.shardOps s tid) (x + (st.ops tid).length)
            (by omega) (by omega)
          have := hnow (x + (st.ops tid).length) (by omega) (by omega) (by rw [ex]; simpa using hx3)
          rw [ex, e] at this
          simpa using this
        have hpre := h_AgO4_srv s tid hab (i - (st.ops tid).length) hi1 hi2 hread hnow'
        have hcat := h_AgO2_shard s tid (i - (st.ops tid).length) hi1 hi2
        rw [hcat, if_pos rfl, hpre, mdb_lrp_append_nq h_log_read_zero h_log_read_hit h_log_read_miss _ _ _ _
          (fun _ _ => by rw [(h_commit_fields _ _ _).2.1]; omega)]
    · simp only [htt, ↓reduceIte] at h2 hread hnow ⊢
      have hpre := h_AgC3_srv t i h1 h2 hread hnow
      split_ifs with hs
      · rw [hpre, ← hs, mdb_lrp_append_nq h_log_read_zero h_log_read_hit h_log_read_miss _ _ _ _ ?_]
        intro _ _
        have hc := h_AgC1_committed t i h1 h2
        rw [← hs] at hc
        obtain ⟨e, he1, he2, hece, hetx⟩ := h_AgS5 s t hc
        have h8 := h_AgS8 s e he1 he2 hece
        rw [hetx] at h8
        have := hlog e he1 he2
        rw [(h_commit_fields _ _ _).2.1]
        omega
      · exact hpre
  · intro _ hact hprep hab hpts _
    have h9 := h_AgS9 s tid (Or.inl hact) hprep
    intro t i h1 h2 hread hnow
    by_cases htt : tid = t
    · subst htt
      simp only [eq_self_iff_true, ↓reduceIte] at h2 hread hnow ⊢
      have h2' : i ≤ ((st.ops tid).length : ℤ) + (st.shardOps s tid).length := by simpa using h2
      by_cases hi : i ≤ ((st.ops tid).length : ℤ)
      · have e := mdb_nth_concat_left (st.ops tid) (st.shardOps s tid) i h1 hi
        rw [e] at hread ⊢
        have hnow' : ∀ x, 1 ≤ x → x ≤ i - 1 →
            th.operationKind (TLA.listNth (st.ops tid) x) = MongoDBData.OpKind.write →
            ¬ th.operationKey (TLA.listNth (st.ops tid) x) = th.operationKey (TLA.listNth (st.ops tid) i) := by
          intro x hx1 hx2 hx3
          have ex := mdb_nth_concat_left (st.ops tid) (st.shardOps s tid) x hx1 (by omega)
          have := hnow x hx1 hx2 (by rw [ex]; exact hx3)
          rw [ex, e] at this
          exact this
        have hpre := h_AgC3_srv tid i h1 hi hread hnow'
        have hcs : ¬ s = st.catalog (th.operationKey (TLA.listNth (st.ops tid) i)) := by
          intro hs
          have hc := h_AgC1_committed tid i h1 hi
          rw [← hs] at hc
          have := h_AgS3_not_active s tid hc
          simp [hact] at this
        rw [if_neg hcs]
        exact hpre
      · have e := mdb_nth_concat_right (st.ops tid) (st.shardOps s tid) i (by omega) h2'
        rw [e] at hread ⊢
        have hi1 : 1 ≤ i - (st.ops tid).length := by omega
        have hi2 : i - (st.ops tid).length ≤ ((st.shardOps s tid).length : ℤ) := by omega
        have hnow' : ∀ x, 1 ≤ x → x ≤ i - (st.ops tid).length - 1 →
            th.operationKind (TLA.listNth (st.shardOps s tid) x) = MongoDBData.OpKind.write →
            ¬ th.operationKey (TLA.listNth (st.shardOps s tid) x) =
              th.operationKey (TLA.listNth (st.shardOps s tid) (i - (st.ops tid).length)) := by
          intro x hx1 hx2 hx3
          have ex := mdb_nth_concat_right (st.ops tid) (st.shardOps s tid) (x + (st.ops tid).length)
            (by omega) (by omega)
          have := hnow (x + (st.ops tid).length) (by omega) (by omega) (by rw [ex]; simpa using hx3)
          rw [ex, e] at this
          simpa using this
        have hpre := h_AgO4_srv s tid hab (i - (st.ops tid).length) hi1 hi2 hread hnow'
        have hcat := h_AgO2_shard s tid (i - (st.ops tid).length) hi1 hi2
        rw [hcat, if_pos rfl, hpre, mdb_lrp_append_nq h_log_read_zero h_log_read_hit h_log_read_miss _ _ _ _
          (fun _ _ => by rw [(h_durable_commit_fields _ _ _ _).2.1]; omega)]
    · simp only [htt, ↓reduceIte] at h2 hread hnow ⊢
      have hpre := h_AgC3_srv t i h1 h2 hread hnow
      split_ifs with hs
      · rw [hpre, ← hs, mdb_lrp_append_nq h_log_read_zero h_log_read_hit h_log_read_miss _ _ _ _ ?_]
        intro _ hk
        have hc := h_AgC1_committed t i h1 h2
        obtain ⟨j, hj1, hj2, hj⟩ := h_AgC1_shard_op t i h1 h2
        rw [← hs] at hc hj2 hj
        rw [(h_durable_commit_fields _ _ _ _).2.2.2.1, h_snapshot_writes_domain] at hk
        rw [(h_durable_commit_fields _ _ _ _).2.1]
        have h5 := h_AgO5 s t tid (th.operationKey (TLA.listNth (st.ops t) i)) (fun h => htt h.symm) j hj1 hj2
          (by rw [hj]; exact hread) (by rw [hj]) hact hprep hk
        omega
      · exact hpre

@[veil]
theorem ShardTxnCommit_AgK6 (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        (@AgK6 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq router_inhabited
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
  unveil_named [AgK6, AgK5] (assumptions := [commit_fields, durable_commit_fields, stamp_reads])
  intro _ a hmem
  have hstart : ∀ p u, (st.snapActive p u = true ∨ st.snapCommitted p u = true ∨ st.snapAborted p u = true) →
      ((s = p → ¬tid = u) ∧ st.snapActive p u = true ∨
        ((s = p → ¬tid = u) → st.snapCommitted p u = true) ∨ st.snapAborted p u = true) := by
    intro p u h
    rcases h with h | h | h
    · by_cases hpu : s = p ∧ tid = u
      · exact Or.inr (Or.inl (fun h' => absurd hpu.2 (h' hpu.1)))
      · exact Or.inl ⟨fun h1 h2 => hpu ⟨h1, h2⟩, h⟩
    · exact Or.inr (Or.inl (fun _ => h))
    · exact Or.inr (Or.inr h)
  split_ifs with hnc
  · intro mx hmx _ hact hnp hab _
    intro s1 i h1 h2 hce
    by_cases hnew : s = s1 ∧ i = (st.log s).length + 1
    · obtain ⟨rfl, rfl⟩ := hnew
      rw [if_pos rfl] at hce ⊢
      rw [mdb_nth_append_last] at hce ⊢
      rw [(h_commit_fields _ _ _).2.2.1]
      obtain ⟨r, hr, hrc, hpart, hcase⟩ := h_AgK5 s tid a hmem
      have hnp' := hnp hact
      rcases hcase with ⟨-, hone⟩ | ⟨hall, -⟩
      · refine ⟨r, hr, hrc, fun hp => ?_, fun _ => hone⟩
        rw [hnp'] at hp
        exact absurd hp (by decide)
      · have := (hall s hpart).2
        rw [hnp'] at this
        exact absurd this (by decide)
    · have hold : ∃ (h2' : i ≤ ((st.log s1).length : ℤ)),
          TLA.listNth (if s = s1 then st.log s ++ [th.makeCommit (th.snapshotWrites (st.snapValues s tid)) (mx + 1) tid]
            else st.log s1) i = TLA.listNth (st.log s1) i := by
        split_ifs at h2 ⊢ with hs
        · subst hs
          have hi : i ≤ ((st.log s).length : ℤ) := by
            have : i ≤ ((st.log s).length : ℤ) + 1 := by simpa using h2
            by_contra hc
            exact hnew ⟨rfl, by omega⟩
          exact ⟨hi, mdb_nth_append_lt _ _ _ h1 hi⟩
        · exact ⟨h2, rfl⟩
      obtain ⟨h2', he⟩ := hold
      rw [he] at hce ⊢
      obtain ⟨r, hr, hrc, hP, hN⟩ := h_AgK6 s1 i h1 h2' hce
      refine ⟨r, hr, hrc, fun hp => ?_, hN⟩
      obtain ⟨hall, htwo⟩ := hP hp
      exact ⟨fun p hpp => ⟨hstart p _ (hall p hpp).1, (hall p hpp).2⟩, htwo⟩
  · intro _ hact hprep hab hpts _
    intro s1 i h1 h2 hce
    by_cases hnew : s = s1 ∧ i = (st.log s).length + 1
    · obtain ⟨rfl, rfl⟩ := hnew
      rw [if_pos rfl] at hce ⊢
      rw [mdb_nth_append_last] at hce ⊢
      rw [(h_durable_commit_fields _ _ _ _).2.2.1, (h_durable_commit_fields _ _ _ _).2.1]
      obtain ⟨r, hr, hrc, hpart, hcase⟩ := h_AgK5 s tid a hmem
      rcases hcase with ⟨ha, -⟩ | ⟨hall, m, htwo, ha, hm0⟩
      · exact absurd ha hnc
      · have hsv : th.stampValue a = m := by
          split_ifs at ha with hts
          · exact absurd ha hnc
          · rw [ha, h_stamp_reads]
        refine ⟨r, hr, hrc, fun _ => ⟨fun p hp => ⟨hstart p tid (hall p hp).1, (hall p hp).2⟩, ?_⟩,
          fun hnp' => ?_⟩
        · rw [hsv]
          exact htwo
        · rw [hprep] at hnp'
          exact absurd hnp' (by decide)
    · have hold : ∃ (h2' : i ≤ ((st.log s1).length : ℤ)),
          TLA.listNth (if s = s1 then st.log s ++ [th.makeDurableCommit (th.snapshotWrites (st.snapValues s tid))
            (th.stampValue a) tid (th.stampValue a)] else st.log s1) i = TLA.listNth (st.log s1) i := by
        split_ifs at h2 ⊢ with hs
        · subst hs
          have hi : i ≤ ((st.log s).length : ℤ) := by
            have : i ≤ ((st.log s).length : ℤ) + 1 := by simpa using h2
            by_contra hc
            exact hnew ⟨rfl, by omega⟩
          exact ⟨hi, mdb_nth_append_lt _ _ _ h1 hi⟩
        · exact ⟨h2, rfl⟩
      obtain ⟨h2', he⟩ := hold
      rw [he] at hce ⊢
      obtain ⟨r, hr, hrc, hP, hN⟩ := h_AgK6 s1 i h1 h2' hce
      refine ⟨r, hr, hrc, fun hp => ?_, hN⟩
      obtain ⟨hall, htwo⟩ := hP hp
      exact ⟨fun p hpp => ⟨hstart p _ (hall p hpp).1, (hall p hpp).2⟩, htwo⟩

@[veil]
theorem RouterTxnOp_AgTypeOK_12 (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        (@AgTypeOK_12 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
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
  unveil_named [AgTypeOK_12] (assumptions := [participants_update_length, participants_update_shard, participants_update_ops, participants_update_last])
  intro hop _ _ _ _ _ r1 t i h1 h2
  split_ifs at h2 ⊢ with hrt
  · obtain ⟨rfl, rfl⟩ := hrt
    rw [h_participants_update_length] at h2
    by_cases hi : i ≤ th.participantsLen (st.rParticipants r tid)
    · rw [h_participants_update_ops _ _ _ _ h1 hi]
      have := h_AgTypeOK_12 r tid i h1 hi
      split_ifs
      · rcases hop with rfl | rfl <;> simpa [MongoDBData.OpSet.insert] using this
      · exact this
    · cases hhas : th.hasParticipant (st.rParticipants r tid) s
      · have h2' : i ≤ th.participantsLen (st.rParticipants r tid) + 1 := by simpa [hhas] using h2
        have hi' : i = th.participantsLen (st.rParticipants r tid) + 1 := by omega
        rw [hi', (h_participants_update_last _ _ _ hhas).2]
        rcases hop with rfl | rfl <;> rfl
      · have h2' : i ≤ th.participantsLen (st.rParticipants r tid) := by simpa [hhas] using h2
        omega
  · exact h_AgTypeOK_12 r1 t i h1 h2

@[veil]
theorem RouterTxnOp_AgR4 (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        (@AgR4 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq router_inhabited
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
  unveil_named [AgR4] (assumptions := [participants_update_length, participants_update_shard, participants_update_ops, participants_update_last])
  intro hop _ _ _ _ _ s1 t hst x hx
  obtain ⟨r', hr', i, hi1, hi2, hish, hiw⟩ := h_AgR4 s1 t hst x hx
  refine ⟨r', hr', i, hi1, ?_⟩
  split_ifs with hrt
  · obtain ⟨rfl, rfl⟩ := hrt
    refine ⟨?_, ?_, ?_⟩
    · rw [h_participants_update_length]
      split_ifs <;> omega
    · rw [h_participants_update_shard _ _ _ _ hi1 hi2]
      exact hish
    · rw [h_participants_update_ops _ _ _ _ hi1 hi2]
      split_ifs
      · rcases hop with rfl | rfl <;> simpa [MongoDBData.OpSet.insert] using hiw
      · exact hiw
  · exact ⟨hi2, hish, hiw⟩

@[veil]
theorem RouterTxnOp_AgR5 (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        (@AgR5 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq router_inhabited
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
  unveil_named [AgR5, AgTypeOK_11, AgTypeOK_2] (assumptions := [participants_length_nonneg, participants_update_length, participants_update_shard, participants_update_ops, participants_update_last, has_participant, request_fields, timestamps_natural])
  have hreq : ∀ (c f : Bool) (ts : ℤ), th.isCoordEntry (th.makeRequest k op s c f ts) = false ∧
      th.reqKey (th.makeRequest k op s c f ts) = k ∧ th.reqOp (th.makeRequest k op s c f ts) = op ∧
      th.reqShard (th.makeRequest k op s c f ts) = s ∧ th.reqReadTs (th.makeRequest k op s c f ts) = ts := by
    intro c f ts
    obtain ⟨⟨h00, h01⟩, h10, h11⟩ := h_request_fields k op s
    cases c <;> cases f
    · exact ⟨(h00 ts).1, (h00 ts).2.1, (h00 ts).2.2.1, (h00 ts).2.2.2.1, (h00 ts).2.2.2.2.2.2⟩
    · exact ⟨(h01 ts).1, (h01 ts).2.1, (h01 ts).2.2.1, (h01 ts).2.2.2.1, (h01 ts).2.2.2.2.2.2⟩
    · exact ⟨(h10 ts).1, (h10 ts).2.1, (h10 ts).2.2.1, (h10 ts).2.2.2.1, (h10 ts).2.2.2.2.2.2⟩
    · exact ⟨(h11 ts).1, (h11 ts).2.1, (h11 ts).2.2.1, (h11 ts).2.2.2.1, (h11 ts).2.2.2.2.2.2⟩
  intro hop _ hnic hrts hcat hempty s1 t hne
  split_ifs at hne ⊢ with hst
  · obtain ⟨rfl, rfl⟩ := hst
    rw [hempty]
    refine ⟨r, hrts, Or.inl ?_⟩
    rw [if_pos ⟨rfl, rfl⟩]
    rw [mdb_nth_append_last' [] _ 1 (by simp)]
    have hic := fun c f ts => (hreq c f ts).1
    have hkey := fun c f ts => (hreq c f ts).2.1
    have hrop := fun c f ts => (hreq c f ts).2.2.1
    have hrsh := fun c f ts => (hreq c f ts).2.2.2.1
    have hrts' := fun c f ts => (hreq c f ts).2.2.2.2
    rw [hic, hkey, hrop, hrsh, hrts']
    refine ⟨rfl, hop, ?_, rfl, ?_, rfl, ?_⟩
    · exact h_timestamps_natural _ (h_AgTypeOK_11 r tid hrts)
    · rw [← h_AgTypeOK_2 r k, hcat]
    · cases hhas : th.hasParticipant (st.rParticipants r tid) s
      · obtain ⟨hsh, hops⟩ := h_participants_update_last _ _ op hhas
        have hnn := h_participants_length_nonneg (st.rParticipants r tid)
        refine ⟨th.participantsLen (st.rParticipants r tid) + 1, by omega, ?_, hsh, ?_⟩
        · rw [h_participants_update_length, hhas]
          simp
        · rw [hops]
          rcases hop with rfl | rfl <;> simp [MongoDBData.OpSet.singleton]
      · obtain ⟨j, hj1, hj2, hjs⟩ := (h_has_participant _ _).mp hhas
        refine ⟨j, hj1, ?_, ?_, ?_⟩
        · rw [h_participants_update_length]
          split_ifs <;> omega
        · rw [h_participants_update_shard _ _ _ _ hj1 hj2, hjs]
        · rw [h_participants_update_ops _ _ _ _ hj1 hj2, if_pos hjs]
          rcases hop with rfl | rfl <;> simp [MongoDBData.OpSet.insert]
  · obtain ⟨r', hr', hok⟩ := h_AgR5 s1 t hne
    refine ⟨r', hr', ?_⟩
    split_ifs with hrt
    · obtain ⟨rfl, rfl⟩ := hrt
      rcases hok with ⟨hic, hop', h0, hsh, hcat', hts, j, hj1, hj2, hjs, hjop⟩ | ⟨hic, hrc, hpart⟩
      · refine Or.inl ⟨hic, hop', h0, hsh, hcat', hts, j, hj1, ?_, ?_, ?_⟩
        · rw [h_participants_update_length]
          split_ifs <;> omega
        · rw [h_participants_update_shard _ _ _ _ hj1 hj2]
          exact hjs
        · rw [h_participants_update_ops _ _ _ _ hj1 hj2]
          split_ifs
          · rcases hop with rfl | rfl <;> rcases hjop with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              simp [MongoDBData.OpSet.insert, h1, h2]
          · exact hjop
      · rw [hnic] at hrc
        exact absurd hrc (by decide)
    · exact hok

@[veil]
theorem ShardTxnCoordinatorDecideCommit_AgK5 (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
    [ShardTxnCoordinatorDecideCommit_dec_0 :
      veil_delta%
        @MongoDB.ShardTxnCoordinatorDecideCommit._veil_dec_type_0 shard txid key router operation (List operation)
          commitStamp (List txid) versionValue participantSeq (List shard) request (List request) logEntry
          (List logEntry) writeMap snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB.proof_inst.timestamps) χ_rep]
    [ShardTxnCoordinatorDecideCommit_dec_1 :
      veil_delta%
        @MongoDB.ShardTxnCoordinatorDecideCommit._veil_dec_type_1 shard txid key router operation (List operation)
          commitStamp (List txid) versionValue participantSeq (List shard) request (List request) logEntry
          (List logEntry) writeMap snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB.proof_inst.timestamps) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCoordinatorDecideCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
          router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq
          operation_inhabited (List operation) (@_root_.MongoDB.proof_inst.opSeq_dec_eq operation operation_dec_eq)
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
          χ_rep_lawful σ_sub ρ_sub ShardTxnCoordinatorDecideCommit_dec_0 ShardTxnCoordinatorDecideCommit_dec_1 s tid _k)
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
        (@AgK5 ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq router_inhabited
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
  unveil_named [AgK5, AgK1_votes, AgK1_self, AgK2_router, AgK4_started, AgK4_prepared, AgK4_ts, AgTypeOK_15, AgS1_txn, AgR3, AgR1] (assumptions := [has_shard, has_participant, participant_shards_length, participant_shards_entry])
  intro hst hself hvotes commitTs hmax s1 t c hc
  by_cases hcond : t = tid ∧ th.hasShard (st.coordParticipants s tid) s1 = true
  · rw [if_pos hcond] at hc
    rcases Finset.mem_insert.mp hc with hceq | hcold
    · obtain ⟨ht, hsh1⟩ := hcond
      rw [ht]
      have hcomm : st.coordCommitting s tid = true := by
        by_contra hnc
        have hnc' : st.coordCommitting s tid = false := by simpa using hnc
        have hcp := h_AgK1_self s tid hnc' hself
        have hss : th.hasShard (st.coordParticipants s tid) s = true := by
          rw [hcp, h_has_shard]
          exact ⟨1, le_refl _, by simp, mdb_nth_append_last' [] s 1 (by simp)⟩
        obtain ⟨ts, hts⟩ := (hvotes s).mpr hss
        exact h_AgK1_votes s tid hnc' s ts hts
      obtain ⟨r, hr, hrc, hcp⟩ := h_AgK2_router s tid hcomm
      have hpart_iff : ∀ x, th.hasShard (st.coordParticipants s tid) x = true ↔
          th.hasParticipant (st.rParticipants r tid) x = true := by
        intro x
        rw [hcp, h_has_shard, h_has_participant, h_participant_shards_length]
        constructor
        · rintro ⟨i, h1, h2, h3⟩
          exact ⟨i, h1, h2, by rw [← h_participant_shards_entry _ i h1 h2]; exact h3⟩
        · rintro ⟨i, h1, h2, h3⟩
          exact ⟨i, h1, h2, by rw [h_participant_shards_entry _ i h1 h2]; exact h3⟩
      have hvote_of_part : ∀ p, th.hasParticipant (st.rParticipants r tid) p = true →
          ∃ ts, ts ∈ st.coordVotes s tid p := fun p hp => (hvotes p).mpr ((hpart_iff p).mpr hp)
      have hpart_of_vote : ∀ p ts, ts ∈ st.coordVotes s tid p →
          th.hasParticipant (st.rParticipants r tid) p = true :=
        fun p ts h => (hpart_iff p).mp ((hvotes p).mp ⟨ts, h⟩)
      refine ⟨r, hr, hrc, (hpart_iff s1).mp hsh1, Or.inr ⟨?_, commitTs, ?_, hceq, ?_⟩⟩
      · intro p hp
        obtain ⟨ts, hts⟩ := hvote_of_part p hp
        exact ⟨h_AgK4_started s tid p ts hts, h_AgK4_prepared s tid p ts hts⟩
      · rcases hmax with ⟨⟨p, hp⟩, hle⟩ | ⟨hunb, heq⟩
        · left
          refine ⟨⟨p, hpart_of_vote p _ hp, (h_AgK4_ts s tid p _ hp).symm⟩, fun a ha => ?_⟩
          obtain ⟨ts, hts⟩ := hvote_of_part a ha
          rw [← h_AgK4_ts s tid a ts hts]
          exact hle ts a hts
        · right
          refine ⟨fun x hx => ?_, heq⟩
          obtain ⟨ts, hts⟩ := hvote_of_part x hx
          obtain ⟨x2, ⟨y, hy⟩, hlt⟩ := hunb ts x hts
          refine ⟨y, hpart_of_vote y _ hy, ?_⟩
          rw [← h_AgK4_ts s tid x ts hts, ← h_AgK4_ts s tid y x2 hy]
          exact hlt
      · rcases hmax with ⟨⟨p, hp⟩, -⟩ | ⟨hunb, -⟩
        · exact h_AgTypeOK_15 s tid p commitTs hp
        · exfalso
          have hsa := h_AgS1_txn s tid hst
          obtain ⟨r', hr', hps, -⟩ := h_AgR3 s tid (Or.inl hsa)
          have er := h_AgR1 tid r' r hr' hr
          rw [er] at hps
          obtain ⟨ts0, hts0⟩ := hvote_of_part s hps
          obtain ⟨m, ⟨pm, hpm⟩, hmmax⟩ := mdb_finite_max
            ((List.range (th.participantsLen (st.rParticipants r tid)).toNat).map
              (fun (n : ℕ) => st.snapPrepareTs (th.participantShard (st.rParticipants r tid) ((n : ℤ) + 1)) tid))
            (fun v => ∃ p, v ∈ st.coordVotes s tid p)
            (by
              rintro v ⟨p, hv⟩
              obtain ⟨i, hi1, hi2, hip⟩ := (h_has_participant _ _).mp (hpart_of_vote p v hv)
              apply List.mem_map.mpr
              refine ⟨(i - 1).toNat, ?_, ?_⟩
              · rw [List.mem_range]
                omega
              · have e : (((i - 1).toNat : ℕ) : ℤ) + 1 = i := by omega
                beta_reduce
                rw [e, hip, h_AgK4_ts s tid p v hv])
            ⟨ts0, s, hts0⟩
          obtain ⟨x2, ⟨y, hy⟩, hlt⟩ := hunb m pm hpm
          have := hmmax x2 ⟨y, hy⟩
          omega
    · exact h_AgK5 s1 t c hcold
  · rw [if_neg hcond] at hc
    exact h_AgK5 s1 t c hc
end InVeilProofs

#shrink_vc_premises "results/ablation/given-invariant/proofs/mongodb-distributed-transactions-given/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end MongoDB
