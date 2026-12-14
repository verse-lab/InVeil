import results.«TLAPS-Bench».proofs.«mongodb-distributed-transactions-chain».Original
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

veil module MongoDB_v1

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

-- Ghost history (chain step AddHistory).
-- owner/rt: the router and read timestamp of a started transaction.
function owner : txid → router
function rt : txid → Int
-- ct: commit timestamp (2PC: decided; otherwise the last local commit timestamp).
function ct : txid → Int
relation decided : txid → Bool
-- ver K R: the committed version of K at timestamp R (mirrors logReadPrefix of catalog K's log).
function ver : key → Int → versionValue
-- cw K T: T has a committed write of K.
relation cw : key → txid → Bool
-- clist: the transactions with nonempty ops, in first-commit order.
individual clist : txnOrder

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

  owner T := *
  rt T := (0 : Int)
  ct T := (0 : Int)
  decided T := false
  ver K R := noVersion
  cw K T := false
  clist := TSeq.empty
}

action RouterTxnStart (r : router) (tid : txid) {
  let picked : { ts : Int // FinSet.mem ts allowedTimestamps } :| True
  let readTs := picked.val
  require ∀ other, rTxnReadTs other tid = noCommitStamp

  rTxnReadTs r tid := if timestamped readTs = noValueTs then noCommitStamp else timestamped readTs
  owner tid := if timestamped readTs = noValueTs then owner tid else r
  rt tid := if timestamped readTs = noValueTs then rt tid else readTs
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
  ct tid := commitTs
  decided tid := true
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
    ver K R := if snapshotHasWrite (snapValues s tid) K ∧ commitTs ≤ R then txnVersion tid else ver K R
    ct tid := commitTs
  else
    let commitTs : Int := stampValue c

    require commitTs > stableTs s
    require snapActive s tid
    require snapActive s tid ∧ snapPrepared s tid
    require ¬ snapAborted s tid
    require commitTs ≥ snapPrepareTs s tid
    log s := TSeq.append (log s) (makeDurableCommit commitData commitTs tid commitTs)
    ver K R := if snapshotHasWrite (snapValues s tid) K ∧ commitTs ≤ R then txnVersion tid else ver K R
  cw K T := if T = tid ∧ snapshotHasWrite (snapValues s tid) K then true else cw K T
  clist := if ops tid = TSeq.empty ∧ shardOps s tid ≠ TSeq.empty then TSeq.append clist tid else clist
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

-- lemma module LogRead
section
theorem logread_append_gen {α V : Type} (nth : List α → Int → α) (LRP : List α → Int → Int → V)
    (A B : α → Prop) (T : α → Int) (val : α → V) (zero : V)
    (hap : ∀ (s : List α) (x : α) (i : Int), 1 ≤ i → i ≤ (s.length : Int) → nth (s ++ [x]) i = nth s i)
    (hz : ∀ l ts, LRP l ts 0 = zero)
    (hhit : ∀ (l : List α) (ts i : Int), 1 ≤ i → i ≤ (l.length : Int) → ¬ A (nth l i) → B (nth l i) →
      T (nth l i) ≤ ts → LRP l ts i = val (nth l i))
    (hmiss : ∀ (l : List α) (ts i : Int), 1 ≤ i → i ≤ (l.length : Int) →
      (¬ A (nth l i) → B (nth l i) → ts < T (nth l i)) → LRP l ts i = LRP l ts (i - 1))
    (l : List α) (e : α) (r : Int) :
    LRP (l ++ [e]) r (l.length : Int) = LRP l r (l.length : Int) := by
  have key : ∀ n : Nat, (n : Int) ≤ (l.length : Int) → LRP (l ++ [e]) r (n : Int) = LRP l r (n : Int) := by
    intro n
    induction n with
    | zero => intro _; simp [hz]
    | succ n ih =>
      intro h
      have h1 : (1 : Int) ≤ ((n + 1 : Nat) : Int) := by omega
      have h3 : ((n + 1 : Nat) : Int) ≤ ((l ++ [e]).length : Int) := by simp; omega
      have hn : nth (l ++ [e]) ((n + 1 : Nat) : Int) = nth l ((n + 1 : Nat) : Int) := hap l e _ h1 h
      have ih' := ih (by omega)
      have hsub : (((n + 1 : Nat) : Int) - 1) = (n : Int) := by omega
      by_cases hc : ¬ A (nth l ((n + 1 : Nat) : Int)) ∧ B (nth l ((n + 1 : Nat) : Int)) ∧
          T (nth l ((n + 1 : Nat) : Int)) ≤ r
      · rw [hhit (l ++ [e]) r _ h1 h3 (by rw [hn]; exact hc.1) (by rw [hn]; exact hc.2.1)
          (by rw [hn]; exact hc.2.2), hn, hhit l r _ h1 h hc.1 hc.2.1 hc.2.2]
      · have hm : (¬ A (nth l ((n + 1 : Nat) : Int)) → B (nth l ((n + 1 : Nat) : Int)) →
            r < T (nth l ((n + 1 : Nat) : Int))) := by
          intro a b
          by_contra hlt
          exact hc ⟨a, b, by omega⟩
        rw [hmiss (l ++ [e]) r _ h1 h3 (by rw [hn]; exact hm), hmiss l r _ h1 h hm, hsub, ih']
  have := key l.length (le_refl _)
  exact this
end

-- lemma module CandMax
section
theorem cand_max_list_aux (S : Int → Prop) : ∀ (L : List Int), (∃ x, x ∈ L ∧ S x) →
    ∃ M, S M ∧ M ∈ L ∧ ∀ x, x ∈ L → S x → x ≤ M := by
  classical
  intro L
  induction L with
  | nil => intro ⟨x, hx, _⟩; simp at hx
  | cons a L ih =>
    intro ⟨x0, hx0, hS0⟩
    by_cases h : ∃ x, x ∈ L ∧ S x
    · obtain ⟨M, hM, hML, hmax⟩ := ih h
      by_cases hc : S a
      · by_cases hle : a ≤ M
        · refine ⟨M, hM, by simp [hML], ?_⟩
          intro x hx hSx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hle
          · exact hmax x hx hSx
        · refine ⟨a, hc, by simp, ?_⟩
          intro x hx hSx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact le_refl _
          · have := hmax x hx hSx; omega
      · refine ⟨M, hM, by simp [hML], ?_⟩
        intro x hx hSx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd hSx hc
        · exact hmax x hx hSx
    · have ha : S a := by
        rcases List.mem_cons.mp hx0 with rfl | hx
        · exact hS0
        · exact absurd ⟨x0, hx, hS0⟩ h
      refine ⟨a, ha, by simp, ?_⟩
      intro x hx hSx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_refl _
      · exact absurd ⟨x, hx, hSx⟩ h

theorem cand_max_gen (S : Int → Prop) (L : List Int) (hF : ∀ x, S x → x ∈ L) (hne : ∃ x, S x) :
    ∃ M, S M ∧ ∀ x, S x → x ≤ M := by
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨M, hM, _, hmax⟩ := cand_max_list_aux S L ⟨x0, hF x0 hx0, hx0⟩
  exact ⟨M, hM, fun x hx => hmax x (hF x hx) hx⟩
end

-- lemma module SIOrder
section
theorem si_listNth_succ {α : Type} [Inhabited α] (l : List α) (n : Nat) (h : n < l.length) :
    TLA.listNth l ((n : Int) + 1) = l[n] := by
  unfold TLA.listNth
  rw [if_pos (by omega)]
  have e : ((n : Int) + 1 - 1).toNat = n := by omega
  rw [e]
  simp [List.getD_eq_getElem?_getD, h]

theorem si_listNth_cons_one {α : Type} [Inhabited α] (a : α) (l : List α) :
    TLA.listNth (a :: l) 1 = a := by
  simp [TLA.listNth]

theorem si_listNth_cons_succ {α : Type} [Inhabited α] (a : α) (l : List α) (p : Int) (hp : 2 ≤ p) :
    TLA.listNth (a :: l) p = TLA.listNth l (p - 1) := by
  unfold TLA.listNth
  rw [if_pos (by omega), if_pos (by omega)]
  have e : (p - 1).toNat = (p - 1 - 1).toNat + 1 := by omega
  rw [e]
  simp [List.getD_eq_getElem?_getD]

theorem si_mem_iff_listNth {α : Type} [Inhabited α] (l : List α) (x : α) :
    x ∈ l ↔ ∃ i : Int, 1 ≤ i ∧ i ≤ (l.length : Int) ∧ TLA.listNth l i = x := by
  constructor
  · intro hx
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.1 hx
    exact ⟨(n : Int) + 1, by omega, by omega, si_listNth_succ l n hn⟩
  · rintro ⟨i, h1, h2, rfl⟩
    obtain ⟨n, rfl⟩ : ∃ n : Nat, i = (n : Int) + 1 := ⟨(i - 1).toNat, by omega⟩
    rw [si_listNth_succ l n (by omega)]
    exact List.getElem_mem _

theorem si_nodup_iff_listNth {α : Type} [Inhabited α] (l : List α) :
    l.Nodup ↔ ∀ i j : Int, 1 ≤ i → i ≤ (l.length : Int) → 1 ≤ j → j ≤ (l.length : Int) →
      TLA.listNth l i = TLA.listNth l j → i = j := by
  rw [List.nodup_iff_injective_get]
  constructor
  · intro hinj i j h1 h2 h3 h4 heq
    obtain ⟨n, rfl⟩ : ∃ n : Nat, i = (n : Int) + 1 := ⟨(i - 1).toNat, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m : Nat, j = (m : Int) + 1 := ⟨(j - 1).toNat, by omega⟩
    rw [si_listNth_succ l n (by omega), si_listNth_succ l m (by omega)] at heq
    have hh := @hinj ⟨n, by omega⟩ ⟨m, by omega⟩ (by simpa using heq)
    simp at hh
    omega
  · intro h a b hab
    have hh := h (((a : Nat) : Int) + 1) (((b : Nat) : Int) + 1) (by omega) (by omega) (by omega) (by omega)
      (by rw [si_listNth_succ l a a.isLt, si_listNth_succ l b b.isLt]; simpa using hab)
    ext
    omega

theorem si_sorted_mono {α : Type} [Inhabited α] (f : α → Int) (l : List α)
    (hs : l.Pairwise (fun a b => f a ≤ f b)) (i j : Int) (h1 : 1 ≤ i) (h2 : i ≤ j)
    (h3 : j ≤ (l.length : Int)) :
    f (TLA.listNth l i) ≤ f (TLA.listNth l j) := by
  rcases eq_or_lt_of_le h2 with h | h
  · subst h; exact le_refl _
  obtain ⟨n, rfl⟩ : ∃ n : Nat, i = (n : Int) + 1 := ⟨(i - 1).toNat, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m : Nat, j = (m : Int) + 1 := ⟨(j - 1).toNat, by omega⟩
  rw [si_listNth_succ l n (by omega), si_listNth_succ l m (by omega)]
  exact List.pairwise_iff_getElem.1 hs n m (by omega) (by omega) (by omega)

theorem si_cut_exists {α : Type} [Inhabited α] (f : α → Int) (R : Int) :
    ∀ (l : List α), l.Pairwise (fun a b => f a ≤ f b) →
    ∃ c : Int, 0 ≤ c ∧ c ≤ (l.length : Int) ∧
      (∀ p : Int, 1 ≤ p → p ≤ c → f (TLA.listNth l p) ≤ R) ∧
      (∀ p : Int, c < p → p ≤ (l.length : Int) → R < f (TLA.listNth l p))
  | [], _ => ⟨0, le_refl _, by simp, fun p h1 h2 => by omega, fun p h1 h2 => by simp at h2; omega⟩
  | a :: l, hs => by
    rw [List.pairwise_cons] at hs
    obtain ⟨c, hc0, hcl, hle, hgt⟩ := si_cut_exists f R l hs.2
    by_cases ha : f a ≤ R
    · refine ⟨c + 1, by omega, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · intro p h1 h2
        rcases eq_or_lt_of_le h1 with h | h
        · subst h; rw [si_listNth_cons_one]; exact ha
        · rw [si_listNth_cons_succ a l p (by omega)]; exact hle _ (by omega) (by omega)
      · intro p h1 h2
        simp only [List.length_cons] at h2
        rw [si_listNth_cons_succ a l p (by omega)]; exact hgt _ (by omega) (by omega)
    · refine ⟨0, le_refl _, by simp only [List.length_cons]; omega, fun p h1 h2 => by omega, ?_⟩
      intro p h1 h2
      simp only [List.length_cons] at h2
      rcases eq_or_lt_of_le (show (1 : Int) ≤ p by omega) with h | h
      · subst h; rw [si_listNth_cons_one]; omega
      · rw [si_listNth_cons_succ a l p (by omega)]
        have hm : TLA.listNth l (p - 1) ∈ l :=
          (si_mem_iff_listNth l _).2 ⟨p - 1, by omega, by omega, rfl⟩
        have hh := hs.1 _ hm
        omega

theorem si_sort_exists {α : Type} (L : List α) (f : α → Int) :
    ∃ s : List α, s.Perm L ∧ s.Pairwise (fun a b => f a ≤ f b) := by
  refine ⟨L.mergeSort (fun a b => decide (f a ≤ f b)), List.mergeSort_perm _ _, ?_⟩
  have h := List.pairwise_mergeSort (le := fun a b => decide (f a ≤ f b))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) L
  simpa only [decide_eq_true_eq] using h

theorem si_int_max (P : Int → Prop) (hi x0 : Int) (h0 : P x0) (hle : x0 ≤ hi) :
    ∃ x, P x ∧ x ≤ hi ∧ ∀ y, P y → y ≤ hi → y ≤ x := by
  classical
  have hex : ∃ n : Nat, P (hi - n) :=
    ⟨(hi - x0).toNat, by rw [Int.toNat_of_nonneg (by omega)]; simpa using h0⟩
  refine ⟨hi - Nat.find hex, Nat.find_spec hex, by omega, ?_⟩
  intro y hy hyle
  have hh := Nat.find_min' hex (m := (hi - y).toNat)
    (by rw [Int.toNat_of_nonneg (by omega)]; simpa using hy)
  omega
end

-- lemma module SIOrder2
section
theorem si_main {α op K V KD : Type} [Inhabited α] [Inhabited op]
    (clist : List α) (ops : α → List op) (kind : op → KD) (key : op → K) (val : op → V)
    (rt ct : α → Int) (ver : K → Int → V) (cw : K → α → Bool) (noVersion : V)
    (txnVersion : α → V) (w r : KD)
    (h_no_conflict : ∀ (T1 T2 : α) (K' : K), ¬T1 = T2 → cw K' T1 = true → cw K' T2 = true →
      ct T1 ≤ rt T2 ∨ ct T2 ≤ rt T1)
    (h_ver_writer : ∀ (K' : K) (R : Int),
      (ver K' R = noVersion ∧ ∀ (T : α), cw K' T = true → R < ct T) ∨
      ∃ T, cw K' T = true ∧ ct T ≤ R ∧ ver K' R = txnVersion T ∧
        ∀ (T2 : α), cw K' T2 = true → ct T2 ≤ R → ct T2 ≤ ct T)
    (h_clist_ops : ∀ (T : α), ¬ops T = [] ↔
      ∃ I, 1 ≤ I ∧ I ≤ (clist.length : Int) ∧ TLA.listNth clist I = T)
    (h_clist_nodup : ∀ (I J : Int), 1 ≤ I → I ≤ (clist.length : Int) → 1 ≤ J →
      J ≤ (clist.length : Int) → TLA.listNth clist I = TLA.listNth clist J → I = J)
    (h_rt_lt_ct : ∀ (T : α), ¬ops T = [] → rt T < ct T)
    (h_ops_write_value : ∀ (T : α) (I : Int), 1 ≤ I → I ≤ ((ops T).length : Int) →
      kind (TLA.listNth (ops T) I) = w → val (TLA.listNth (ops T) I) = txnVersion T)
    (h_cw_ops : ∀ (K' : K) (T : α), cw K' T = true ↔
      ∃ i, 1 ≤ i ∧ i ≤ ((ops T).length : Int) ∧ kind (TLA.listNth (ops T) i) = w ∧
        key (TLA.listNth (ops T) i) = K')
    (h_ops_read_local : ∀ (T : α) (I I2 : Int), 1 ≤ I2 → I2 < I → I ≤ ((ops T).length : Int) →
      kind (TLA.listNth (ops T) I) = r → kind (TLA.listNth (ops T) I2) = w →
      key (TLA.listNth (ops T) I2) = key (TLA.listNth (ops T) I) →
      val (TLA.listNth (ops T) I) = txnVersion T)
    (h_ops_read_ver : ∀ (T : α) (I : Int), 1 ≤ I → I ≤ ((ops T).length : Int) →
      kind (TLA.listNth (ops T) I) = r →
      (∀ (I2 : Int), 1 ≤ I2 → I2 < I → kind (TLA.listNth (ops T) I2) = w →
        ¬key (TLA.listNth (ops T) I2) = key (TLA.listNth (ops T) I)) →
      val (TLA.listNth (ops T) I) = ver (key (TLA.listNth (ops T) I)) (rt T)) :
    ∃ s : List α,
    (∀ (i j : Int), 1 ≤ i → i ≤ (s.length : Int) → 1 ≤ j → j ≤ (s.length : Int) →
      TLA.listNth s i = TLA.listNth s j → i = j) ∧
    (∀ (t : α), ¬ops t = [] ↔ ∃ i, 1 ≤ i ∧ i ≤ (s.length : Int) ∧ TLA.listNth s i = t) ∧
    ∀ (j : Int), 1 ≤ j → j ≤ (s.length : Int) →
      ∃ cut, 0 ≤ cut ∧ cut ≤ j - 1 ∧
        (∀ (i : Int), 1 ≤ i → i ≤ ((ops (TLA.listNth s j)).length : Int) →
          kind (TLA.listNth (ops (TLA.listNth s j)) i) = r →
          (∃ j_1, 1 ≤ j_1 ∧ j_1 ≤ ((ops (TLA.listNth s j)).length : Int) ∧
              (j_1 ≤ i - 1 ∧
                (kind (TLA.listNth (ops (TLA.listNth s j)) j_1) = w ∧
                  key (TLA.listNth (ops (TLA.listNth s j)) j_1) =
                    key (TLA.listNth (ops (TLA.listNth s j)) i)) ∧
                ∀ (j_2 : Int), 1 ≤ j_2 → j_2 ≤ ((ops (TLA.listNth s j)).length : Int) →
                  j_2 ≤ i - 1 → kind (TLA.listNth (ops (TLA.listNth s j)) j_2) = w →
                  key (TLA.listNth (ops (TLA.listNth s j)) j_2) =
                    key (TLA.listNth (ops (TLA.listNth s j)) i) → j_2 ≤ j_1) ∧
              val (TLA.listNth (ops (TLA.listNth s j)) i) =
                val (TLA.listNth (ops (TLA.listNth s j)) j_1)) ∨
          (∀ (x : Int), 1 ≤ x → x ≤ ((ops (TLA.listNth s j)).length : Int) → x < i →
            kind (TLA.listNth (ops (TLA.listNth s j)) x) = w →
            ¬key (TLA.listNth (ops (TLA.listNth s j)) x) =
              key (TLA.listNth (ops (TLA.listNth s j)) i)) ∧
          ((∀ (x : Int), 1 ≤ x → x ≤ cut → ∀ (x_1 : Int), 1 ≤ x_1 →
              x_1 ≤ ((ops (TLA.listNth s x)).length : Int) →
              kind (TLA.listNth (ops (TLA.listNth s x)) x_1) = w →
              ¬key (TLA.listNth (ops (TLA.listNth s x)) x_1) =
                key (TLA.listNth (ops (TLA.listNth s j)) i)) ∧
              val (TLA.listNth (ops (TLA.listNth s j)) i) = noVersion ∨
            ∃ j_1, 1 ≤ j_1 ∧ j_1 ≤ cut ∧
              (∀ (other : Int), 1 ≤ other → other ≤ cut → ∀ (x : Int), 1 ≤ x →
                x ≤ ((ops (TLA.listNth s other)).length : Int) →
                kind (TLA.listNth (ops (TLA.listNth s other)) x) = w →
                key (TLA.listNth (ops (TLA.listNth s other)) x) =
                  key (TLA.listNth (ops (TLA.listNth s j)) i) → other ≤ j_1) ∧
              ∃ i_1, 1 ≤ i_1 ∧ i_1 ≤ ((ops (TLA.listNth s j_1)).length : Int) ∧
                (i_1 ≤ ((ops (TLA.listNth s j_1)).length : Int) ∧
                  (kind (TLA.listNth (ops (TLA.listNth s j_1)) i_1) = w ∧
                    key (TLA.listNth (ops (TLA.listNth s j_1)) i_1) =
                      key (TLA.listNth (ops (TLA.listNth s j)) i)) ∧
                  ∀ (j_2 : Int), 1 ≤ j_2 → j_2 ≤ ((ops (TLA.listNth s j_1)).length : Int) →
                    kind (TLA.listNth (ops (TLA.listNth s j_1)) j_2) = w →
                    key (TLA.listNth (ops (TLA.listNth s j_1)) j_2) =
                      key (TLA.listNth (ops (TLA.listNth s j)) i) → j_2 ≤ i_1) ∧
                val (TLA.listNth (ops (TLA.listNth s j)) i) =
                  val (TLA.listNth (ops (TLA.listNth s j_1)) i_1))) ∧
        ∀ (earlier : Int), cut + 1 ≤ earlier → earlier ≤ j - 1 →
          ∀ (k : K) (x : Int), 1 ≤ x → x ≤ ((ops (TLA.listNth s earlier)).length : Int) →
            kind (TLA.listNth (ops (TLA.listNth s earlier)) x) = w →
            key (TLA.listNth (ops (TLA.listNth s earlier)) x) = k →
            ∀ (x : Int), 1 ≤ x → x ≤ ((ops (TLA.listNth s j)).length : Int) →
              kind (TLA.listNth (ops (TLA.listNth s j)) x) = w →
              ¬key (TLA.listNth (ops (TLA.listNth s j)) x) = k := by
  classical
  obtain ⟨s, hperm, hsort⟩ := si_sort_exists clist ct
  have hnd_c : clist.Nodup := (si_nodup_iff_listNth clist).2 h_clist_nodup
  have hnd_s : s.Nodup := hperm.nodup_iff.2 hnd_c
  have hnd : ∀ i j : Int, 1 ≤ i → i ≤ (s.length : Int) → 1 ≤ j → j ≤ (s.length : Int) →
      TLA.listNth s i = TLA.listNth s j → i = j := (si_nodup_iff_listNth s).1 hnd_s
  have hmem : ∀ t : α, ¬ops t = [] ↔
      ∃ i : Int, 1 ≤ i ∧ i ≤ (s.length : Int) ∧ TLA.listNth s i = t := fun t =>
    (h_clist_ops t).trans ((si_mem_iff_listNth clist t).symm.trans
      (hperm.mem_iff.symm.trans (si_mem_iff_listNth s t)))
  have hne : ∀ p : Int, 1 ≤ p → p ≤ (s.length : Int) → ¬ops (TLA.listNth s p) = [] :=
    fun p h1 h2 => (hmem _).2 ⟨p, h1, h2, rfl⟩
  have hcw_ne : ∀ (K' : K) (T : α), cw K' T = true → ¬ops T = [] := by
    intro K' T h hT
    obtain ⟨i, h1, h2, -⟩ := (h_cw_ops K' T).1 h
    rw [hT] at h2
    simp at h2
    omega
  have hlt : ∀ a b : Int, 1 ≤ a → a ≤ (s.length : Int) → 1 ≤ b → b ≤ (s.length : Int) →
      ct (TLA.listNth s a) < ct (TLA.listNth s b) → a < b := by
    intro a b h1 h2 h3 h4 h
    by_contra hc
    have hh := si_sorted_mono ct s hsort b a h3 (by omega) h2
    omega
  refine ⟨s, hnd, hmem, ?_⟩
  intro j hj1 hj2
  obtain ⟨c, hc0, hcl, hcle, hcgt⟩ := si_cut_exists ct (rt (TLA.listNth s j)) s hsort
  have hTne := hne j hj1 hj2
  have hTrt := h_rt_lt_ct _ hTne
  have hcj : c ≤ j - 1 := by
    by_contra hc
    have hh := hcle j hj1 (by omega)
    omega
  refine ⟨c, hc0, hcj, ?_, ?_⟩
  · intro i hi1 hi2 hiread
    by_cases hloc : ∃ x, 1 ≤ x ∧ x ≤ ((ops (TLA.listNth s j)).length : Int) ∧ x < i ∧
        kind (TLA.listNth (ops (TLA.listNth s j)) x) = w ∧
        key (TLA.listNth (ops (TLA.listNth s j)) x) = key (TLA.listNth (ops (TLA.listNth s j)) i)
    · left
      obtain ⟨x0, hx01, hx02, hx03, hx04, hx05⟩ := hloc
      obtain ⟨x, ⟨hx1, hx2, hxw, hxk⟩, hxle, hxmax⟩ := si_int_max
        (fun x => 1 ≤ x ∧ x ≤ ((ops (TLA.listNth s j)).length : Int) ∧
          kind (TLA.listNth (ops (TLA.listNth s j)) x) = w ∧
          key (TLA.listNth (ops (TLA.listNth s j)) x) = key (TLA.listNth (ops (TLA.listNth s j)) i))
        (i - 1) x0 ⟨hx01, hx02, hx04, hx05⟩ (by omega)
      refine ⟨x, hx1, hx2, ⟨hxle, ⟨hxw, hxk⟩, ?_⟩, ?_⟩
      · intro y hy1 hy2 hy3 hyw hyk
        exact hxmax y ⟨hy1, hy2, hyw, hyk⟩ hy3
      · rw [h_ops_read_local _ i x hx1 (by omega) hi2 hiread hxw hxk,
          h_ops_write_value _ x hx1 hx2 hxw]
    · right
      have hnoloc : ∀ x : Int, 1 ≤ x → x ≤ ((ops (TLA.listNth s j)).length : Int) → x < i →
          kind (TLA.listNth (ops (TLA.listNth s j)) x) = w →
          ¬key (TLA.listNth (ops (TLA.listNth s j)) x) =
            key (TLA.listNth (ops (TLA.listNth s j)) i) :=
        fun x h1 h2 h3 h4 h5 => hloc ⟨x, h1, h2, h3, h4, h5⟩
      refine ⟨hnoloc, ?_⟩
      have hv := h_ops_read_ver _ i hi1 hi2 hiread
        (fun I2 h1 h2 h3 => hnoloc I2 h1 (by omega) h2 h3)
      rcases h_ver_writer (key (TLA.listNth (ops (TLA.listNth s j)) i)) (rt (TLA.listNth s j)) with
        ⟨hnv, hall⟩ | ⟨Ts, hTsw, hTsle, hTsv, hTsmax⟩
      · left
        refine ⟨?_, by rw [hv, hnv]⟩
        intro x hx1 hx2 x1 h1 h2 h3 h4
        have hcwx : cw (key (TLA.listNth (ops (TLA.listNth s j)) i)) (TLA.listNth s x) = true :=
          (h_cw_ops _ _).2 ⟨x1, h1, h2, h3, h4⟩
        have hh1 := hall _ hcwx
        have hh2 := hcle x hx1 hx2
        omega
      · right
        obtain ⟨p, hp1, hp2, hpT⟩ := (hmem Ts).1 (hcw_ne _ _ hTsw)
        have hpc : p ≤ c := by
          by_contra hc
          have hh := hcgt p (by omega) hp2
          rw [hpT] at hh
          omega
        refine ⟨p, hp1, hpc, ?_, ?_⟩
        · intro o ho1 ho2 x hx1 hx2 hxw hxk
          have hcwo : cw (key (TLA.listNth (ops (TLA.listNth s j)) i)) (TLA.listNth s o) = true :=
            (h_cw_ops _ _).2 ⟨x, hx1, hx2, hxw, hxk⟩
          by_cases heq : TLA.listNth s o = Ts
          · have hh := hnd o p ho1 (by omega) hp1 hp2 (by rw [heq, hpT])
            omega
          · have hole := hcle o ho1 ho2
            have hmx := hTsmax _ hcwo hole
            have hrt1 := h_rt_lt_ct _ (hcw_ne _ _ hcwo)
            have hrt2 := h_rt_lt_ct _ (hcw_ne _ _ hTsw)
            have hstrict : ct (TLA.listNth s o) < ct (TLA.listNth s p) := by
              rw [hpT]
              rcases h_no_conflict _ _ _ heq hcwo hTsw with h | h <;> omega
            have hh := hlt o p ho1 (by omega) hp1 hp2 hstrict
            omega
        · obtain ⟨y0, hy01, hy02, hy0w, hy0k⟩ := (h_cw_ops _ _).1 hTsw
          rw [hpT]
          obtain ⟨y, ⟨hy1, hy2, hyw, hyk⟩, hyle, hymax⟩ := si_int_max
            (fun y => 1 ≤ y ∧ y ≤ ((ops Ts).length : Int) ∧ kind (TLA.listNth (ops Ts) y) = w ∧
              key (TLA.listNth (ops Ts) y) = key (TLA.listNth (ops (TLA.listNth s j)) i))
            ((ops Ts).length : Int) y0 ⟨hy01, hy02, hy0w, hy0k⟩ hy02
          refine ⟨y, hy1, hy2, ⟨hy2, ⟨hyw, hyk⟩, ?_⟩, ?_⟩
          · intro z hz1 hz2 hzw hzk
            exact hymax z ⟨hz1, hz2, hzw, hzk⟩ hz2
          · rw [hv, hTsv, h_ops_write_value _ y hy1 hy2 hyw]
  · intro e he1 he2 k x hx1 hx2 hxw hxk x' hx'1 hx'2 hx'w hx'k
    have hcwe : cw k (TLA.listNth s e) = true := (h_cw_ops _ _).2 ⟨x, hx1, hx2, hxw, hxk⟩
    have hcwT : cw k (TLA.listNth s j) = true := (h_cw_ops _ _).2 ⟨x', hx'1, hx'2, hx'w, hx'k⟩
    have hneq : ¬TLA.listNth s e = TLA.listNth s j := by
      intro h
      have hh := hnd e j (by omega) (by omega) hj1 hj2 h
      omega
    have hgt := hcgt e (by omega) (by omega)
    have hmono := si_sorted_mono ct s hsort e j (by omega) (by omega) hj2
    have hrte := h_rt_lt_ct _ (hcw_ne _ _ hcwe)
    rcases h_no_conflict _ _ _ hneq hcwe hcwT with h | h <;> omega
end

-- lemma module CommitTsList
section
theorem ct_listNth_succ {α : Type} [Inhabited α] (l : List α) (n : Nat) (h : n < l.length) :
    TLA.listNth l ((n : Int) + 1) = l[n] := by
  unfold TLA.listNth
  rw [if_pos (by omega)]
  have e : ((n : Int) + 1 - 1).toNat = n := by omega
  rw [e]
  simp [List.getD_eq_getElem?_getD, h]

theorem ct_ln_append_left {α : Type} [Inhabited α] (a b : List α) (i : Int) (h1 : 1 ≤ i)
    (h2 : i ≤ (a.length : Int)) :
    TLA.listNth (a ++ b) i = TLA.listNth a i := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, i = (n : Int) + 1 := ⟨(i - 1).toNat, by omega⟩
  rw [ct_listNth_succ (a ++ b) n (by simp; omega), ct_listNth_succ a n (by omega)]
  simp [List.getElem_append_left, show n < a.length by omega]

theorem ct_ln_append_right {α : Type} [Inhabited α] (a b : List α) (i : Int) (h1 : (a.length : Int) < i)
    (h2 : i ≤ (a.length : Int) + (b.length : Int)) :
    TLA.listNth (a ++ b) i = TLA.listNth b (i - (a.length : Int)) := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, i = (n : Int) + 1 := ⟨(i - 1).toNat, by omega⟩
  have e : ((n : Int) + 1 - (a.length : Int)) = ((n - a.length : Nat) : Int) + 1 := by omega
  rw [e, ct_listNth_succ (a ++ b) n (by simp; omega), ct_listNth_succ b (n - a.length) (by omega)]
  simp [List.getElem_append_right, show a.length ≤ n by omega]
end

-- lemma module CommitCwAppend
section
theorem cc_append_left {α : Type} [Inhabited α] (A B : List α) (i : Int) (h1 : 1 ≤ i) (h2 : i ≤ (A.length : Int)) :
    TLA.listNth (A ++ B) i = TLA.listNth A i := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, i = (n : Int) + 1 := ⟨(i - 1).toNat, by omega⟩
  rw [si_listNth_succ (A ++ B) n (by simp; omega), si_listNth_succ A n (by omega)]
  exact List.getElem_append_left _

theorem cc_append_right {α : Type} [Inhabited α] (A B : List α) (i : Int) (h1 : (A.length : Int) < i)
    (h2 : i ≤ (A.length : Int) + (B.length : Int)) :
    TLA.listNth (A ++ B) i = TLA.listNth B (i - (A.length : Int)) := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, i = (n : Int) + 1 := ⟨(i - 1).toNat, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m : Nat, n = A.length + m := ⟨n - A.length, by omega⟩
  have e : ((n : Int) + 1 - (A.length : Int)) = (m : Int) + 1 := by omega
  rw [e, si_listNth_succ (A ++ B) n (by simp; omega), si_listNth_succ B m (by omega)]
  simp only [hm]
  rw [List.getElem_append_right (by omega)]
  simp

theorem cc_append_last {α : Type} [Inhabited α] (A : List α) (e : α) :
    TLA.listNth (A ++ [e]) ((A.length : Int) + 1) = e := by
  rw [cc_append_right A [e] _ (by omega) (by simp)]
  have : (A.length : Int) + 1 - (A.length : Int) = 1 := by omega
  rw [this]
  exact si_listNth_cons_one e []

theorem cc_exists_append {α : Type} [Inhabited α] (A B : List α) (P : α → Prop) :
    (∃ i : Int, 1 ≤ i ∧ i ≤ ((A ++ B).length : Int) ∧ P (TLA.listNth (A ++ B) i)) ↔
    (∃ i : Int, 1 ≤ i ∧ i ≤ (A.length : Int) ∧ P (TLA.listNth A i)) ∨
    (∃ i : Int, 1 ≤ i ∧ i ≤ (B.length : Int) ∧ P (TLA.listNth B i)) := by
  constructor
  · rintro ⟨i, h1, h2, h3⟩
    simp only [List.length_append, Nat.cast_add] at h2
    by_cases hi : i ≤ (A.length : Int)
    · left
      rw [cc_append_left A B i h1 hi] at h3
      exact ⟨i, h1, hi, h3⟩
    · right
      rw [cc_append_right A B i (by omega) h2] at h3
      exact ⟨i - (A.length : Int), by omega, by omega, h3⟩
  · rintro (⟨i, h1, h2, h3⟩ | ⟨i, h1, h2, h3⟩)
    · refine ⟨i, h1, ?_, ?_⟩
      · simp only [List.length_append, Nat.cast_add]; omega
      · rw [cc_append_left A B i h1 h2]; exact h3
    · refine ⟨i + (A.length : Int), by omega, ?_, ?_⟩
      · simp only [List.length_append, Nat.cast_add]; omega
      · rw [cc_append_right A B (i + (A.length : Int)) (by omega) (by omega)]
        have : i + (A.length : Int) - (A.length : Int) = i := by omega
        rw [this]; exact h3
end

-- lemma module PrepReadList
section
theorem prl_nth_app_left {α : Type} [Inhabited α] (l : List α) (x : α) (i : Int) (h1 : 1 ≤ i)
    (h2 : i ≤ (l.length : Int)) : listNth (l ++ [x]) i = listNth l i := by
  unfold listNth
  rw [if_pos h1, if_pos h1]
  have hlt : (i - 1).toNat < l.length := by omega
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left hlt]

theorem prl_nth_app_last {α : Type} [Inhabited α] (l : List α) (x : α) :
    listNth (l ++ [x]) ((l.length : Int) + 1) = x := by
  unfold listNth
  rw [if_pos (by omega)]
  have h : ((l.length : Int) + 1 - 1).toNat = l.length := by omega
  rw [h]
  simp [List.getD_eq_getElem?_getD]
end

-- lemma module CommitCwVer
section
theorem cc_ver_step {txid V : Type} (tid : txid) (nv : V) (txv : txid → V) (w : Prop) (C rtt R : Int)
    (cw cw' : txid → Prop) (ct ct' : txid → Int) (v v' : V)
    (hcw' : ∀ T, cw' T ↔ (T = tid ∧ w) ∨ cw T)
    (hct : ∀ T, cw T → ct' T = ct T)
    (hcttid : w → ct' tid = C)
    (hnocw : w → ¬ cw tid)
    (hrt : w → ∀ T, cw T → ct T ≤ rtt)
    (hC : w → rtt < C)
    (hvp : w ∧ C ≤ R → v' = txv tid)
    (hvn : ¬ (w ∧ C ≤ R) → v' = v)
    (hold : (v = nv ∧ ∀ T, cw T → R < ct T) ∨
      ∃ T, cw T ∧ ct T ≤ R ∧ v = txv T ∧ ∀ T2, cw T2 → ct T2 ≤ R → ct T2 ≤ ct T) :
    (v' = nv ∧ ∀ T, cw' T → R < ct' T) ∨
      ∃ T, cw' T ∧ ct' T ≤ R ∧ v' = txv T ∧ ∀ T2, cw' T2 → ct' T2 ≤ R → ct' T2 ≤ ct' T := by
  by_cases hwr : w ∧ C ≤ R
  · have hv' := hvp hwr
    right
    obtain ⟨hw, hCR⟩ := hwr
    refine ⟨tid, (hcw' tid).2 (Or.inl ⟨rfl, hw⟩), by rw [hcttid hw]; exact hCR, hv', ?_⟩
    intro T2 hT2 hle
    rcases (hcw' T2).1 hT2 with ⟨h, _⟩ | hc
    · subst h; exact le_refl _
    · rw [hct T2 hc, hcttid hw]
      have := hrt hw T2 hc
      have := hC hw
      omega
  · have hv' := hvn hwr
    have hRC : w → R < C := by
      intro hw
      by_contra h
      exact hwr ⟨hw, by omega⟩
    rcases hold with ⟨hv, hl⟩ | ⟨T, hT, h1, h2, h3⟩
    · left
      refine ⟨by rw [hv', hv], ?_⟩
      intro T hT'
      rcases (hcw' T).1 hT' with ⟨h, hw⟩ | hc
      · subst h; rw [hcttid hw]; exact hRC hw
      · rw [hct T hc]; exact hl T hc
    · right
      refine ⟨T, (hcw' T).2 (Or.inr hT), by rw [hct T hT]; exact h1, by rw [hv']; exact h2, ?_⟩
      intro T2 hT2 hle
      rcases (hcw' T2).1 hT2 with ⟨h, hw⟩ | hc
      · subst h
        rw [hcttid hw] at hle
        exact absurd ⟨hw, hle⟩ hwr
      · rw [hct T2 hc] at hle ⊢
        rw [hct T hT]
        exact h3 T2 hc hle
end

-- Head invariant for MongoDB_v1 (ghosts owner, rt, ct, decided, ver, cw, clist).
-- Notation in comments: rP T := rParticipants (owner T) T; h S T := TSeq.nth (shardTxnReqs S T) 1;
-- started T := rTxnReadTs (owner T) T ≠ noCommitStamp.

-- ============ A. Router (basic) ============
invariant [rcatalog_eq] ∀ R K, rCatalog R K = catalog K
invariant [owner_ts] ∀ R T, rTxnReadTs R T ≠ noCommitStamp → R = owner T
invariant [rt_stamp] ∀ R T, rTxnReadTs R T ≠ noCommitStamp → rTxnReadTs R T = timestamped (rt T)
invariant [rt_allowed] ∀ R T, rTxnReadTs R T ≠ noCommitStamp → FinSet.mem (rt T) allowedTimestamps
invariant [router_idle] ∀ R T, rTxnReadTs R T = noCommitStamp →
  rParticipants R T = participantsEmpty ∧ rtxn R T = (0 : Int) ∧ ¬ rInCommit R T
invariant [rtxn_len] ∀ R T, participantsLen (rParticipants R T) ≤ rtxn R T

-- ============ B. Shard lifecycle (basic) ============
invariant [txns_active] ∀ S T, shardTxns S T ↔ snapActive S T
invariant [active_not_committed] ∀ S T, snapActive S T → ¬ snapCommitted S T
invariant [committed_not_aborted] ∀ S T, snapCommitted S T → ¬ snapAborted S T
invariant [aborted_flag] ∀ S T, aborted S T → snapAborted S T ∧ ¬ snapActive S T
invariant [prepared_sync] ∀ S T, snapActive S T → (shardPreparedTxns S T ↔ snapPrepared S T)
invariant [prepared_flag] ∀ S T, shardPreparedTxns S T → snapActive S T ∨ snapAborted S T
invariant [snap_prepared_started] ∀ S T, snapPrepared S T → snapActive S T ∨ snapCommitted S T ∨ snapAborted S T
invariant [touched_started] ∀ S T, snapActive S T ∨ snapCommitted S T ∨ snapAborted S T →
  rTxnReadTs (owner T) T ≠ noCommitStamp
invariant [snap_ts_rt] ∀ S T, snapActive S T ∨ snapCommitted S T → snapTs S T = rt T
invariant [snap_ts_allowed] ∀ S T, snapActive S T → FinSet.mem (snapTs S T) allowedTimestamps
invariant [idle_no_ops] ∀ S T, ¬ snapActive S T → ¬ snapCommitted S T → shardOps S T = TSeq.empty
invariant [shard_ops_key_shard] ∀ S T I, (1 : Int) ≤ I → I ≤ TSeq.len (shardOps S T) →
  catalog (operationKey (TSeq.nth (shardOps S T) I)) = S
invariant [snap_write_shard] ∀ S T K, snapshotHasWrite (snapValues S T) K → catalog K = S

-- ============ C. Requests (basic) ============
invariant [one_request] ∀ S T, TSeq.len (shardTxnReqs S T) ≤ (1 : Int)
invariant [req_started] ∀ S T, shardTxnReqs S T ≠ TSeq.empty → rTxnReadTs (owner T) T ≠ noCommitStamp
invariant [request_shard] ∀ S T, shardTxnReqs S T ≠ TSeq.empty → reqShard (TSeq.nth (shardTxnReqs S T) 1) = S
invariant [request_key_shard] ∀ S T, shardTxnReqs S T ≠ TSeq.empty → ¬ isCoordEntry (TSeq.nth (shardTxnReqs S T) 1) →
  catalog (reqKey (TSeq.nth (shardTxnReqs S T) 1)) = S
invariant [request_readts] ∀ S T, shardTxnReqs S T ≠ TSeq.empty → ¬ isCoordEntry (TSeq.nth (shardTxnReqs S T) 1) →
  reqReadTs (TSeq.nth (shardTxnReqs S T) 1) = rt T
invariant [request_op] ∀ S T, shardTxnReqs S T ≠ TSeq.empty → ¬ isCoordEntry (TSeq.nth (shardTxnReqs S T) 1) →
  reqOp (TSeq.nth (shardTxnReqs S T) 1) = ReqOp.read ∨ reqOp (TSeq.nth (shardTxnReqs S T) 1) = ReqOp.write
invariant [rtxn_zero_fresh] ∀ S T, rtxn (owner T) T = (0 : Int) →
  shardTxnReqs S T = TSeq.empty ∧ ¬ snapActive S T ∧ ¬ snapCommitted S T ∧ ¬ snapAborted S T

-- ============ D. Coordinator, messages, commit paths ============
-- components: tpc
invariant [coord_req_content] ∀ S T, shardTxnReqs S T ≠ TSeq.empty → isCoordEntry (TSeq.nth (shardTxnReqs S T) 1) →
  reqParticipants (TSeq.nth (shardTxnReqs S T) 1) = participantShards (rParticipants (owner T) T) ∧
  participantShard (rParticipants (owner T) T) 1 = S ∧
  participantsLen (rParticipants (owner T) T) > 1 ∧ rInCommit (owner T) T
-- components: tpc
invariant [coord_req_fresh] ∀ S T, shardTxnReqs S T ≠ TSeq.empty → isCoordEntry (TSeq.nth (shardTxnReqs S T) 1) →
  ¬ decided T ∧ (∀ P, ¬ coordCommitting P T) ∧ (∀ P C, ¬ FinSet.mem C (commitMessages P T)) ∧ (∀ P, ¬ snapCommitted P T)
-- components: tpc
invariant [req_part] ∀ S T, shardTxnReqs S T ≠ TSeq.empty → ¬ isCoordEntry (TSeq.nth (shardTxnReqs S T) 1) →
  hasParticipant (rParticipants (owner T) T) S
-- components: tpc
invariant [req_write_part_ops] ∀ S T I, shardTxnReqs S T ≠ TSeq.empty → ¬ isCoordEntry (TSeq.nth (shardTxnReqs S T) 1) →
  reqOp (TSeq.nth (shardTxnReqs S T) 1) = ReqOp.write →
  (1 : Int) ≤ I → I ≤ participantsLen (rParticipants (owner T) T) →
  participantShard (rParticipants (owner T) T) I = S →
  (participantOps (rParticipants (owner T) T) I).hasWrite = true
-- Only the first request of a transaction carries reqCoord, and it becomes the single coordinator.
-- components: tpc
invariant [coord_req_unique] ∀ S1 S2 T,
  ((shardTxnReqs S1 T ≠ TSeq.empty ∧ ¬ isCoordEntry (TSeq.nth (shardTxnReqs S1 T) 1) ∧ reqCoord (TSeq.nth (shardTxnReqs S1 T) 1)) ∨ coordSelf S1 T) →
  ((shardTxnReqs S2 T ≠ TSeq.empty ∧ ¬ isCoordEntry (TSeq.nth (shardTxnReqs S2 T) 1) ∧ reqCoord (TSeq.nth (shardTxnReqs S2 T) 1)) ∨ coordSelf S2 T) →
  S1 = S2
-- components: tpc
invariant [coord_self_started] ∀ S T, coordSelf S T → snapActive S T ∨ snapCommitted S T ∨ snapAborted S T
-- components: tpc
invariant [coord_committing_self] ∀ S T, coordCommitting S T → coordSelf S T
-- components: tpc
invariant [coord_self_participant] ∀ S T, coordSelf S T → hasShard (coordParticipants S T) S
-- components: tpc
invariant [coord_parts] ∀ S T, coordCommitting S T → coordParticipants S T = participantShards (rParticipants (owner T) T)
-- components: tpc
invariant [msgs_rincommit] ∀ S T C, FinSet.mem C (commitMessages S T) → rInCommit (owner T) T
-- components: tpc
invariant [committed_rincommit] ∀ S T, snapCommitted S T → rInCommit (owner T) T
-- components: tpc
invariant [coord_committing_rincommit] ∀ S T, coordCommitting S T → rInCommit (owner T) T
-- components: tpc
invariant [decided_rincommit] ∀ T, decided T → rInCommit (owner T) T
-- components: tpc
invariant [msg_undecided] ∀ S T C, FinSet.mem C (commitMessages S T) → ¬ decided T → C = noCommitStamp
-- components: tpc
invariant [stamp_value] ∀ S T C, decided T → FinSet.mem C (commitMessages S T) →
  C = (if timestamped (ct T) = noValueTs then noCommitStamp else timestamped (ct T))
-- components: tpc
invariant [decided_msg_prepared] ∀ S T C, decided T → FinSet.mem C (commitMessages S T) → snapPrepared S T
-- The decision is the unique maximum of the (frozen) votes.
-- components: tpc
invariant [decided_unique] ∀ S T, decided T → coordSelf S T → coordCommitting S T →
  IsTimestampMaximum (fun ts => ∃ p : shard, FinSet.mem ts (coordVotes S T p)) emptyMaxChoice (ct T)
-- components: tpc
invariant [vote_flight] ∀ P T M X, FinSet.mem X (voteMessages P T M) →
  snapPrepared P T ∧ X = snapPrepareTs P T ∧ msgsPrepare P T M
-- components: tpc
invariant [vote_received] ∀ S T P X, FinSet.mem X (coordVotes S T P) →
  snapPrepared P T ∧ X = snapPrepareTs P T ∧ coordCommitting S T
-- components: tpc
invariant [vote_once] ∀ S T P M X Y, FinSet.mem X (voteMessages P T M) → ¬ FinSet.mem Y (coordVotes S T P)
-- components: tpc
invariant [vote_one_dest] ∀ P T M1 M2 X Y, FinSet.mem X (voteMessages P T M1) → FinSet.mem Y (voteMessages P T M2) → M1 = M2
-- components: tpc
invariant [decided_no_flight] ∀ P T M X, decided T → ¬ FinSet.mem X (voteMessages P T M)
-- components: tpc
invariant [prepare_msg_coord] ∀ P T M, msgsPrepare P T M →
  coordSelf M T ∧ coordCommitting M T ∧ hasShard (coordParticipants M T) P
-- components: tpc
invariant [decided_participants_prepared] ∀ S T P, decided T → coordSelf S T → coordCommitting S T →
  hasShard (coordParticipants S T) P → snapPrepared P T
-- components: tpc
invariant [committing_msgs_decided] ∀ S T P C, coordCommitting S T → FinSet.mem C (commitMessages P T) → decided T
-- components: tpc
invariant [committing_committed_decided] ∀ S T P, coordCommitting S T → snapCommitted P T → decided T
-- Router-sent (non-durable) commits: single shard or all participants read-only.
-- components: tpc
invariant [nondurable_path] ∀ S T, FinSet.mem noCommitStamp (commitMessages S T) → ¬ decided T →
  participantsLen (rParticipants (owner T) T) = 1 ∨
  (∀ I, (1 : Int) ≤ I → I ≤ participantsLen (rParticipants (owner T) T) →
    participantOps (rParticipants (owner T) T) I = OpSet.singleton ReqOp.read)
-- components: tpc
invariant [msg_participant] ∀ S T C, FinSet.mem C (commitMessages S T) → hasParticipant (rParticipants (owner T) T) S
-- components: tpc
invariant [write_part] ∀ S T K, snapshotHasWrite (snapValues S T) K → snapActive S T ∨ snapCommitted S T →
  hasParticipant (rParticipants (owner T) T) S
-- components: tpc
invariant [write_part_ops] ∀ S T K I, snapshotHasWrite (snapValues S T) K → snapActive S T ∨ snapCommitted S T →
  (1 : Int) ≤ I → I ≤ participantsLen (rParticipants (owner T) T) →
  participantShard (rParticipants (owner T) T) I = S →
  (participantOps (rParticipants (owner T) T) I).hasWrite = true
-- Facts about the participant op sets (proved once by hand, used by SMT).
-- components: tpc
invariant [opset_laws] ∀ x : OpSet, (OpSet.insert x ReqOp.write).hasWrite = true ∧
  (OpSet.insert x ReqOp.read).hasWrite = x.hasWrite ∧
  (OpSet.singleton ReqOp.read).hasWrite = false ∧ (OpSet.singleton ReqOp.write).hasWrite = true
derive [opset_laws] from []
-- A non-durable commit happens only for a transaction with no committed write yet.
-- components: tpc, global
invariant [nondurable_no_cw] ∀ S T K, FinSet.mem noCommitStamp (commitMessages S T) → snapActive S T →
  ¬ snapPrepared S T → ¬ cw K T

-- ============ E. Shard operations, snapshots, reads ============
-- components: shard
invariant [snap_write_value] ∀ S T K, snapshotHasWrite (snapValues S T) K → snapshotAt (snapValues S T) K = txnVersion T
-- components: shard
invariant [active_writer_unique] ∀ S T1 T2 K, T1 ≠ T2 → snapActive S T1 → snapActive S T2 →
  snapshotHasWrite (snapValues S T1) K → ¬ snapshotHasWrite (snapValues S T2) K
-- components: shard
invariant [shard_ops_write_value] ∀ S T I, (1 : Int) ≤ I → I ≤ TSeq.len (shardOps S T) →
  operationKind (TSeq.nth (shardOps S T) I) = OpKind.write → operationValue (TSeq.nth (shardOps S T) I) = txnVersion T
-- components: shard
invariant [ops_write_snap] ∀ S T I, ¬ snapAborted S T → (1 : Int) ≤ I → I ≤ TSeq.len (shardOps S T) →
  operationKind (TSeq.nth (shardOps S T) I) = OpKind.write →
  snapshotHasWrite (snapValues S T) (operationKey (TSeq.nth (shardOps S T) I))
-- components: shard
invariant [snap_write_ops] ∀ S T K, snapshotHasWrite (snapValues S T) K → snapActive S T ∨ snapCommitted S T →
  ∃ I, (1 : Int) ≤ I ∧ I ≤ TSeq.len (shardOps S T) ∧ WritesKeyAt (shardOps S T) K I
-- components: shard
invariant [read_local] ∀ S T I I2, (1 : Int) ≤ I2 → I2 < I → I ≤ TSeq.len (shardOps S T) →
  operationKind (TSeq.nth (shardOps S T) I) = OpKind.read →
  WritesKeyAt (shardOps S T) (operationKey (TSeq.nth (shardOps S T) I)) I2 →
  operationValue (TSeq.nth (shardOps S T) I) = txnVersion T
-- A read with no earlier local write returned the committed version at the read timestamp.
-- components: shard, log
invariant [read_value] ∀ S T I, (1 : Int) ≤ I → I ≤ TSeq.len (shardOps S T) →
  operationKind (TSeq.nth (shardOps S T) I) = OpKind.read →
  (∀ I2, (1 : Int) ≤ I2 → I2 < I → ¬ WritesKeyAt (shardOps S T) (operationKey (TSeq.nth (shardOps S T) I)) I2) →
  operationValue (TSeq.nth (shardOps S T) I) = ver (operationKey (TSeq.nth (shardOps S T) I)) (rt T)
-- The start snapshot is the committed version at rt, unless a prepared-before-start txn committed ≤ rt.
-- components: shard, log
invariant [snapshot_value] ∀ S T K, snapActive S T → catalog K = S → ¬ snapshotHasWrite (snapValues S T) K →
  ¬ TxnReadFromLog S T K → snapshotAt (snapValues S T) K = ver K (rt T)
-- A prepared writer of a key that J has read prepared after J's read timestamp.
-- components: shard, log
invariant [read_stable_prepared] ∀ S J P I K, J ≠ P → snapActive S P → snapPrepared S P →
  (1 : Int) ≤ I → I ≤ TSeq.len (shardOps S J) → operationKind (TSeq.nth (shardOps S J) I) = OpKind.read →
  operationKey (TSeq.nth (shardOps S J) I) = K →
  snapshotHasWrite (snapValues S P) K → rt J < snapPrepareTs S P

-- ============ F. Log ============
-- components: log
invariant [log_prepare_prepared] ∀ S I, (1 : Int) ≤ I → I ≤ TSeq.len (log S) →
  logKind (TSeq.nth (log S) I) = LogKind.prepare → snapPrepared S (logTxn (TSeq.nth (log S) I))
-- components: log
invariant [log_commit_committed] ∀ S I, (1 : Int) ≤ I → I ≤ TSeq.len (log S) →
  logKind (TSeq.nth (log S) I) ≠ LogKind.prepare → snapCommitted S (logTxn (TSeq.nth (log S) I))
-- components: log
invariant [log_commit_after_read] ∀ S I, (1 : Int) ≤ I → I ≤ TSeq.len (log S) →
  logKind (TSeq.nth (log S) I) ≠ LogKind.prepare → snapTs S (logTxn (TSeq.nth (log S) I)) < logTs (TSeq.nth (log S) I)
-- components: log
invariant [prepare_after_read] ∀ S T, snapActive S T → snapPrepared S T → snapTs S T < snapPrepareTs S T
-- components: log
invariant [committed_entry] ∀ S T, snapCommitted S T → ∃ I, (1 : Int) ≤ I ∧ I ≤ TSeq.len (log S) ∧
  logTxn (TSeq.nth (log S) I) = T ∧ logKind (TSeq.nth (log S) I) ≠ LogKind.prepare
-- components: log
invariant [prepared_entry] ∀ S T, snapActive S T → snapPrepared S T → ∃ I, (1 : Int) ≤ I ∧ I ≤ TSeq.len (log S) ∧
  logTxn (TSeq.nth (log S) I) = T ∧ logKind (TSeq.nth (log S) I) = LogKind.prepare
-- components: log
invariant [writer_saw_commits] ∀ S T K I, snapActive S T → snapshotHasWrite (snapValues S T) K →
  (1 : Int) ≤ I → I ≤ TSeq.len (log S) → logKind (TSeq.nth (log S) I) ≠ LogKind.prepare →
  FinMap.has K (logData (TSeq.nth (log S) I)) → logTs (TSeq.nth (log S) I) ≤ snapTs S T
-- The ghost version map mirrors the log read of the key's shard.
-- components: log
invariant [ver_log] ∀ K R, ver K R = logReadPrefix (log (catalog K)) K R (TSeq.len (log (catalog K)))
-- Appending an entry does not change a read of the old prefix (induction on the prefix).
-- components: log
invariant [log_read_append] ∀ (l : logSeq) (e : logEntry) (k : key) (r : Int),
  logReadPrefix (TSeq.append l e) k r (TSeq.len l) = logReadPrefix l k r (TSeq.len l)
derive [log_read_append] from []

-- ============ G. Timestamp maximum ============
-- The candidate set of ShardTxnPrepare/ShardTxnCommit has a maximum (finite: log and allowed timestamps).
-- components: log
invariant [cand_max] ∀ S, ∃ M,
  ((∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len (log S) ∧ logTs (TSeq.nth (log S) i) = M) ∨
   (∃ t : txid, (if snapActive S t then snapTs S t else (0 : Int)) = M)) ∧
  ∀ x : Int, ((∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len (log S) ∧ logTs (TSeq.nth (log S) i) = x) ∨
   (∃ t : txid, (if snapActive S t then snapTs S t else (0 : Int)) = x)) → x ≤ M
derive [cand_max] from [snap_ts_allowed]

-- ============ H. Global facts over ops and ghosts ============
-- components: global
invariant [clist_ops] ∀ T, ops T ≠ TSeq.empty ↔ ∃ I, (1 : Int) ≤ I ∧ I ≤ TSeq.len clist ∧ TSeq.nth clist I = T
-- components: global
invariant [clist_nodup] ∀ I J, (1 : Int) ≤ I → I ≤ TSeq.len clist → (1 : Int) ≤ J → J ≤ TSeq.len clist →
  TSeq.nth clist I = TSeq.nth clist J → I = J
-- components: global
invariant [ops_started] ∀ T, ops T ≠ TSeq.empty → rTxnReadTs (owner T) T ≠ noCommitStamp
-- components: global
invariant [ops_key_committed] ∀ T I, (1 : Int) ≤ I → I ≤ TSeq.len (ops T) →
  snapCommitted (catalog (operationKey (TSeq.nth (ops T) I))) T
-- components: global
invariant [rt_lt_ct] ∀ T, ops T ≠ TSeq.empty → rt T < ct T
-- components: global
invariant [ops_write_value] ∀ T I, (1 : Int) ≤ I → I ≤ TSeq.len (ops T) →
  operationKind (TSeq.nth (ops T) I) = OpKind.write → operationValue (TSeq.nth (ops T) I) = txnVersion T
-- components: global
invariant [ops_read_local] ∀ T I I2, (1 : Int) ≤ I2 → I2 < I → I ≤ TSeq.len (ops T) →
  operationKind (TSeq.nth (ops T) I) = OpKind.read →
  WritesKeyAt (ops T) (operationKey (TSeq.nth (ops T) I)) I2 →
  operationValue (TSeq.nth (ops T) I) = txnVersion T
-- components: global
invariant [ops_read_ver] ∀ T I, (1 : Int) ≤ I → I ≤ TSeq.len (ops T) →
  operationKind (TSeq.nth (ops T) I) = OpKind.read →
  (∀ I2, (1 : Int) ≤ I2 → I2 < I → ¬ WritesKeyAt (ops T) (operationKey (TSeq.nth (ops T) I)) I2) →
  operationValue (TSeq.nth (ops T) I) = ver (operationKey (TSeq.nth (ops T) I)) (rt T)
-- components: global
invariant [ops_read_stable_prepared] ∀ T P I K, P ≠ T → (1 : Int) ≤ I → I ≤ TSeq.len (ops T) →
  operationKind (TSeq.nth (ops T) I) = OpKind.read → operationKey (TSeq.nth (ops T) I) = K →
  snapActive (catalog K) P → snapPrepared (catalog K) P → snapshotHasWrite (snapValues (catalog K) P) K →
  rt T < snapPrepareTs (catalog K) P
-- components: global
invariant [cw_ops] ∀ K T, cw K T ↔ WritesKey (ops T) K
-- components: global
invariant [cw_committed] ∀ K T, cw K T → snapCommitted (catalog K) T
-- components: global
invariant [cw_snap] ∀ K T, cw K T → snapshotHasWrite (snapValues (catalog K) T) K
-- components: global, log
invariant [cw_entry] ∀ K T, cw K T → ∃ I, (1 : Int) ≤ I ∧ I ≤ TSeq.len (log (catalog K)) ∧
  logTxn (TSeq.nth (log (catalog K)) I) = T ∧ logKind (TSeq.nth (log (catalog K)) I) ≠ LogKind.prepare ∧
  FinMap.has K (logData (TSeq.nth (log (catalog K)) I)) ∧ logTs (TSeq.nth (log (catalog K)) I) = ct T
-- First committer wins: a live writer's read timestamp is after every committed write of its key.
-- components: global, shard
invariant [writer_saw_cw] ∀ S T K T2, snapActive S T → snapshotHasWrite (snapValues S T) K → cw K T2 → T2 ≠ T →
  ct T2 ≤ rt T
-- components: global
invariant [no_conflict] ∀ T1 T2 K, T1 ≠ T2 → cw K T1 → cw K T2 → ct T1 ≤ rt T2 ∨ ct T2 ≤ rt T1
-- components: global
invariant [ver_writer] ∀ K R,
  (ver K R = noVersion ∧ ∀ T, cw K T → R < ct T) ∨
  (∃ T, cw K T ∧ ct T ≤ R ∧ ver K R = txnVersion T ∧ ∀ T2, cw K T2 → ct T2 ≤ R → ct T2 ≤ ct T)

-- ============ I. Safety ============
derive [SnapshotIsolation] from [clist_ops, clist_nodup, rt_lt_ct, ops_write_value, ops_read_local, ops_read_ver,
  no_conflict, ver_writer, cw_ops]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem log_read_append_derived (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
          (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub
          th) →
        (@log_read_append ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hap, _, _, _, _, _, _, _, _, _, hz, hhit, hmiss, _⟩ := has
  exact logread_append_gen listNth (fun l ts i => th.logReadPrefix l k ts i)
    (fun e => th.logKind e = LogKind.prepare) (fun e => FinMap.has k (th.logData e) = true)
    (fun e => th.logTs e) (fun e => FinMap.lookup (th.logData e) k) th.noVersion
    hap (fun l ts => hz l k ts) (fun l ts i h1 h2 => hhit l k ts i h1 h2)
    (fun l ts i h1 h2 => hmiss l k ts i h1 h2) l e r

@[veil]
theorem cand_max_derived (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
          (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub
          th) →
        (@snap_ts_allowed ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
            router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
            (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
            (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
            commitStamp_inhabited (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
            (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
            versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
            (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
            (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
            (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
            (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
            (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
            snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
            (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
            (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
            (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
            (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
            (@_root_.MongoDB_v1.proof_inst.timestampMembers)
            (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
            (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
            (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
            (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
            (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
            (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
            χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@cand_max ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
            router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
            (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
            (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
            commitStamp_inhabited (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
            (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
            versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
            (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
            (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
            (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
            (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
            (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
            snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
            (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
            (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
            (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
            (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
            (@_root_.MongoDB_v1.proof_inst.timestampMembers)
            (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
            (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
            (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
            (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
            (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
            (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
            χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [snap_ts_allowed]
  clear has
  have hmem : ∀ (l : List logEntry) (i : Int), 1 ≤ i → i ≤ (l.length : Int) → listNth l i ∈ l := by
    intro l i h1 h2
    unfold listNth
    rw [if_pos h1]
    have hlt : (i - 1).toNat < l.length := by omega
    first
      | (rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt)
      | (simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt)
      | (simp [List.getD, hlt]; exact List.getElem_mem hlt)
  have h := cand_max_gen (fun x => (∃ i : Int, 1 ≤ i ∧ i ≤ ((st.log S).length : Int) ∧ th.logTs (listNth (st.log S) i) = x) ∨
      ∃ t, (if st.snapActive S t = true then st.snapTs S t else 0) = x)
    (((st.log S).map th.logTs) ++ th.allowedTimestamps.toList ++ [0]) ?_ ?_
  · convert h
  · intro x hx
    rcases hx with ⟨i, h1, h2, rfl⟩ | ⟨t, ht⟩
    · simp only [List.mem_append, List.mem_map]
      exact Or.inl (Or.inl ⟨_, hmem _ i h1 h2, rfl⟩)
    · by_cases ha : st.snapActive S t = true
      · rw [if_pos ha] at ht
        subst ht
        simp only [List.mem_append, Finset.mem_toList]
        exact Or.inl (Or.inr (h_snap_ts_allowed S t ha))
      · rw [if_neg ha] at ht
        subst ht
        simp
  · exact ⟨_, Or.inr ⟨default, rfl⟩⟩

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
          (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub
          th) →
        (@clist_ops ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
            router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
            (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
            (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
            commitStamp_inhabited (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
            (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
            versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
            (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
            (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
            (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
            (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
            (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
            snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
            (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
            (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
            (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
            (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
            (@_root_.MongoDB_v1.proof_inst.timestampMembers)
            (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
            (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
            (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
            (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
            (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
            (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
            χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@clist_nodup ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
              router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
              (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
              (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
              commitStamp_inhabited (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
              (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
              versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
              (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
              (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
              (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
              (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
              (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
              (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
              snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
              (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
              (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
              (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
              (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
              (@_root_.MongoDB_v1.proof_inst.timestampMembers)
              (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
              (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
              (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
              (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
              (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
              (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
              χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@rt_lt_ct ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
                (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                commitStamp_inhabited (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
                (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
                (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
                snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq)
                (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp)
                (@_root_.MongoDB_v1.proof_inst.timestamps)
                (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
                (@_root_.MongoDB_v1.proof_inst.timestampMembers)
                (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
                (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
                (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
                (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
                (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
                χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
              (@ops_write_value ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                  router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
                  (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                  (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                  commitStamp_inhabited (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                  (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                  versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                  (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                  (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                  (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
                  (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                  logEntry_inhabited (List logEntry)
                  (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                  (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
                  snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                  (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq)
                  (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                  (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                  (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp)
                  (@_root_.MongoDB_v1.proof_inst.timestamps)
                  (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
                  (@_root_.MongoDB_v1.proof_inst.timestampMembers)
                  (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                  (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
                  (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
                  (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
                  (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
                  (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                  status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                (@ops_read_local ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                    router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
                    (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                    (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                    commitStamp_inhabited (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                    (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                    versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                    (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                    (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                    (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
                    (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                    logEntry_inhabited (List logEntry)
                    (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                    (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                    writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                    (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq)
                    (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                    (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                    (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp)
                    (@_root_.MongoDB_v1.proof_inst.timestamps)
                    (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
                    (@_root_.MongoDB_v1.proof_inst.timestampMembers)
                    (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                    (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
                    (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
                    (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
                    (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
                    (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                    status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                  (@ops_read_ver ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                      router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
                      (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                      (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                      commitStamp_inhabited (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                      (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                      versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                      (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                      (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                      (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
                      (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                      logEntry_inhabited (List logEntry)
                      (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                      (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                      writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                      (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq)
                      (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                      (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                      (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp)
                      (@_root_.MongoDB_v1.proof_inst.timestamps)
                      (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
                      (@_root_.MongoDB_v1.proof_inst.timestampMembers)
                      (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                      (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
                      (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
                      (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
                      (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
                      (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                      status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                    (@no_conflict ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                        router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq
                        operation_inhabited (List operation)
                        (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                        (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                        commitStamp_inhabited (List txid)
                        (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                        (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                        versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited
                        (List shard) (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                        (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                        request_inhabited (List request)
                        (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
                        (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                        logEntry_inhabited (List logEntry)
                        (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                        (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                        writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                        (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq)
                        (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                        (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                        (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp)
                        (@_root_.MongoDB_v1.proof_inst.timestamps)
                        (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
                        (@_root_.MongoDB_v1.proof_inst.timestampMembers)
                        (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                        (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
                        (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
                        (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
                        (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
                        (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                        status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                      (@ver_writer ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq
                          operation_inhabited (List operation)
                          (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                          commitStamp_inhabited (List txid)
                          (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited
                          (List shard) (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                          request_inhabited (List request)
                          (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
                          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                          logEntry_inhabited (List logEntry)
                          (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                          writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq)
                          (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                          (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp)
                          (@_root_.MongoDB_v1.proof_inst.timestamps)
                          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
                          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
                          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
                          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
                          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
                          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
                          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                          status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                        (@cw_ops ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                            router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq
                            operation_inhabited (List operation)
                            (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                            (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                            commitStamp_inhabited (List txid)
                            (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                            (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                            versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited
                            (List shard) (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                            (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                            request_inhabited (List request)
                            (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
                            (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                            logEntry_inhabited (List logEntry)
                            (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                            (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                            writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                            (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq)
                            (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                            (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                            (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp)
                            (@_root_.MongoDB_v1.proof_inst.timestamps)
                            (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
                            (@_root_.MongoDB_v1.proof_inst.timestampMembers)
                            (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                            (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
                            (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
                            (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
                            (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
                            (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                            status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                          (@SnapshotIsolation ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                            router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq
                            operation_inhabited (List operation)
                            (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                            (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                            commitStamp_inhabited (List txid)
                            (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                            (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                            versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited
                            (List shard) (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                            (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                            request_inhabited (List request)
                            (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
                            (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                            logEntry_inhabited (List logEntry)
                            (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                            (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                            writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                            (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq)
                            (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                            (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                            (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp)
                            (@_root_.MongoDB_v1.proof_inst.timestamps)
                            (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
                            (@_root_.MongoDB_v1.proof_inst.timestampMembers)
                            (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                            (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
                            (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
                            (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
                            (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
                            (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                            status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [clist_ops, clist_nodup, rt_lt_ct, ops_write_value, ops_read_local, ops_read_ver, no_conflict, ver_writer, cw_ops]
  exact si_main st.clist st.ops th.operationKind th.operationKey th.operationValue st.rt st.ct st.ver st.cw th.noVersion th.txnVersion OpKind.write OpKind.read h_no_conflict h_ver_writer h_clist_ops h_clist_nodup h_rt_lt_ct h_ops_write_value h_cw_ops h_ops_read_local h_ops_read_ver

@[veil]
theorem ShardTxnCommit_nondurable_no_cw (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v1.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v1.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v1.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited) χ_rep]
    [ShardTxnCommit_dec_3 :
      veil_delta%
        @MongoDB_v1.ShardTxnCommit._veil_dec_type_3 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0
          ShardTxnCommit_dec_3 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@nondurable_no_cw ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [msg_undecided, stamp_value, decided_msg_prepared, nondurable_path, msg_participant, write_part, write_part_ops, opset_laws, nondurable_no_cw]
  have hp := has.2.2.2.2.2.2.1
  intro hsh a ha
  by_cases hac : a = th.noCommitStamp
  · subst hac
    simp only [if_true]
    intro mx hmx hlt hact hprep hab hwe S T K hmsg hST hactS hprepS
    have hmsg' : th.noCommitStamp ∈ st.commitMessages S T := by
      by_cases h : s = S ∧ tid = T
      · exact absurd h.2 (hST h.1)
      · simpa [h] using hmsg
    refine ⟨?_, ?_⟩
    · intro hT
      subst hT
      by_contra hw
      have hw' : th.snapshotHasWrite (st.snapValues s T) K = true := by simpa using hw
      have hSs : ¬ s = S := fun h => hST h rfl
      have hact' : st.snapActive s T = true := hact
      have hprep' : st.snapPrepared s T = false := by simpa using hprep hact
      by_cases hd : st.decided T = true
      · have := h_decided_msg_prepared s T _ hd ha
        simp_all
      · have hd' : st.decided T = false := by simpa using hd
        have hwp := h_write_part s T K hw' (Or.inl hact')
        rcases h_nondurable_path S T hmsg' hd' with hlen | hro
        · have hpS := h_msg_participant S T _ hmsg'
          obtain ⟨i, hi1, hi2, hi3⟩ := (hp _ _).1 hpS
          obtain ⟨j, hj1, hj2, hj3⟩ := (hp _ _).1 hwp
          have hji : j = i := by omega
          subst hji
          exact hSs (hj3.symm.trans hi3)
        · obtain ⟨j, hj1, hj2, hj3⟩ := (hp _ _).1 (h_write_part s T K hw' (Or.inl hact'))
          have hwo := h_write_part_ops s T K j hw' (Or.inl hact') hj1 hj2 hj3
          rw [hro j hj1 hj2] at hwo
          rw [(h_opset_laws (th.participantOps (st.rParticipants (st.owner T) T) j)).2.2.1] at hwo
          exact Bool.noConfusion hwo
    · simpa using h_nondurable_no_cw S T K hmsg' hactS hprepS
  · simp only [hac, if_false]
    intro hlt hact hprep hab hge hwe S T K hmsg hST hactS hprepS
    have hmsg' : th.noCommitStamp ∈ st.commitMessages S T := by
      by_cases h : s = S ∧ tid = T
      · exact absurd h.2 (hST h.1)
      · simpa [h] using hmsg
    refine ⟨?_, ?_⟩
    · intro hT
      subst hT
      have hd : st.decided T = true := by
        by_contra hd
        have hd' : st.decided T = false := by simpa using hd
        exact hac (h_msg_undecided s T a ha hd')
      have h1 := h_stamp_value s T a hd ha
      have h2 := h_stamp_value S T _ hd hmsg'
      exact absurd (h1.trans h2.symm) hac
    · simpa using h_nondurable_no_cw S T K hmsg' hactS hprepS

@[veil]
theorem ShardTxnPrepare_read_stable_prepared (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v1.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited) χ_rep]
    [ShardTxnPrepare_dec_1 :
      veil_delta%
        @MongoDB_v1.ShardTxnPrepare._veil_dec_type_1 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnPrepare.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnPrepare_dec_0 ShardTxnPrepare_dec_1 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@read_stable_prepared ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [read_stable_prepared, cand_max, snap_ts_rt, committed_entry, log_commit_after_read, idle_no_ops]
  intro hmsg hsh hnp hab mx hmx hst hact hnprep hnab ma hma hmalt S J P I K hJP hactP hprepP h1 hI hkind hkey hw
  by_cases hc : s = S ∧ tid = P
  · rw [if_pos hc]
    obtain ⟨hs, ht⟩ := hc
    subst hs
    subst ht
    rcases hmx with ⟨-, hmax⟩ | ⟨hfb, -⟩
    rotate_left
    · exfalso
      obtain ⟨M, hMc, hMmax⟩ := h_cand_max s
      obtain ⟨x1, hx1, hlt⟩ := hfb M (by convert hMc)
      have := hMmax x1 (by convert hx1)
      omega
    have hrt : st.rt J ≤ mx := by
      by_cases hJa : st.snapActive s J = true
      · have h3 := hmax (st.snapTs s J) (Or.inr ⟨J, by rw [if_pos hJa]⟩)
        have h2 := h_snap_ts_rt s J (Or.inl hJa)
        rw [← h2]
        exact h3
      · by_cases hJc : st.snapCommitted s J = true
        · obtain ⟨i, hi1, hi2, hi3, hi4⟩ := h_committed_entry s J hJc
          have h5 := h_log_commit_after_read s i hi1 hi2 hi4
          rw [hi3] at h5
          have h6 := hmax (th.logTs (listNth (st.log s) i)) (Or.inl ⟨i, hi1, hi2, rfl⟩)
          have h2 := h_snap_ts_rt s J (Or.inr hJc)
          rw [← h2]
          exact Int.le_trans (Int.le_of_lt h5) h6
        · exfalso
          have h7 := h_idle_no_ops s J (by simpa using hJa) (by simpa using hJc)
          rw [h7] at hI
          simp at hI
          omega
    exact Int.lt_add_one_of_le hrt
  · rw [if_neg hc]
    exact h_read_stable_prepared S J P I K hJP hactP (hprepP (fun h1 h2 => hc ⟨h1, h2⟩)) h1 hI hkind hkey hw

@[veil]
theorem opset_laws_derived (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
          (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub
          th) →
        (@opset_laws ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named []
  refine ⟨?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · rfl

@[veil]
theorem ShardTxnPrepare_ops_read_stable_prepared (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v1.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited) χ_rep]
    [ShardTxnPrepare_dec_1 :
      veil_delta%
        @MongoDB_v1.ShardTxnPrepare._veil_dec_type_1 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnPrepare.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnPrepare_dec_0 ShardTxnPrepare_dec_1 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@ops_read_stable_prepared ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ops_read_stable_prepared, ops_key_committed, cand_max, snap_ts_rt, committed_entry, log_commit_after_read]
  intro hmsg hsh hnp hab mx hmx hst hact hnprep hnab ma hma hmalt T P I K hPT h1 hI hkind hkey hactP hprepP hw
  by_cases hc : s = st.catalog K ∧ tid = P
  · rw [if_pos hc]
    obtain ⟨hs, ht⟩ := hc
    have hcom := h_ops_key_committed T I h1 hI
    rw [hkey, ← hs] at hcom
    rcases hmx with ⟨-, hmax⟩ | ⟨hfb, -⟩
    rotate_left
    · exfalso
      obtain ⟨M, hMc, hMmax⟩ := h_cand_max s
      obtain ⟨x1, hx1, hlt⟩ := hfb M (by convert hMc)
      have := hMmax x1 (by convert hx1)
      omega
    have hrt : st.rt T ≤ mx := by
      obtain ⟨i, hi1, hi2, hi3, hi4⟩ := h_committed_entry s T hcom
      have h5 := h_log_commit_after_read s i hi1 hi2 hi4
      rw [hi3] at h5
      have h6 := hmax (th.logTs (listNth (st.log s) i)) (Or.inl ⟨i, hi1, hi2, rfl⟩)
      have h2 := h_snap_ts_rt s T (Or.inr hcom)
      rw [← h2]
      exact Int.le_trans (Int.le_of_lt h5) h6
    exact Int.lt_add_one_of_le hrt
  · rw [if_neg hc]
    exact h_ops_read_stable_prepared T P I K hPT h1 hI hkind hkey hactP (hprepP (fun h1 h2 => hc ⟨h1, h2⟩)) hw

@[veil]
theorem ShardTxnCommit_cw_ops (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v1.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v1.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v1.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited) χ_rep]
    [ShardTxnCommit_dec_3 :
      veil_delta%
        @MongoDB_v1.ShardTxnCommit._veil_dec_type_3 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0
          ShardTxnCommit_dec_3 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@cw_ops ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq router_inhabited
          shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited (List operation)
          (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [cw_ops, ops_write_snap, snap_write_ops]
  intro hsh a ha
  by_cases hac : a = th.noCommitStamp
  · subst hac
    simp only [if_true]
    intro mx hmx hlt hact hprep hab hwe K T
    by_cases hT : tid = T
    · subst hT
      simp only [↓reduceIte]
      refine Iff.trans ?_ (Iff.symm (cc_exists_append (st.ops tid) (st.shardOps s tid) (fun o => th.operationKind o = OpKind.write ∧ th.operationKey o = K)))
      have hcw := h_cw_ops K tid
      have hws : th.snapshotHasWrite (st.snapValues s tid) K = true ↔ ∃ i : ℤ, 1 ≤ i ∧ i ≤ ((st.shardOps s tid).length : ℤ) ∧ th.operationKind (listNth (st.shardOps s tid) i) = OpKind.write ∧ th.operationKey (listNth (st.shardOps s tid) i) = K := by
        constructor
        · intro hw
          exact h_snap_write_ops s tid K hw (Or.inl hact)
        · rintro ⟨i, hi1, hi2, hi3, hi4⟩
          have := h_ops_write_snap s tid i hab hi1 hi2 hi3
          rw [hi4] at this
          exact this
      by_cases hw : th.snapshotHasWrite (st.snapValues s tid) K = true
      · constructor
        · intro _; exact Or.inr (hws.1 hw)
        · intro _ h; exact absurd hw (by rw [h trivial]; simp)
      · have hwf : th.snapshotHasWrite (st.snapValues s tid) K = false := by simpa using hw
        constructor
        · intro h; exact Or.inl (hcw.1 (h (fun _ => hwf)))
        · rintro (h | h)
          · intro _; exact hcw.2 h
          · exact absurd (hws.2 h) hw
    · simp only [if_neg hT]
      have : (T = tid → th.snapshotHasWrite (st.snapValues s tid) K = false) := fun h => absurd h.symm hT
      rw [← h_cw_ops K T]
      constructor
      · intro h; exact h this
      · intro h _; exact h
  · simp only [hac, if_false]
    intro hlt hact hprep hab hge hwe K T
    by_cases hT : tid = T
    · subst hT
      simp only [↓reduceIte]
      refine Iff.trans ?_ (Iff.symm (cc_exists_append (st.ops tid) (st.shardOps s tid) (fun o => th.operationKind o = OpKind.write ∧ th.operationKey o = K)))
      have hcw := h_cw_ops K tid
      have hws : th.snapshotHasWrite (st.snapValues s tid) K = true ↔ ∃ i : ℤ, 1 ≤ i ∧ i ≤ ((st.shardOps s tid).length : ℤ) ∧ th.operationKind (listNth (st.shardOps s tid) i) = OpKind.write ∧ th.operationKey (listNth (st.shardOps s tid) i) = K := by
        constructor
        · intro hw
          exact h_snap_write_ops s tid K hw (Or.inl hact)
        · rintro ⟨i, hi1, hi2, hi3, hi4⟩
          have := h_ops_write_snap s tid i hab hi1 hi2 hi3
          rw [hi4] at this
          exact this
      by_cases hw : th.snapshotHasWrite (st.snapValues s tid) K = true
      · constructor
        · intro _; exact Or.inr (hws.1 hw)
        · intro _ h; exact absurd hw (by rw [h trivial]; simp)
      · have hwf : th.snapshotHasWrite (st.snapValues s tid) K = false := by simpa using hw
        constructor
        · intro h; exact Or.inl (hcw.1 (h (fun _ => hwf)))
        · rintro (h | h)
          · intro _; exact hcw.2 h
          · exact absurd (hws.2 h) hw
    · simp only [if_neg hT]
      have : (T = tid → th.snapshotHasWrite (st.snapValues s tid) K = false) := fun h => absurd h.symm hT
      rw [← h_cw_ops K T]
      constructor
      · intro h; exact h this
      · intro h _; exact h

@[veil]
theorem ShardTxnCoordinateCommit_decided_unique (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        (@ShardTxnCoordinateCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
          router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq
          operation_inhabited (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@decided_unique ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [decided_unique, request_op, coord_req_fresh]
  intro hsh hne hop hself S T hdec hsf hcm
  by_cases hT : T = tid
  · exfalso
    subst hT
    have hce : th.isCoordEntry (listNth (st.shardTxnReqs s T) 1) = true := by
      by_contra hn
      have hn' : th.isCoordEntry (listNth (st.shardTxnReqs s T) 1) = false := by simpa using hn
      rcases h_request_op s T hne hn' with h | h <;> rw [hop] at h <;> cases h
    have := (h_coord_req_fresh s T hne hce).1
    rw [hdec] at this
    cases this
  · have hcond : ¬(S = s ∧ T = tid) := fun h => hT h.2
    have hs := hsf (fun _ h => hT h.symm)
    have hc := hcm (fun _ h => hT h.symm)
    simp only [hcond, ↓reduceIte]
    exact h_decided_unique S T hdec hs hc

@[veil]
theorem ShardTxnCommit_log_commit_after_read (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v1.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v1.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v1.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited) χ_rep]
    [ShardTxnCommit_dec_3 :
      veil_delta%
        @MongoDB_v1.ShardTxnCommit._veil_dec_type_3 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0
          ShardTxnCommit_dec_3 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@log_commit_after_read ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [log_commit_after_read, cand_max, snap_ts_rt, prepare_after_read]
  casesm* _ ∧ _
  have hcf := ‹∀ (d : writeMap) (ts : ℤ) (t : txid), th.logKind (th.makeCommit d ts t) = LogKind.commit ∧ th.logTs (th.makeCommit d ts t) = ts ∧ th.logTxn (th.makeCommit d ts t) = t ∧ th.logData (th.makeCommit d ts t) = d›
  have hdf := ‹∀ (d : writeMap) (ts : ℤ) (t : txid) (durable : ℤ), th.logKind (th.makeDurableCommit d ts t durable) = LogKind.commitDurable ∧ th.logTs (th.makeDurableCommit d ts t durable) = ts ∧ th.logTxn (th.makeDurableCommit d ts t durable) = t ∧ th.logData (th.makeDurableCommit d ts t durable) = d ∧ th.logDurableTs (th.makeDurableCommit d ts t durable) = durable›
  have hlast := ‹∀ (s : List logEntry) (x : logEntry), TLA.listNth (s ++ [x]) (↑s.length + 1) = x›
  intro hsh a ha
  by_cases hc : a = th.noCommitStamp
  · rw [if_pos hc]
    intro mx hmx hst hact hnp hab hSW S I hI1 hI2 hk
    have key : (∀ J, st.snapActive s J = true → st.snapTs s J ≤ mx) ∧ (∀ i : ℤ, 1 ≤ i → i ≤ ((st.log s).length : ℤ) → th.logTs (TLA.listNth (st.log s) i) ≤ mx) := by
      rcases hmx with ⟨_, h⟩ | ⟨h, _⟩
      · exact ⟨fun J hJ => h _ (Or.inr ⟨J, by rw [if_pos hJ]⟩), fun i h1 h2 => h _ (Or.inl ⟨i, h1, h2, rfl⟩)⟩
      · exfalso
        obtain ⟨M, hM, hMmax⟩ := h_cand_max s
        obtain ⟨x1, hx1, hlt⟩ := h M (by convert hM)
        have := hMmax x1 (by convert hx1)
        omega
    clear hmx
    by_cases hS : s = S
    · subst hS
      simp only [if_true, eq_self_iff_true] at hI2 hk ⊢
      obtain ⟨hk1, hk2, hk3, hk4⟩ := hcf (th.snapshotWrites (st.snapValues s tid)) (mx+1) tid
      generalize th.makeCommit (th.snapshotWrites (st.snapValues s tid)) (mx + 1) tid = e at hk1 hk2 hk3 hk4 hI2 hk ⊢
      have hlen : (((st.log s) ++ [e]).length : ℤ) = ((st.log s).length : ℤ) + 1 := by simp
      by_cases hI : I ≤ ((st.log s).length : ℤ)
      · rw [ct_ln_append_left _ _ I hI1 hI] at hk ⊢
        exact h_log_commit_after_read s I hI1 hI hk
      · have hIe : I = ((st.log s).length : ℤ) + 1 := by omega
        subst hIe
        rw [hlast, hk3, hk2]
        exact Int.lt_add_one_of_le (key.1 tid hact)
    · rw [if_neg hS] at hI2 hk ⊢
      exact h_log_commit_after_read S I hI1 hI2 hk
  · rw [if_neg hc]
    intro hst hact hprep hab hpts hSW S I hI1 hI2 hk
    by_cases hS : s = S
    · subst hS
      simp only [if_true, eq_self_iff_true] at hI2 hk ⊢
      obtain ⟨hk1, hk2, hk3, hk4, hk5⟩ := hdf (th.snapshotWrites (st.snapValues s tid)) (th.stampValue a) tid (th.stampValue a)
      generalize th.makeDurableCommit (th.snapshotWrites (st.snapValues s tid)) (th.stampValue a) tid (th.stampValue a) = e at hk1 hk2 hk3 hk4 hk5 hI2 hk ⊢
      have hlen : (((st.log s) ++ [e]).length : ℤ) = ((st.log s).length : ℤ) + 1 := by simp
      by_cases hI : I ≤ ((st.log s).length : ℤ)
      · rw [ct_ln_append_left _ _ I hI1 hI] at hk ⊢
        exact h_log_commit_after_read s I hI1 hI hk
      · have hIe : I = ((st.log s).length : ℤ) + 1 := by omega
        subst hIe
        rw [hlast, hk3, hk2]
        exact lt_of_lt_of_le (h_prepare_after_read s tid hact hprep) hpts
    · rw [if_neg hS] at hI2 hk ⊢
      exact h_log_commit_after_read S I hI1 hI2 hk

@[veil]
theorem ShardTxnCommit_read_value (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v1.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v1.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v1.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited) χ_rep]
    [ShardTxnCommit_dec_3 :
      veil_delta%
        @MongoDB_v1.ShardTxnCommit._veil_dec_type_3 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0
          ShardTxnCommit_dec_3 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@read_value ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [read_value, snap_write_shard, shard_ops_key_shard, idle_no_ops, snap_ts_rt, cand_max, log_commit_after_read, committed_entry, read_stable_prepared, prepare_after_read]
  intro hsh a ha
  by_cases hc : a = th.noCommitStamp
  · rw [if_pos hc]
    intro mx hmx hst hact hnp hab hSW S T I hI1 hI2 hk hno
    have key : (∀ J, st.snapActive s J = true → st.snapTs s J ≤ mx) ∧ (∀ i : ℤ, 1 ≤ i → i ≤ ((st.log s).length : ℤ) → th.logTs (TLA.listNth (st.log s) i) ≤ mx) := by
      rcases hmx with ⟨_, h⟩ | ⟨h, _⟩
      · exact ⟨fun J hJ => h _ (Or.inr ⟨J, by rw [if_pos hJ]⟩), fun i h1 h2 => h _ (Or.inl ⟨i, h1, h2, rfl⟩)⟩
      · exfalso
        obtain ⟨M, hM, hMmax⟩ := h_cand_max s
        obtain ⟨x1, hx1, hlt⟩ := h M (by convert hM)
        have := hMmax x1 (by convert hx1)
        omega
    clear hmx
    have Fa : ∀ J, st.snapActive s J = true → st.rt J < mx + 1 := by
      intro J hJ
      have h1 := key.1 J hJ
      rw [h_snap_ts_rt s J (Or.inl hJ)] at h1
      exact Int.lt_add_one_of_le h1
    have Fc : ∀ J, st.snapCommitted s J = true → st.rt J < mx + 1 := by
      intro J hJ
      obtain ⟨I, h1, h2, h3, h4⟩ := h_committed_entry s J hJ
      have h5 := h_log_commit_after_read s I h1 h2 h4
      rw [h3, h_snap_ts_rt s J (Or.inr hJ)] at h5
      exact Int.lt_add_one_of_le (le_of_lt (lt_of_lt_of_le h5 (key.2 I h1 h2)))
    rw [if_neg]
    · exact h_read_value S T I hI1 hI2 hk hno
    · rintro ⟨hw, hle⟩
      have hcat := h_snap_write_shard s tid _ hw
      have hshard := h_shard_ops_key_shard S T I hI1 hI2
      have hSs : s = S := hcat.symm.trans hshard
      subst hSs
      by_cases hT : tid = T
      · subst hT
        exact absurd hle (not_le.mpr (Fa tid hact))
      · have hac : st.snapActive s T = true ∨ st.snapCommitted s T = true := by
          by_cases h1 : st.snapActive s T = true
          · exact Or.inl h1
          · by_cases h2 : st.snapCommitted s T = true
            · exact Or.inr h2
            · exfalso
              have h3 := h_idle_no_ops s T (Bool.eq_false_iff.mpr h1) (Bool.eq_false_iff.mpr h2)
              rw [h3] at hI2
              simp at hI2
              omega
        rcases hac with h | h
        · exact absurd hle (not_le.mpr (Fa T h))
        · exact absurd hle (not_le.mpr (Fc T h))
  · rw [if_neg hc]
    intro hst hact hprep hab hpts hSW S T I hI1 hI2 hk hno
    rw [if_neg]
    · exact h_read_value S T I hI1 hI2 hk hno
    · rintro ⟨hw, hle⟩
      have hcat := h_snap_write_shard s tid _ hw
      have hshard := h_shard_ops_key_shard S T I hI1 hI2
      have hSs : s = S := hcat.symm.trans hshard
      subst hSs
      have hlt := h_prepare_after_read s tid hact hprep
      by_cases hT : tid = T
      · subst hT
        rw [← h_snap_ts_rt s tid (Or.inl hact)] at hle
        exact absurd (lt_of_lt_of_le (lt_of_lt_of_le hlt hpts) hle) (lt_irrefl _)
      · have := h_read_stable_prepared s T tid I _ (fun h => hT h.symm) hact hprep hI1 hI2 hk rfl hw
        exact absurd (lt_of_lt_of_le (lt_of_lt_of_le this hpts) hle) (lt_irrefl _)

@[veil]
theorem ShardTxnRead_read_value (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v1.ShardTxnRead._veil_dec_type_0 shard txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ χ_rep]
    [ShardTxnRead_dec_1 :
      veil_delta%
        @MongoDB_v1.ShardTxnRead._veil_dec_type_1 shard txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited) χ_rep writes] :
    ∀ (s : shard) (tid : txid) (k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnRead.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnRead_dec_0 ShardTxnRead_dec_1 s tid k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@read_value ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [read_value, request_key_shard, snap_ts_rt, ver_log, snapshot_value, snap_write_ops]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hopf, -⟩ := id has
  intro hne hsh hnp hop hnc hkey hact hnprep hnab
  split
  all_goals rename_i hc
  all_goals intro hv hpc
  all_goals split
  all_goals intro _ S T I h1 hI hkind hnw
  all_goals (
    by_cases hst : s = S ∧ tid = T
    · obtain ⟨hs, ht⟩ := hst
      subst hs
      subst ht
      simp only [and_self, ↓reduceIte] at hI hkind hnw ⊢
      by_cases hIn : I ≤ ((st.shardOps s tid).length : ℤ)
      · rw [prl_nth_app_left (st.shardOps s tid) (th.makeOperation OpKind.read k v) I h1 hIn] at hkind ⊢
        have hnw' : ∀ I2 : ℤ, 1 ≤ I2 → I2 < I → th.operationKind (listNth (st.shardOps s tid) I2) = OpKind.write → ¬ th.operationKey (listNth (st.shardOps s tid) I2) = th.operationKey (listNth (st.shardOps s tid) I) := by
          intro I2 a b c
          have := hnw I2 a b
          rw [prl_nth_app_left (st.shardOps s tid) (th.makeOperation OpKind.read k v) I2 a (by omega), prl_nth_app_left (st.shardOps s tid) (th.makeOperation OpKind.read k v) I h1 hIn] at this
          exact this c
        exact h_read_value s tid I h1 hIn hkind hnw'
      · have hIe : I = ((st.shardOps s tid).length : ℤ) + 1 := by
          have : ((st.shardOps s tid ++ [th.makeOperation OpKind.read k v]).length : ℤ) = (st.shardOps s tid).length + 1 := by simp
          omega
        subst hIe
        rw [prl_nth_app_last] at hnw ⊢
        have hk' := (hopf OpKind.read k v).2.1
        have hv' := (hopf OpKind.read k v).2.2
        have hnw_old : ∀ I2 : ℤ, 1 ≤ I2 → I2 ≤ ((st.shardOps s tid).length : ℤ) → th.operationKind (listNth (st.shardOps s tid) I2) = OpKind.write → ¬ th.operationKey (listNth (st.shardOps s tid) I2) = k := by
          intro I2 a b c
          have := hnw I2 a (by omega)
          rw [prl_nth_app_left (st.shardOps s tid) (th.makeOperation OpKind.read k v) I2 a b, hk'] at this
          exact this c
        have hcat : st.catalog k = s := by
          have := h_request_key_shard s tid hne hnc
          rw [hkey] at this
          exact this
        have hts : st.snapTs s tid = st.rt tid := h_snap_ts_rt s tid (Or.inl hact)
        have hvw : v = st.ver k (st.rt tid) := by
          first
            | (rw [h_ver_log k (st.rt tid), hcat, hv, hts])
            | (have hnosw : th.snapshotHasWrite (st.snapValues s tid) k = false := by
                 by_contra hsw
                 have hsw' : th.snapshotHasWrite (st.snapValues s tid) k = true := by simpa using hsw
                 obtain ⟨I2, a, b, c, d⟩ := h_snap_write_ops s tid k hsw' (Or.inl hact)
                 exact hnw_old I2 a b c d
               rw [hv]
               exact h_snapshot_value s tid k hact hcat hnosw (by
                 intro i hi hi1 hi2 j hj1 hj2 hki hkj htj htsj hhas
                 by_contra hns
                 exact hc ⟨th.logTxn (listNth (st.log s) i), hi, i, hi1, hi2, j, hj1, hj2, hki, rfl, hkj, htj, htsj, hhas, hns⟩))
        rw [hk', hv']
        exact hvw
    · simp only [if_neg hst] at hI hkind hnw ⊢
      exact h_read_value S T I h1 hI hkind hnw)

@[veil]
theorem ShardTxnCommit_ops_read_ver (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v1.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v1.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v1.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited) χ_rep]
    [ShardTxnCommit_dec_3 :
      veil_delta%
        @MongoDB_v1.ShardTxnCommit._veil_dec_type_3 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0
          ShardTxnCommit_dec_3 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@ops_read_ver ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ops_read_ver, read_value, snap_write_shard, snap_ts_rt, cand_max, log_commit_after_read, committed_entry, prepare_after_read, ops_key_committed, ops_read_stable_prepared]
  intro hsh a ha
  by_cases hc : a = th.noCommitStamp
  · rw [if_pos hc]
    intro mx hmx hst hact hnp hab hSW T I hI1 hI2 hk hno
    have key : (∀ J, st.snapActive s J = true → st.snapTs s J ≤ mx) ∧ (∀ i : ℤ, 1 ≤ i → i ≤ ((st.log s).length : ℤ) → th.logTs (TLA.listNth (st.log s) i) ≤ mx) := by
      rcases hmx with ⟨_, h⟩ | ⟨h, _⟩
      · exact ⟨fun J hJ => h _ (Or.inr ⟨J, by rw [if_pos hJ]⟩), fun i h1 h2 => h _ (Or.inl ⟨i, h1, h2, rfl⟩)⟩
      · exfalso
        obtain ⟨M, hM, hMmax⟩ := h_cand_max s
        obtain ⟨x1, hx1, hlt⟩ := h M (by convert hM)
        have := hMmax x1 (by convert hx1)
        omega
    clear hmx
    have Fa : ∀ J, st.snapActive s J = true → st.rt J < mx + 1 := by
      intro J hJ
      have h1 := key.1 J hJ
      rw [h_snap_ts_rt s J (Or.inl hJ)] at h1
      exact Int.lt_add_one_of_le h1
    have Fc : ∀ J, st.snapCommitted s J = true → st.rt J < mx + 1 := by
      intro J hJ
      obtain ⟨I, h1, h2, h3, h4⟩ := h_committed_entry s J hJ
      have h5 := h_log_commit_after_read s I h1 h2 h4
      rw [h3, h_snap_ts_rt s J (Or.inr hJ)] at h5
      exact Int.lt_add_one_of_le (le_of_lt (lt_of_lt_of_le h5 (key.2 I h1 h2)))
    have Ft : st.rt tid < mx + 1 := Fa tid hact
    by_cases hT : tid = T
    · subst hT
      simp only [if_true, eq_self_iff_true] at hI2 hk hno ⊢
      rw [if_neg]
      · have hlen : (((st.ops tid ++ st.shardOps s tid).length : ℕ) : ℤ) = ((st.ops tid).length : ℤ) + ((st.shardOps s tid).length : ℤ) := by simp
        rw [hlen] at hI2
        by_cases hIL : I ≤ ((st.ops tid).length : ℤ)
        · have e1 := ct_ln_append_left (st.ops tid) (st.shardOps s tid) I hI1 hIL
          have hno' : ∀ I2 : ℤ, 1 ≤ I2 → I2 < I → th.operationKind (TLA.listNth (st.ops tid) I2) = OpKind.write → ¬ th.operationKey (TLA.listNth (st.ops tid) I2) = th.operationKey (TLA.listNth (st.ops tid) I) := by
            intro I2 h1 h2 hw
            have e2 := ct_ln_append_left (st.ops tid) (st.shardOps s tid) I2 h1 (by omega)
            have := hno I2 h1 h2 (by rw [e2]; exact hw)
            rw [e2, e1] at this
            exact this
          rw [e1] at hk ⊢
          exact h_ops_read_ver tid I hI1 hIL hk hno'
        · have hIL' : ((st.ops tid).length : ℤ) < I := by omega
          have hJ1 : 1 ≤ I - ((st.ops tid).length : ℤ) := by omega
          have hJM : I - ((st.ops tid).length : ℤ) ≤ ((st.shardOps s tid).length : ℤ) := by omega
          have e1 := ct_ln_append_right (st.ops tid) (st.shardOps s tid) I hIL' hI2
          have hno' : ∀ I2 : ℤ, 1 ≤ I2 → I2 < I - ((st.ops tid).length : ℤ) → th.operationKind (TLA.listNth (st.shardOps s tid) I2) = OpKind.write → ¬ th.operationKey (TLA.listNth (st.shardOps s tid) I2) = th.operationKey (TLA.listNth (st.shardOps s tid) (I - ((st.ops tid).length : ℤ))) := by
            intro I2 h1 h2 hw
            have e2 := ct_ln_append_right (st.ops tid) (st.shardOps s tid) (I2 + ((st.ops tid).length : ℤ)) (by omega) (by omega)
            have e3 : I2 + ((st.ops tid).length : ℤ) - ((st.ops tid).length : ℤ) = I2 := by omega
            rw [e3] at e2
            have := hno (I2 + ((st.ops tid).length : ℤ)) (by omega) (by omega) (by rw [e2]; exact hw)
            rw [e2, e1] at this
            exact this
          rw [e1] at hk ⊢
          exact h_read_value s tid _ hJ1 hJM hk hno'
      · rintro ⟨_, hle⟩
        exact absurd hle (not_le.mpr Ft)
    · rw [if_neg hT] at hI2 hk hno ⊢
      rw [if_neg]
      · exact h_ops_read_ver T I hI1 hI2 hk hno
      · rintro ⟨hw, hle⟩
        have hcat := h_snap_write_shard s tid _ hw
        have hcom := h_ops_key_committed T I hI1 hI2
        rw [hcat] at hcom
        exact absurd hle (not_le.mpr (Fc T hcom))
  · rw [if_neg hc]
    intro hst hact hprep hab hpts hSW T I hI1 hI2 hk hno
    have Ft : st.rt tid < th.stampValue a := by
      have h := h_prepare_after_read s tid hact hprep
      rw [h_snap_ts_rt s tid (Or.inl hact)] at h
      exact lt_of_lt_of_le h hpts
    by_cases hT : tid = T
    · subst hT
      simp only [if_true, eq_self_iff_true] at hI2 hk hno ⊢
      rw [if_neg]
      · have hlen : (((st.ops tid ++ st.shardOps s tid).length : ℕ) : ℤ) = ((st.ops tid).length : ℤ) + ((st.shardOps s tid).length : ℤ) := by simp
        rw [hlen] at hI2
        by_cases hIL : I ≤ ((st.ops tid).length : ℤ)
        · have e1 := ct_ln_append_left (st.ops tid) (st.shardOps s tid) I hI1 hIL
          have hno' : ∀ I2 : ℤ, 1 ≤ I2 → I2 < I → th.operationKind (TLA.listNth (st.ops tid) I2) = OpKind.write → ¬ th.operationKey (TLA.listNth (st.ops tid) I2) = th.operationKey (TLA.listNth (st.ops tid) I) := by
            intro I2 h1 h2 hw
            have e2 := ct_ln_append_left (st.ops tid) (st.shardOps s tid) I2 h1 (by omega)
            have := hno I2 h1 h2 (by rw [e2]; exact hw)
            rw [e2, e1] at this
            exact this
          rw [e1] at hk ⊢
          exact h_ops_read_ver tid I hI1 hIL hk hno'
        · have hIL' : ((st.ops tid).length : ℤ) < I := by omega
          have hJ1 : 1 ≤ I - ((st.ops tid).length : ℤ) := by omega
          have hJM : I - ((st.ops tid).length : ℤ) ≤ ((st.shardOps s tid).length : ℤ) := by omega
          have e1 := ct_ln_append_right (st.ops tid) (st.shardOps s tid) I hIL' hI2
          have hno' : ∀ I2 : ℤ, 1 ≤ I2 → I2 < I - ((st.ops tid).length : ℤ) → th.operationKind (TLA.listNth (st.shardOps s tid) I2) = OpKind.write → ¬ th.operationKey (TLA.listNth (st.shardOps s tid) I2) = th.operationKey (TLA.listNth (st.shardOps s tid) (I - ((st.ops tid).length : ℤ))) := by
            intro I2 h1 h2 hw
            have e2 := ct_ln_append_right (st.ops tid) (st.shardOps s tid) (I2 + ((st.ops tid).length : ℤ)) (by omega) (by omega)
            have e3 : I2 + ((st.ops tid).length : ℤ) - ((st.ops tid).length : ℤ) = I2 := by omega
            rw [e3] at e2
            have := hno (I2 + ((st.ops tid).length : ℤ)) (by omega) (by omega) (by rw [e2]; exact hw)
            rw [e2, e1] at this
            exact this
          rw [e1] at hk ⊢
          exact h_read_value s tid _ hJ1 hJM hk hno'
      · rintro ⟨_, hle⟩
        exact absurd hle (not_le.mpr Ft)
    · rw [if_neg hT] at hI2 hk hno ⊢
      rw [if_neg]
      · exact h_ops_read_ver T I hI1 hI2 hk hno
      · rintro ⟨hw, hle⟩
        have hcat := h_snap_write_shard s tid _ hw
        have := h_ops_read_stable_prepared T tid I _ hT hI1 hI2 hk rfl (by rw [hcat]; exact hact) (by rw [hcat]; exact hprep) (by rw [hcat]; exact hw)
        rw [hcat] at this
        exact absurd (lt_of_lt_of_le (lt_of_lt_of_le this hpts) hle) (lt_irrefl _)

@[veil]
theorem ShardTxnCommit_cw_entry (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v1.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v1.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v1.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited) χ_rep]
    [ShardTxnCommit_dec_3 :
      veil_delta%
        @MongoDB_v1.ShardTxnCommit._veil_dec_type_3 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0
          ShardTxnCommit_dec_3 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@cw_entry ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [cw_entry, snap_write_shard, msg_undecided, stamp_value, nondurable_no_cw]
  have hsr : ∀ n, th.stampValue (th.timestamped n) = n := by tauto
  have hswd : ∀ (m : snapshotMap) (k : key), FinMap.has k (th.snapshotWrites m) = th.snapshotHasWrite m k := by tauto
  have hcf : ∀ (d : writeMap) (ts : ℤ) (t : txid), th.logKind (th.makeCommit d ts t) = LogKind.commit ∧ th.logTs (th.makeCommit d ts t) = ts ∧ th.logTxn (th.makeCommit d ts t) = t ∧ th.logData (th.makeCommit d ts t) = d := by
    first
      | exact has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      | exact has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      | exact has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdcf : ∀ (d : writeMap) (ts : ℤ) (t : txid) (du : ℤ), th.logKind (th.makeDurableCommit d ts t du) = LogKind.commitDurable ∧ th.logTs (th.makeDurableCommit d ts t du) = ts ∧ th.logTxn (th.makeDurableCommit d ts t du) = t ∧ th.logData (th.makeDurableCommit d ts t du) = d ∧ th.logDurableTs (th.makeDurableCommit d ts t du) = du := by
    first
      | exact has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      | exact has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      | exact has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro hsh a ha
  by_cases hac : a = th.noCommitStamp
  · subst hac
    simp only [if_true]
    intro mx hmx hlt hact hprep hab hwe K T hcwn
    by_cases hA : T = tid ∧ th.snapshotHasWrite (st.snapValues s tid) K = true
    · obtain ⟨hT, hw⟩ := hA
      subst hT
      have hcat : st.catalog K = s := h_snap_write_shard s T K hw
      rw [if_pos hcat.symm]
      refine ⟨(st.log s).length + 1, by omega, by simp, ?_⟩
      rw [cc_append_last]
      have h := hcf (th.snapshotWrites (st.snapValues s T)) (mx + 1) T
      refine ⟨h.2.2.1, ?_, ?_, ?_⟩
      · rw [h.1]; simp
      · rw [h.2.2.2, hswd]; exact hw
      · rw [h.2.1]; simp
    · have hcw : st.cw K T = true := by
        apply hcwn
        intro hT
        by_contra h
        exact hA ⟨hT, by simpa using h⟩
      have hne : ¬ tid = T := by
        intro h
        subst h
        have h0 := h_nondurable_no_cw s tid K ha hact (by simpa using hprep hact)
        rw [h0] at hcw
        exact Bool.noConfusion hcw
      obtain ⟨I, hI1, hI2, hI3, hI4, hI5, hI6⟩ := h_cw_entry K T hcw
      by_cases hsK : s = st.catalog K
      · rw [if_pos hsK]
        rw [← hsK] at hI2 hI3 hI4 hI5 hI6
        refine ⟨I, hI1, by simp; omega, ?_⟩
        rw [cc_append_left _ _ I hI1 hI2]
        refine ⟨hI3, hI4, hI5, ?_⟩
        rw [if_neg hne]; exact hI6
      · rw [if_neg hsK]
        refine ⟨I, hI1, hI2, hI3, hI4, hI5, ?_⟩
        rw [if_neg hne]; exact hI6
  · simp only [hac, if_false]
    intro hlt hact hprep hab hge hwe K T hcwn
    have hd : st.decided tid = true := by
      by_contra hd
      exact hac (h_msg_undecided s tid a ha (by simpa using hd))
    have h1 := h_stamp_value s tid a hd ha
    have hct : th.stampValue a = st.ct tid := by
      by_cases hv : th.timestamped (st.ct tid) = th.noValueTs
      · rw [if_pos hv] at h1; exact absurd h1 hac
      · rw [if_neg hv] at h1; rw [h1]; exact hsr _
    by_cases hA : T = tid ∧ th.snapshotHasWrite (st.snapValues s tid) K = true
    · obtain ⟨hT, hw⟩ := hA
      subst hT
      have hcat : st.catalog K = s := h_snap_write_shard s T K hw
      rw [if_pos hcat.symm]
      refine ⟨(st.log s).length + 1, by omega, by simp, ?_⟩
      rw [cc_append_last]
      have h := hdcf (th.snapshotWrites (st.snapValues s T)) (th.stampValue a) T (th.stampValue a)
      refine ⟨h.2.2.1, ?_, ?_, ?_⟩
      · rw [h.1]; simp
      · rw [h.2.2.2.1, hswd]; exact hw
      · rw [h.2.1]; exact hct
    · have hcw : st.cw K T = true := by
        apply hcwn
        intro hT
        by_contra h
        exact hA ⟨hT, by simpa using h⟩
      obtain ⟨I, hI1, hI2, hI3, hI4, hI5, hI6⟩ := h_cw_entry K T hcw
      by_cases hsK : s = st.catalog K
      · rw [if_pos hsK]
        rw [← hsK] at hI2 hI3 hI4 hI5 hI6
        refine ⟨I, hI1, by simp; omega, ?_⟩
        rw [cc_append_left _ _ I hI1 hI2]
        exact ⟨hI3, hI4, hI5, hI6⟩
      · rw [if_neg hsK]
        exact ⟨I, hI1, hI2, hI3, hI4, hI5, hI6⟩

@[veil]
theorem ShardTxnCommit_snapshot_value (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v1.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v1.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v1.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited) χ_rep]
    [ShardTxnCommit_dec_3 :
      veil_delta%
        @MongoDB_v1.ShardTxnCommit._veil_dec_type_3 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0
          ShardTxnCommit_dec_3 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@snapshot_value ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [snapshot_value, snap_write_shard, snap_ts_rt, cand_max, log_commit_after_read, committed_entry, prepare_after_read, prepared_entry]
  casesm* _ ∧ _
  have hdf := ‹∀ (d : writeMap) (ts : ℤ) (t : txid) (durable : ℤ), th.logKind (th.makeDurableCommit d ts t durable) = LogKind.commitDurable ∧ th.logTs (th.makeDurableCommit d ts t durable) = ts ∧ th.logTxn (th.makeDurableCommit d ts t durable) = t ∧ th.logData (th.makeDurableCommit d ts t durable) = d ∧ th.logDurableTs (th.makeDurableCommit d ts t durable) = durable›
  have hlast := ‹∀ (s : List logEntry) (x : logEntry), TLA.listNth (s ++ [x]) (↑s.length + 1) = x›
  have hdc := ‹∀ (m : snapshotMap) (k : key), FinMap.has k (th.snapshotWrites m) = th.snapshotHasWrite m k›
  intro hsh a ha
  by_cases hc : a = th.noCommitStamp
  · rw [if_pos hc]
    intro mx hmx hst hact hnp hab hSW S T K hne hA hcat hnw hnr
    have key : (∀ J, st.snapActive s J = true → st.snapTs s J ≤ mx) := by
      rcases hmx with ⟨_, h⟩ | ⟨h, _⟩
      · exact fun J hJ => h _ (Or.inr ⟨J, by rw [if_pos hJ]⟩)
      · exfalso
        obtain ⟨M, hM, hMmax⟩ := h_cand_max s
        obtain ⟨x1, hx1, hlt⟩ := h M (by convert hM)
        have := hMmax x1 (by convert hx1)
        omega
    clear hmx
    have Fa : ∀ J, st.snapActive s J = true → st.rt J < mx + 1 := by
      intro J hJ
      have h1 := key J hJ
      rw [h_snap_ts_rt s J (Or.inl hJ)] at h1
      exact Int.lt_add_one_of_le h1
    rw [if_neg]
    · by_cases hS : s = S
      · subst hS
        simp only [if_true, eq_self_iff_true] at hnr
        refine h_snapshot_value s T K hA hcat hnw ?_
        intro x hx0 hx1 hx2 x1 hy1 hy2 hk1 hk2 hk3 hk4 hk5
        refine hnr x ?_ hx1 ?_ x1 hy1 ?_ ?_ ?_ ?_ ?_ ?_
        · rw [ct_ln_append_left _ _ x hx1 hx2]; exact hx0
        · simp only [List.length_append, List.length_singleton]; push_cast; omega
        · simp only [List.length_append, List.length_singleton]; push_cast; omega
        · rw [ct_ln_append_left _ _ x hx1 hx2]; exact hk1
        · rw [ct_ln_append_left _ _ x1 hy1 hy2]; exact hk2
        · rw [ct_ln_append_left _ _ x1 hy1 hy2, ct_ln_append_left _ _ x hx1 hx2]; exact hk3
        · rw [ct_ln_append_left _ _ x1 hy1 hy2]; exact hk4
        · rw [ct_ln_append_left _ _ x1 hy1 hy2]; exact hk5
      · rw [if_neg hS] at hnr
        exact h_snapshot_value S T K hA hcat hnw hnr
    · rintro ⟨hw, hle⟩
      have hSs : s = S := (h_snap_write_shard s tid K hw).symm.trans hcat
      subst hSs
      exact absurd hle (not_le.mpr (Fa T hA))
  · rw [if_neg hc]
    intro hst hact hprep hab hpts hSW S T K hne hA hcat hnw hnr
    rw [if_neg]
    · by_cases hS : s = S
      · subst hS
        simp only [if_true, eq_self_iff_true] at hnr
        refine h_snapshot_value s T K hA hcat hnw ?_
        intro x hx0 hx1 hx2 x1 hy1 hy2 hk1 hk2 hk3 hk4 hk5
        refine hnr x ?_ hx1 ?_ x1 hy1 ?_ ?_ ?_ ?_ ?_ ?_
        · rw [ct_ln_append_left _ _ x hx1 hx2]; exact hx0
        · simp only [List.length_append, List.length_singleton]; push_cast; omega
        · simp only [List.length_append, List.length_singleton]; push_cast; omega
        · rw [ct_ln_append_left _ _ x hx1 hx2]; exact hk1
        · rw [ct_ln_append_left _ _ x1 hy1 hy2]; exact hk2
        · rw [ct_ln_append_left _ _ x1 hy1 hy2, ct_ln_append_left _ _ x hx1 hx2]; exact hk3
        · rw [ct_ln_append_left _ _ x1 hy1 hy2]; exact hk4
        · rw [ct_ln_append_left _ _ x1 hy1 hy2]; exact hk5
      · rw [if_neg hS] at hnr
        exact h_snapshot_value S T K hA hcat hnw hnr
    · rintro ⟨hw, hle⟩
      have hSs : s = S := (h_snap_write_shard s tid K hw).symm.trans hcat
      subst hSs
      simp only [if_true, eq_self_iff_true] at hnr
      obtain ⟨hk1, hk2, hk3, hk4, hk5⟩ := hdf (th.snapshotWrites (st.snapValues s tid)) (th.stampValue a) tid (th.stampValue a)
      generalize th.makeDurableCommit (th.snapshotWrites (st.snapValues s tid)) (th.stampValue a) tid (th.stampValue a) = e at hk1 hk2 hk3 hk4 hk5 hnr
      obtain ⟨xi, hi1, hi2, hi3, hi4⟩ := h_prepared_entry s tid hact hprep
      have hlen : (((st.log s ++ [e]).length : ℕ) : ℤ) = ((st.log s).length : ℤ) + 1 := by simp
      have ex := ct_ln_append_left (st.log s) [e] xi hi1 hi2
      have el := hlast (st.log s) e
      have hne' := hne rfl
      have hfin := hnr xi (by rw [ex, hi3]; exact hne') hi1 (by rw [hlen]; omega) (((st.log s).length : ℤ) + 1) (by omega) (by rw [hlen]) (by rw [ex]; exact hi4) (by rw [el, hk1]; intro h; cases h) (by rw [el, ex, hk3, hi3]) (by rw [el, hk2, h_snap_ts_rt s T (Or.inl hA)]; exact hle) (by rw [el, hk4, hdc]; exact hw)
      rw [hnw] at hfin
      cases hfin

@[veil]
theorem ShardTxnCommit_ver_writer (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v1.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v1.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v1.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited) χ_rep]
    [ShardTxnCommit_dec_3 :
      veil_delta%
        @MongoDB_v1.ShardTxnCommit._veil_dec_type_3 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0
          ShardTxnCommit_dec_3 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@ver_writer ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v1.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v1.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v1.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v1.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v1.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v1.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v1.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v1.proof_inst.timestamps)
          (@_root_.MongoDB_v1.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v1.proof_inst.timestampMembers)
          (@_root_.MongoDB_v1.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v1.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v1.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v1.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v1.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v1.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ver_writer, snap_write_shard, cw_committed, active_not_committed, writer_saw_cw, snap_ts_rt, prepare_after_read, cand_max, nondurable_no_cw, msg_undecided, stamp_value]
  have hsr : ∀ n, th.stampValue (th.timestamped n) = n := by tauto
  intro hsh a ha
  by_cases hac : a = th.noCommitStamp
  · subst hac
    simp only [if_true]
    intro mx hmx hlt hact hprep hab hwe K R
    have hprep' : st.snapPrepared s tid = false := by simpa using hprep hact
    have hcw' : ∀ T, ((T = tid → th.snapshotHasWrite (st.snapValues s tid) K = false) → st.cw K T = true) ↔
        ((T = tid ∧ th.snapshotHasWrite (st.snapValues s tid) K = true) ∨ st.cw K T = true) := by
      intro T
      by_cases h1 : T = tid <;> by_cases h2 : th.snapshotHasWrite (st.snapValues s tid) K = true <;> simp [h1, h2]
    have hnocw : th.snapshotHasWrite (st.snapValues s tid) K = true → ¬ st.cw K tid = true := by
      intro hw hcw
      have hcat : st.catalog K = s := h_snap_write_shard s tid K hw
      have := h_cw_committed K tid hcw
      rw [hcat] at this
      have h0 := h_active_not_committed s tid hact
      rw [h0] at this
      exact Bool.noConfusion this
    have hrt : th.snapshotHasWrite (st.snapValues s tid) K = true → ∀ T, st.cw K T = true → st.ct T ≤ st.rt tid := by
      intro hw T hT
      have hne : ¬ T = tid := by
        intro h; subst h; exact hnocw hw hT
      exact h_writer_saw_cw s tid K T hact hw hT hne
    have hts : st.snapTs s tid ≤ mx := by
      obtain ⟨M, hM1, hM2⟩ := h_cand_max s
      rcases hmx with ⟨_, hb⟩ | ⟨hc, _⟩
      · exact hb _ (Or.inr ⟨tid, by rw [if_pos hact]⟩)
      · exfalso
        have hM3 := hc M (by convert hM1)
        obtain ⟨x1, hx1, hx2⟩ := hM3
        have := hM2 x1 (by convert hx1)
        omega
    have hC : th.snapshotHasWrite (st.snapValues s tid) K = true → st.rt tid < mx + 1 := by
      intro _
      have h2 := h_snap_ts_rt s tid (Or.inl hact)
      rw [← h2]
      exact Int.lt_add_one_of_le hts
    have hct : ∀ T, st.cw K T = true → (fun T => if tid = T then mx + 1 else st.ct T) T = st.ct T := by
      intro T hT
      have hne : ¬ tid = T := by
        intro h
        subst h
        have h0 := h_nondurable_no_cw s tid K ha hact hprep'
        rw [h0] at hT
        exact Bool.noConfusion hT
      show (if tid = T then mx + 1 else st.ct T) = st.ct T
      rw [if_neg hne]
    exact cc_ver_step tid th.noVersion th.txnVersion (th.snapshotHasWrite (st.snapValues s tid) K = true) (mx + 1) (st.rt tid) R
      (fun T => st.cw K T = true) (fun T => ((T = tid → th.snapshotHasWrite (st.snapValues s tid) K = false) → st.cw K T = true))
      st.ct (fun T => if tid = T then mx + 1 else st.ct T) (st.ver K R) _
      hcw' hct (fun _ => by simp) hnocw hrt hC (fun h => by rw [if_pos h]) (fun h => by rw [if_neg h]) (h_ver_writer K R)
  · simp only [hac, if_false]
    intro hlt hact hprep hab hge hwe K R
    have hd : st.decided tid = true := by
      by_contra hd
      exact hac (h_msg_undecided s tid a ha (by simpa using hd))
    have h1 := h_stamp_value s tid a hd ha
    have hct0 : th.stampValue a = st.ct tid := by
      by_cases hv : th.timestamped (st.ct tid) = th.noValueTs
      · rw [if_pos hv] at h1; exact absurd h1 hac
      · rw [if_neg hv] at h1; rw [h1]; exact hsr _
    have hcw' : ∀ T, ((T = tid → th.snapshotHasWrite (st.snapValues s tid) K = false) → st.cw K T = true) ↔
        ((T = tid ∧ th.snapshotHasWrite (st.snapValues s tid) K = true) ∨ st.cw K T = true) := by
      intro T
      by_cases h1 : T = tid <;> by_cases h2 : th.snapshotHasWrite (st.snapValues s tid) K = true <;> simp [h1, h2]
    have hnocw : th.snapshotHasWrite (st.snapValues s tid) K = true → ¬ st.cw K tid = true := by
      intro hw hcw
      have hcat : st.catalog K = s := h_snap_write_shard s tid K hw
      have := h_cw_committed K tid hcw
      rw [hcat] at this
      have h0 := h_active_not_committed s tid hact
      rw [h0] at this
      exact Bool.noConfusion this
    have hrt : th.snapshotHasWrite (st.snapValues s tid) K = true → ∀ T, st.cw K T = true → st.ct T ≤ st.rt tid := by
      intro hw T hT
      have hne : ¬ T = tid := by
        intro h; subst h; exact hnocw hw hT
      exact h_writer_saw_cw s tid K T hact hw hT hne
    have hC : th.snapshotHasWrite (st.snapValues s tid) K = true → st.rt tid < th.stampValue a := by
      intro _
      have h2 := h_snap_ts_rt s tid (Or.inl hact)
      have h3 := h_prepare_after_read s tid hact hprep
      rw [← h2]
      exact lt_of_lt_of_le h3 hge
    exact cc_ver_step tid th.noVersion th.txnVersion (th.snapshotHasWrite (st.snapValues s tid) K = true) (th.stampValue a) (st.rt tid) R
      (fun T => st.cw K T = true) (fun T => ((T = tid → th.snapshotHasWrite (st.snapValues s tid) K = false) → st.cw K T = true))
      st.ct st.ct (st.ver K R) _
      hcw' (fun _ _ => rfl) (fun _ => hct0.symm) hnocw hrt hC (fun h => by rw [if_pos h]) (fun h => by rw [if_neg h]) (h_ver_writer K R)
end InVeilProofs

#shrink_vc_premises "results/TLAPS-Bench/proofs/mongodb-distributed-transactions-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end MongoDB_v1
