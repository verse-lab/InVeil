import results.ablation.«premise-selection».proofs.«mongodb-distributed-transactions-premises-off».Original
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

veil module MongoDB_v3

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

-- ghost history: read ts and commit ts per txn, completed txns in completion order,
-- and the offset of each shard's block inside ops tid
function gRt : txid → Int
function gCt : txid → Int
individual gDone : txnOrder
function gOff : shard → txid → Int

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
  gRt T := (0 : Int)
  gCt T := (0 : Int)
  gDone := TSeq.empty
  gOff S T := (0 : Int)
}

action RouterTxnStart (r : router) (tid : txid) {
  let picked : { ts : Int // FinSet.mem ts allowedTimestamps } :| True
  let readTs := picked.val
  require ∀ other, rTxnReadTs other tid = noCommitStamp

  rTxnReadTs r tid := if timestamped readTs = noValueTs then noCommitStamp else timestamped readTs
  gRt tid := readTs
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

  let mx : Int :| (∀ i : Int, 1 ≤ i → i ≤ TSeq.len (log s) → logTs (TSeq.nth (log s) i) ≤ mx) ∧
    (∀ t : txid, snapActive s t → snapTs s t ≤ mx)
  let prepareTs : Int := mx + 1

  require prepareTs > stableTs s
  require snapActive s tid
  require ¬ snapPrepared s tid
  require ¬ snapAborted s tid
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
    let mx : Int :| (∀ i : Int, 1 ≤ i → i ≤ TSeq.len (log s) → logTs (TSeq.nth (log s) i) ≤ mx) ∧
      (∀ t : txid, snapActive s t → snapTs s t ≤ mx)
    let commitTs : Int := mx + 1

    require commitTs > stableTs s
    require snapActive s tid
    require ¬ (snapActive s tid ∧ snapPrepared s tid)
    require ¬ snapAborted s tid
    log s := TSeq.append (log s) (makeCommit commitData commitTs tid)
    gCt tid := commitTs
  else
    let commitTs : Int := stampValue c

    require commitTs > stableTs s
    require snapActive s tid
    require snapActive s tid ∧ snapPrepared s tid
    require ¬ snapAborted s tid
    require commitTs ≥ snapPrepareTs s tid
    log s := TSeq.append (log s) (makeDurableCommit commitData commitTs tid commitTs)
    gCt tid := commitTs
  commitMessages s tid := FinSet.remove c (commitMessages s tid)
  shardTxns s tid := false
  shardPreparedTxns s tid := false
  shardTxnReqs s tid := TSeq.empty
  if TSeq.len (ops tid) = (0 : Int) ∧ (0 : Int) < TSeq.len (shardOps s tid) then
    gDone := TSeq.append gDone tid
  gOff s tid := TSeq.len (ops tid)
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

-- read timestamps come from the finite set allowedTimestamps
invariant [router_ts_allowed] ∀ R T, rTxnReadTs R T ≠ noCommitStamp → Timestamps (stampValue (rTxnReadTs R T))
invariant [req_ts_allowed] ∀ S T I, (1 : Int) ≤ I → I ≤ TSeq.len (shardTxnReqs S T) →
  ¬ isCoordEntry (TSeq.nth (shardTxnReqs S T) I) → Timestamps (reqReadTs (TSeq.nth (shardTxnReqs S T) I))
invariant [active_ts_allowed] ∀ S T, snapActive S T → Timestamps (snapTs S T)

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

-- lemma module LRP_char
section
theorem lrp_char {V : Type} (f : ℤ → V) (noV : V) (hit : ℤ → Prop) (val : ℤ → V) (len : ℤ)
    (h0 : f 0 = noV)
    (hhit : ∀ i, 1 ≤ i → i ≤ len → hit i → f i = val i)
    (hmiss : ∀ i, 1 ≤ i → i ≤ len → ¬ hit i → f i = f (i - 1)) :
    ∀ n, 0 ≤ n → n ≤ len →
      ((∀ i, 1 ≤ i → i ≤ n → ¬ hit i) ∧ f n = noV) ∨
      (∃ m, 1 ≤ m ∧ m ≤ n ∧ hit m ∧ f n = val m ∧ ∀ i, m < i → i ≤ n → ¬ hit i) := by
  have key : ∀ k : ℕ, (k : ℤ) ≤ len →
      ((∀ i, 1 ≤ i → i ≤ (k : ℤ) → ¬ hit i) ∧ f k = noV) ∨
      (∃ m, 1 ≤ m ∧ m ≤ (k : ℤ) ∧ hit m ∧ f k = val m ∧ ∀ i, m < i → i ≤ (k : ℤ) → ¬ hit i) := by
    intro k
    induction k with
    | zero =>
      intro _
      left
      exact ⟨fun i h1 h2 => by omega, by simpa using h0⟩
    | succ k ih =>
      intro hk
      have hk' : (k : ℤ) ≤ len := by omega
      by_cases hh : hit ((k : ℤ) + 1)
      · right
        refine ⟨(k : ℤ) + 1, by omega, by omega, hh, ?_, fun i h1 h2 => by omega⟩
        have := hhit ((k : ℤ) + 1) (by omega) (by omega) hh
        simpa using this
      · have hf : f ((k + 1 : ℕ) : ℤ) = f k := by
          have := hmiss ((k : ℤ) + 1) (by omega) (by omega) hh
          simpa using this
        rcases ih hk' with ⟨hn, hv⟩ | ⟨m, hm1, hm2, hmh, hmv, hmn⟩
        · left
          refine ⟨fun i h1 h2 => ?_, by rw [hf, hv]⟩
          by_cases h : i ≤ (k : ℤ)
          · exact hn i h1 h
          · have : i = (k : ℤ) + 1 := by omega
            rw [this]; exact hh
        · right
          refine ⟨m, hm1, by omega, hmh, by rw [hf, hmv], fun i h1 h2 => ?_⟩
          by_cases h : i ≤ (k : ℤ)
          · exact hmn i h1 h
          · have : i = (k : ℤ) + 1 := by omega
            rw [this]; exact hh
  intro n hn hnl
  have := key n.toNat (by omega)
  rwa [Int.toNat_of_nonneg hn] at this

theorem lrp_last_hit {V : Type} (f : ℤ → V) (noV : V) (hit : ℤ → Prop) (val : ℤ → V) (len : ℤ)
    (h0 : f 0 = noV)
    (hhit : ∀ i, 1 ≤ i → i ≤ len → hit i → f i = val i)
    (hmiss : ∀ i, 1 ≤ i → i ≤ len → ¬ hit i → f i = f (i - 1))
    (hlen : 0 ≤ len) (hne : f len ≠ noV) :
    ∃ m, 1 ≤ m ∧ m ≤ len ∧ hit m ∧ f len = val m ∧ ∀ i, m < i → i ≤ len → ¬ hit i := by
  rcases lrp_char f noV hit val len h0 hhit hmiss len hlen (le_refl _) with ⟨_, h⟩ | h
  · exact absurd h hne
  · exact h

theorem lrp_some_hit {V : Type} (f : ℤ → V) (noV : V) (hit : ℤ → Prop) (val : ℤ → V) (len : ℤ)
    (h0 : f 0 = noV)
    (hhit : ∀ i, 1 ≤ i → i ≤ len → hit i → f i = val i)
    (hmiss : ∀ i, 1 ≤ i → i ≤ len → ¬ hit i → f i = f (i - 1))
    (j : ℤ) (hj1 : 1 ≤ j) (hj2 : j ≤ len) (hj : hit j) :
    ∃ m, 1 ≤ m ∧ m ≤ len ∧ j ≤ m ∧ hit m ∧ f len = val m ∧ ∀ i, m < i → i ≤ len → ¬ hit i := by
  rcases lrp_char f noV hit val len h0 hhit hmiss len (by omega) (le_refl _) with ⟨hn, _⟩ | ⟨m, h1, h2, h3, h4, h5⟩
  · exact absurd hj (hn j hj1 hj2)
  · refine ⟨m, h1, h2, ?_, h3, h4, h5⟩
    by_contra hc
    exact h5 j (by omega) hj2 hj
end

-- lemma module SI_list
section
theorem SI_len_pos {α : Type} (l : List α) : 0 < l.length ↔ ¬ l = [] := by
  cases l <;> simp

theorem SI_int_idx (i n : ℤ) (h1 : 1 ≤ i) (h2 : i ≤ n) : ∃ k : ℕ, i = (k : ℤ) + 1 ∧ (k : ℤ) < n := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i - 1 by omega)
  exact ⟨k, by omega, by omega⟩

theorem SI_nth_succ {α : Type} [Inhabited α] (l : List α) (k : ℕ) (h : k < l.length) :
    TLA.listNth l ((k : ℤ) + 1) = l[k] := by
  rw [TLA.listNth_of_pos l (show (1:ℤ) ≤ (k:ℤ) + 1 by omega)]
  have e : ((k : ℤ) + 1 - 1).toNat = k := by omega
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem SI_mem_iff {α : Type} [Inhabited α] (l : List α) (t : α) :
    t ∈ l ↔ ∃ i : ℤ, 1 ≤ i ∧ i ≤ (l.length : ℤ) ∧ TLA.listNth l i = t := by
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 h
    exact ⟨(k : ℤ) + 1, by omega, by omega, SI_nth_succ l k hk⟩
  · rintro ⟨i, h1, h2, rfl⟩
    obtain ⟨k, rfl, hk⟩ := SI_int_idx i _ h1 h2
    rw [SI_nth_succ l k (by omega)]
    simp

theorem SI_nodup_inj {α : Type} [Inhabited α] (l : List α) (hl : l.Nodup) :
    ∀ i j : ℤ, 1 ≤ i → i ≤ (l.length : ℤ) → 1 ≤ j → j ≤ (l.length : ℤ) →
      TLA.listNth l i = TLA.listNth l j → i = j := by
  intro i j h1 h2 h3 h4 heq
  obtain ⟨a, rfl, ha⟩ := SI_int_idx i _ h1 h2
  obtain ⟨b, rfl, hb⟩ := SI_int_idx j _ h3 h4
  rw [SI_nth_succ l a (by omega), SI_nth_succ l b (by omega)] at heq
  have := (List.Nodup.getElem_inj_iff hl).1 heq
  omega

theorem SI_inj_nodup {α : Type} [Inhabited α] (l : List α)
    (h : ∀ i j : ℤ, 1 ≤ i → i ≤ (l.length : ℤ) → 1 ≤ j → j ≤ (l.length : ℤ) →
      TLA.listNth l i = TLA.listNth l j → i = j) :
    l.Nodup := by
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab heq
  have := h ((a:ℤ)+1) ((b:ℤ)+1) (by omega) (by omega) (by omega) (by omega)
    (by rw [SI_nth_succ l a ha, SI_nth_succ l b hb]; exact heq)
  omega

theorem SI_pairwise_mono {α : Type} [Inhabited α] (l : List α) (g : α → ℤ)
    (hs : l.Pairwise (fun a b => g a ≤ g b)) :
    ∀ i j : ℤ, 1 ≤ i → i ≤ j → j ≤ (l.length : ℤ) → g (TLA.listNth l i) ≤ g (TLA.listNth l j) := by
  intro i j h1 h2 h3
  obtain ⟨a, rfl, ha⟩ := SI_int_idx i (l.length : ℤ) h1 (by omega)
  obtain ⟨b, rfl, hb⟩ := SI_int_idx j (l.length : ℤ) (by omega) h3
  rw [SI_nth_succ l a (by omega), SI_nth_succ l b (by omega)]
  rcases Nat.lt_or_ge a b with hab | hab
  · exact List.pairwise_iff_getElem.1 hs a b (by omega) (by omega) hab
  · have : a = b := by omega
    subst this
    exact le_refl _

theorem SI_sorted_perm {α : Type} (l : List α) (g : α → ℤ) :
    ∃ s : List α, s.Perm l ∧ s.Pairwise (fun a b => g a ≤ g b) := by
  refine ⟨l.mergeSort (fun a b => decide (g a ≤ g b)), List.mergeSort_perm _ _, ?_⟩
  have := List.pairwise_mergeSort (le := fun a b => decide (g a ≤ g b))
    (by intro a b c h1 h2; simp at h1 h2 ⊢; omega)
    (by intro a b; simp; omega) l
  exact this.imp (fun h => of_decide_eq_true h)

theorem SI_exists_max_aux (P : ℤ → Prop) (lo : ℤ) : ∀ (k : ℕ) (hi : ℤ), hi = lo + k →
    (∃ x, lo ≤ x ∧ x ≤ hi ∧ P x) →
    ∃ m, lo ≤ m ∧ m ≤ hi ∧ P m ∧ ∀ y, lo ≤ y → y ≤ hi → P y → y ≤ m := by
  intro k
  induction k with
  | zero =>
    rintro hi hhi ⟨x, h1, h2, hx⟩
    exact ⟨x, h1, h2, hx, fun y hy1 hy2 _ => by omega⟩
  | succ k ih =>
    rintro hi hhi ⟨x, h1, h2, hx⟩
    by_cases hP : P hi
    · exact ⟨hi, by omega, le_refl _, hP, fun y _ hy _ => hy⟩
    · have hx' : x ≤ hi - 1 := by
        by_contra hcon
        have hxe : x = hi := by omega
        rw [hxe] at hx
        exact hP hx
      obtain ⟨m, hm1, hm2, hm, hmax⟩ := ih (hi - 1) (by omega) ⟨x, h1, hx', hx⟩
      refine ⟨m, hm1, by omega, hm, fun y hy1 hy2 hy => ?_⟩
      have hne : y ≠ hi := by
        intro h
        rw [h] at hy
        exact hP hy
      exact hmax y hy1 (by omega) hy

theorem SI_exists_max (P : ℤ → Prop) (lo hi : ℤ) (h : ∃ x, lo ≤ x ∧ x ≤ hi ∧ P x) :
    ∃ m, lo ≤ m ∧ m ≤ hi ∧ P m ∧ ∀ y, lo ≤ y → y ≤ hi → P y → y ≤ m := by
  obtain ⟨x, h1, h2, hx⟩ := h
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ hi - lo by omega)
  exact SI_exists_max_aux P lo k hi (by omega) ⟨x, h1, h2, hx⟩

theorem SI_cut_exists_aux (g : ℤ → ℤ) (r : ℤ) : ∀ (n : ℕ),
    (∀ i j : ℤ, 1 ≤ i → i ≤ j → j ≤ n → g i ≤ g j) →
    ∃ c : ℤ, 0 ≤ c ∧ c ≤ n ∧ ∀ i : ℤ, 1 ≤ i → i ≤ n → (i ≤ c ↔ g i ≤ r) := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨0, le_refl _, by omega, fun i h1 h2 => by exfalso; omega⟩
  | succ n ih =>
    intro hmono
    obtain ⟨c, hc0, hcn, hc⟩ := ih (fun i j h1 h2 h3 => hmono i j h1 h2 (by omega))
    by_cases hlast : g ((n:ℤ) + 1) ≤ r
    · refine ⟨(n:ℤ) + 1, by omega, by omega, fun i h1 h2 => ⟨fun _ => ?_, fun _ => by omega⟩⟩
      exact le_trans (hmono i ((n:ℤ) + 1) h1 (by omega) (by omega)) hlast
    · refine ⟨c, hc0, by omega, fun i h1 h2 => ?_⟩
      by_cases hin : i ≤ n
      · exact hc i h1 hin
      · have hi : i = (n:ℤ) + 1 := by omega
        rw [hi]
        constructor
        · intro h; omega
        · intro h; exact absurd h hlast

theorem SI_cut_exists (g : ℤ → ℤ) (r n : ℤ) (h0 : 0 ≤ n)
    (hmono : ∀ i j : ℤ, 1 ≤ i → i ≤ j → j ≤ n → g i ≤ g j) :
    ∃ c : ℤ, 0 ≤ c ∧ c ≤ n ∧ ∀ i : ℤ, 1 ≤ i → i ≤ n → (i ≤ c ↔ g i ≤ r) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  exact SI_cut_exists_aux g r m hmono
end

-- lemma module SI_core
section
theorem SI_core {τ Op Ky Vv Kd : Type} {iO : Inhabited Op}
    (ops : τ → List Op) (gRt gCt : τ → ℤ) (kind : Op → Kd) (W Rd : Kd)
    (okey : Op → Ky) (oval : Op → Vv) (noV : Vv) (tv : τ → Vv)
    (f : ℤ → τ) (n : ℤ)
    (hinj : ∀ i j : ℤ, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → f i = f j → i = j)
    (hmem : ∀ t, ¬ ops t = [] ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ f i = t)
    (hmono : ∀ i j : ℤ, 1 ≤ i → i ≤ j → j ≤ n → gCt (f i) ≤ gCt (f j))
    (hvc : ∀ v, v = noV ∨ ∃ t, tv t = v)
    (h_done_ct : ∀ (T : τ), 0 < (ops T).length → gRt T < gCt T)
    (h_ww : ∀ (T1 T2 : τ) (k : Ky), ¬T1 = T2 → ∀ (x : ℤ), 1 ≤ x → x ≤ ((ops T1).length : ℤ) →
      kind (TLA.listNth (ops T1) x) = W → okey (TLA.listNth (ops T1) x) = k → ∀ (x : ℤ), 1 ≤ x →
      x ≤ ((ops T2).length : ℤ) → kind (TLA.listNth (ops T2) x) = W → okey (TLA.listNth (ops T2) x) = k →
      gCt T1 ≤ gRt T2 ∨ gCt T2 ≤ gRt T1)
    (h_local_read : ∀ (T : τ) (I J : ℤ), 1 ≤ I → I ≤ ((ops T).length : ℤ) → 1 ≤ J → J < I →
      kind (TLA.listNth (ops T) I) = Rd → kind (TLA.listNth (ops T) J) = W →
      okey (TLA.listNth (ops T) J) = okey (TLA.listNth (ops T) I) → oval (TLA.listNth (ops T) I) = tv T)
    (h_write_value : ∀ (T : τ) (I : ℤ), 1 ≤ I → I ≤ ((ops T).length : ℤ) →
      kind (TLA.listNth (ops T) I) = W → oval (TLA.listNth (ops T) I) = tv T)
    (h_read_visible : ∀ (T : τ) (I : ℤ) (T2 : τ), 1 ≤ I → I ≤ ((ops T).length : ℤ) →
      kind (TLA.listNth (ops T) I) = Rd →
      (∀ (J : ℤ), 1 ≤ J → J < I → kind (TLA.listNth (ops T) J) = W →
        ¬okey (TLA.listNth (ops T) J) = okey (TLA.listNth (ops T) I)) →
      oval (TLA.listNth (ops T) I) = tv T2 →
      (∃ i, 1 ≤ i ∧ i ≤ ((ops T2).length : ℤ) ∧ kind (TLA.listNth (ops T2) i) = W ∧
        okey (TLA.listNth (ops T2) i) = okey (TLA.listNth (ops T) I)) ∧ gCt T2 ≤ gRt T)
    (h_read_latest : ∀ (T : τ) (I : ℤ) (T3 : τ), 1 ≤ I → I ≤ ((ops T).length : ℤ) →
      kind (TLA.listNth (ops T) I) = Rd →
      (∀ (J : ℤ), 1 ≤ J → J < I → kind (TLA.listNth (ops T) J) = W →
        ¬okey (TLA.listNth (ops T) J) = okey (TLA.listNth (ops T) I)) →
      ∀ (x : ℤ), 1 ≤ x → x ≤ ((ops T3).length : ℤ) → kind (TLA.listNth (ops T3) x) = W →
      okey (TLA.listNth (ops T3) x) = okey (TLA.listNth (ops T) I) → gCt T3 ≤ gRt T →
      ¬oval (TLA.listNth (ops T) I) = noV ∧ ∀ (T2 : τ), oval (TLA.listNth (ops T) I) = tv T2 → gCt T3 ≤ gCt T2) :
    ∀ (j : ℤ), 1 ≤ j → j ≤ n → ∃ cut, 0 ≤ cut ∧ cut ≤ j - 1 ∧
      (∀ (i : ℤ), 1 ≤ i → i ≤ ((ops (f j)).length : ℤ) → kind (TLA.listNth (ops (f j)) i) = Rd →
        (∃ j_1, 1 ≤ j_1 ∧ j_1 ≤ ((ops (f j)).length : ℤ) ∧
          (j_1 ≤ i - 1 ∧ (kind (TLA.listNth (ops (f j)) j_1) = W ∧
              okey (TLA.listNth (ops (f j)) j_1) = okey (TLA.listNth (ops (f j)) i)) ∧
            ∀ (j_2 : ℤ), 1 ≤ j_2 → j_2 ≤ ((ops (f j)).length : ℤ) → j_2 ≤ i - 1 →
              kind (TLA.listNth (ops (f j)) j_2) = W →
              okey (TLA.listNth (ops (f j)) j_2) = okey (TLA.listNth (ops (f j)) i) → j_2 ≤ j_1) ∧
          oval (TLA.listNth (ops (f j)) i) = oval (TLA.listNth (ops (f j)) j_1)) ∨
        (∀ (x : ℤ), 1 ≤ x → x ≤ ((ops (f j)).length : ℤ) → x < i → kind (TLA.listNth (ops (f j)) x) = W →
            ¬okey (TLA.listNth (ops (f j)) x) = okey (TLA.listNth (ops (f j)) i)) ∧
          ((∀ (x : ℤ), 1 ≤ x → x ≤ cut → ∀ (x_1 : ℤ), 1 ≤ x_1 → x_1 ≤ ((ops (f x)).length : ℤ) →
                kind (TLA.listNth (ops (f x)) x_1) = W →
                ¬okey (TLA.listNth (ops (f x)) x_1) = okey (TLA.listNth (ops (f j)) i)) ∧
              oval (TLA.listNth (ops (f j)) i) = noV ∨
            ∃ j_1, 1 ≤ j_1 ∧ j_1 ≤ cut ∧
              (∀ (other : ℤ), 1 ≤ other → other ≤ cut → ∀ (x : ℤ), 1 ≤ x →
                x ≤ ((ops (f other)).length : ℤ) → kind (TLA.listNth (ops (f other)) x) = W →
                okey (TLA.listNth (ops (f other)) x) = okey (TLA.listNth (ops (f j)) i) → other ≤ j_1) ∧
              ∃ i_1, 1 ≤ i_1 ∧ i_1 ≤ ((ops (f j_1)).length : ℤ) ∧
                (i_1 ≤ ((ops (f j_1)).length : ℤ) ∧
                  (kind (TLA.listNth (ops (f j_1)) i_1) = W ∧
                    okey (TLA.listNth (ops (f j_1)) i_1) = okey (TLA.listNth (ops (f j)) i)) ∧
                  ∀ (j_2 : ℤ), 1 ≤ j_2 → j_2 ≤ ((ops (f j_1)).length : ℤ) →
                    kind (TLA.listNth (ops (f j_1)) j_2) = W →
                    okey (TLA.listNth (ops (f j_1)) j_2) = okey (TLA.listNth (ops (f j)) i) → j_2 ≤ i_1) ∧
                oval (TLA.listNth (ops (f j)) i) = oval (TLA.listNth (ops (f j_1)) i_1))) ∧
      ∀ (earlier : ℤ), cut + 1 ≤ earlier → earlier ≤ j - 1 → ∀ (k : Ky) (x : ℤ), 1 ≤ x →
        x ≤ ((ops (f earlier)).length : ℤ) → kind (TLA.listNth (ops (f earlier)) x) = W →
        okey (TLA.listNth (ops (f earlier)) x) = k → ∀ (x : ℤ), 1 ≤ x → x ≤ ((ops (f j)).length : ℤ) →
        kind (TLA.listNth (ops (f j)) x) = W → ¬okey (TLA.listNth (ops (f j)) x) = k := by
  intro j hj1 hjn
  have hct : ∀ p, 1 ≤ p → p ≤ n → gRt (f p) < gCt (f p) := fun p h1 h2 =>
    h_done_ct _ ((SI_len_pos _).2 ((hmem _).2 ⟨p, h1, h2, rfl⟩))
  obtain ⟨c, hc0, hcn, hc⟩ := SI_cut_exists (fun i => gCt (f i)) (gRt (f j)) n (by omega) hmono
  have hc' : ∀ i, 1 ≤ i → i ≤ n → (i ≤ c ↔ gCt (f i) ≤ gRt (f j)) := hc
  have hcj : c ≤ j - 1 := by
    by_contra hcon
    have h1 := (hc' j hj1 hjn).1 (by omega)
    have h2 := hct j hj1 hjn
    omega
  refine ⟨c, hc0, hcj, ?_, ?_⟩
  · intro i hi1 hi2 hkind
    by_cases hA : ∃ J, 1 ≤ J ∧ J ≤ i - 1 ∧ (kind (TLA.listNth (ops (f j)) J) = W ∧
        okey (TLA.listNth (ops (f j)) J) = okey (TLA.listNth (ops (f j)) i))
    · left
      obtain ⟨J, hJ1, hJ2, ⟨hJk, hJkey⟩, hJmax⟩ := SI_exists_max (fun J => kind (TLA.listNth (ops (f j)) J) = W ∧
        okey (TLA.listNth (ops (f j)) J) = okey (TLA.listNth (ops (f j)) i)) 1 (i - 1) hA
      refine ⟨J, hJ1, by omega, ⟨hJ2, ⟨hJk, hJkey⟩, fun j2 h1 _ h3 hk hkey => hJmax j2 h1 h3 ⟨hk, hkey⟩⟩, ?_⟩
      rw [h_local_read (f j) i J hi1 hi2 hJ1 (by omega) hkind hJk hJkey,
        h_write_value (f j) J hJ1 (by omega) hJk]
    · right
      have hnoloc : ∀ J, 1 ≤ J → J < i → kind (TLA.listNth (ops (f j)) J) = W →
          ¬ okey (TLA.listNth (ops (f j)) J) = okey (TLA.listNth (ops (f j)) i) :=
        fun J h1 h2 hk hkey => hA ⟨J, h1, by omega, hk, hkey⟩
      refine ⟨fun x h1 _ h3 hk => hnoloc x h1 h3 hk, ?_⟩
      rcases hvc (oval (TLA.listNth (ops (f j)) i)) with hv | ⟨T2, hT2⟩
      · left
        refine ⟨fun x hx1 hx2 x1 h1 h2 hk hkey => ?_, hv⟩
        have hle : gCt (f x) ≤ gRt (f j) := (hc' x hx1 (by omega)).1 hx2
        exact (h_read_latest (f j) i (f x) hi1 hi2 hkind hnoloc x1 h1 h2 hk hkey hle).1 hv
      · right
        obtain ⟨⟨i2, hi21, hi22, hi2k, hi2key⟩, hT2le⟩ :=
          h_read_visible (f j) i T2 hi1 hi2 hkind hnoloc hT2.symm
        have hT2ne : ¬ ops T2 = [] := (SI_len_pos _).1 (by omega)
        obtain ⟨p, hp1, hp2, hpT⟩ := (hmem T2).1 hT2ne
        subst hpT
        have hpc : p ≤ c := (hc' p hp1 hp2).2 hT2le
        refine ⟨p, hp1, hpc, ?_, ?_⟩
        · intro other ho1 ho2 x hx1 hx2 hk hkey
          by_contra hlt
          have hle := (hc' other ho1 (by omega)).1 ho2
          have h3 := (h_read_latest (f j) i (f other) hi1 hi2 hkind hnoloc x hx1 hx2 hk hkey hle).2 (f p) hT2.symm
          have hm := hmono p other hp1 (by omega) (by omega)
          have hne : ¬ f other = f p := fun h => by
            have := hinj other p ho1 (by omega) hp1 hp2 h
            omega
          rcases h_ww (f other) (f p) _ hne x hx1 hx2 hk hkey i2 hi21 hi22 hi2k hi2key with h | h
          · have := hct p hp1 hp2
            omega
          · have := hct other ho1 (by omega)
            omega
        · obtain ⟨m, hm1, hm2, ⟨hmk, hmkey⟩, hmmax⟩ := SI_exists_max
            (fun y => kind (TLA.listNth (ops (f p)) y) = W ∧
              okey (TLA.listNth (ops (f p)) y) = okey (TLA.listNth (ops (f j)) i))
            1 ((ops (f p)).length : ℤ) ⟨i2, hi21, hi22, hi2k, hi2key⟩
          refine ⟨m, hm1, hm2, ⟨hm2, ⟨hmk, hmkey⟩, fun j2 h1 h2 hk hkey => hmmax j2 h1 h2 ⟨hk, hkey⟩⟩, ?_⟩
          rw [h_write_value (f p) m hm1 hm2 hmk]
          exact hT2.symm
  · intro e he1 he2 k x hx1 hx2 hk hkey y hy1 hy2 hyk hykey
    have hne : ¬ f e = f j := fun h => by
      have := hinj e j (by omega) (by omega) hj1 hjn h
      omega
    rcases h_ww (f e) (f j) k hne x hx1 hx2 hk hkey y hy1 hy2 hyk hykey with h | h
    · have := (hc' e (by omega) (by omega)).2 h
      omega
    · have := hct e (by omega) (by omega)
      have := hmono e j (by omega) (by omega) hjn
      omega
end

-- lemma module SI_main
section
theorem SI_main {τ Op Ky Vv Kd : Type} {iT : Inhabited τ} {iO : Inhabited Op}
    {ops : τ → List Op} {gRt gCt : τ → ℤ} {gDone : List τ} {kind : Op → Kd} {W Rd : Kd}
    {okey : Op → Ky} {oval : Op → Vv} {noV : Vv} {tv : τ → Vv}
    (hvc : ∀ v, v = noV ∨ ∃ t, tv t = v)
    (h_done_has_ops : ∀ (T : τ), 0 < (ops T).length ↔
      ∃ I, 1 ≤ I ∧ I ≤ (gDone.length : ℤ) ∧ TLA.listNth gDone I = T)
    (h_done_nodup : ∀ (I J : ℤ), 1 ≤ I → I ≤ (gDone.length : ℤ) → 1 ≤ J → J ≤ (gDone.length : ℤ) →
      TLA.listNth gDone I = TLA.listNth gDone J → I = J)
    (h_done_ct : ∀ (T : τ), 0 < (ops T).length → gRt T < gCt T)
    (h_ww : ∀ (T1 T2 : τ) (k : Ky), ¬T1 = T2 → ∀ (x : ℤ), 1 ≤ x → x ≤ ((ops T1).length : ℤ) →
      kind (TLA.listNth (ops T1) x) = W → okey (TLA.listNth (ops T1) x) = k → ∀ (x : ℤ), 1 ≤ x →
      x ≤ ((ops T2).length : ℤ) → kind (TLA.listNth (ops T2) x) = W → okey (TLA.listNth (ops T2) x) = k →
      gCt T1 ≤ gRt T2 ∨ gCt T2 ≤ gRt T1)
    (h_local_read : ∀ (T : τ) (I J : ℤ), 1 ≤ I → I ≤ ((ops T).length : ℤ) → 1 ≤ J → J < I →
      kind (TLA.listNth (ops T) I) = Rd → kind (TLA.listNth (ops T) J) = W →
      okey (TLA.listNth (ops T) J) = okey (TLA.listNth (ops T) I) → oval (TLA.listNth (ops T) I) = tv T)
    (h_write_value : ∀ (T : τ) (I : ℤ), 1 ≤ I → I ≤ ((ops T).length : ℤ) →
      kind (TLA.listNth (ops T) I) = W → oval (TLA.listNth (ops T) I) = tv T)
    (h_read_visible : ∀ (T : τ) (I : ℤ) (T2 : τ), 1 ≤ I → I ≤ ((ops T).length : ℤ) →
      kind (TLA.listNth (ops T) I) = Rd →
      (∀ (J : ℤ), 1 ≤ J → J < I → kind (TLA.listNth (ops T) J) = W →
        ¬okey (TLA.listNth (ops T) J) = okey (TLA.listNth (ops T) I)) →
      oval (TLA.listNth (ops T) I) = tv T2 →
      (∃ i, 1 ≤ i ∧ i ≤ ((ops T2).length : ℤ) ∧ kind (TLA.listNth (ops T2) i) = W ∧
        okey (TLA.listNth (ops T2) i) = okey (TLA.listNth (ops T) I)) ∧ gCt T2 ≤ gRt T)
    (h_read_latest : ∀ (T : τ) (I : ℤ) (T3 : τ), 1 ≤ I → I ≤ ((ops T).length : ℤ) →
      kind (TLA.listNth (ops T) I) = Rd →
      (∀ (J : ℤ), 1 ≤ J → J < I → kind (TLA.listNth (ops T) J) = W →
        ¬okey (TLA.listNth (ops T) J) = okey (TLA.listNth (ops T) I)) →
      ∀ (x : ℤ), 1 ≤ x → x ≤ ((ops T3).length : ℤ) → kind (TLA.listNth (ops T3) x) = W →
      okey (TLA.listNth (ops T3) x) = okey (TLA.listNth (ops T) I) → gCt T3 ≤ gRt T →
      ¬oval (TLA.listNth (ops T) I) = noV ∧ ∀ (T2 : τ), oval (TLA.listNth (ops T) I) = tv T2 → gCt T3 ≤ gCt T2) :
    ∃ s : List τ,
    (∀ (i j : ℤ), 1 ≤ i → i ≤ (s.length : ℤ) → 1 ≤ j → j ≤ (s.length : ℤ) →
      TLA.listNth s i = TLA.listNth s j → i = j) ∧
    (∀ (t : τ), ¬ops t = [] ↔ ∃ i, 1 ≤ i ∧ i ≤ (s.length : ℤ) ∧ TLA.listNth s i = t) ∧
    ∀ (j : ℤ), 1 ≤ j → j ≤ (s.length : ℤ) → ∃ cut, 0 ≤ cut ∧ cut ≤ j - 1 ∧
      (∀ (i : ℤ), 1 ≤ i → i ≤ ((ops (TLA.listNth s j)).length : ℤ) → kind (TLA.listNth (ops (TLA.listNth s j)) i) = Rd →
        (∃ j_1, 1 ≤ j_1 ∧ j_1 ≤ ((ops (TLA.listNth s j)).length : ℤ) ∧
          (j_1 ≤ i - 1 ∧ (kind (TLA.listNth (ops (TLA.listNth s j)) j_1) = W ∧
              okey (TLA.listNth (ops (TLA.listNth s j)) j_1) = okey (TLA.listNth (ops (TLA.listNth s j)) i)) ∧
            ∀ (j_2 : ℤ), 1 ≤ j_2 → j_2 ≤ ((ops (TLA.listNth s j)).length : ℤ) → j_2 ≤ i - 1 →
              kind (TLA.listNth (ops (TLA.listNth s j)) j_2) = W →
              okey (TLA.listNth (ops (TLA.listNth s j)) j_2) = okey (TLA.listNth (ops (TLA.listNth s j)) i) → j_2 ≤ j_1) ∧
          oval (TLA.listNth (ops (TLA.listNth s j)) i) = oval (TLA.listNth (ops (TLA.listNth s j)) j_1)) ∨
        (∀ (x : ℤ), 1 ≤ x → x ≤ ((ops (TLA.listNth s j)).length : ℤ) → x < i → kind (TLA.listNth (ops (TLA.listNth s j)) x) = W →
            ¬okey (TLA.listNth (ops (TLA.listNth s j)) x) = okey (TLA.listNth (ops (TLA.listNth s j)) i)) ∧
          ((∀ (x : ℤ), 1 ≤ x → x ≤ cut → ∀ (x_1 : ℤ), 1 ≤ x_1 → x_1 ≤ ((ops (TLA.listNth s x)).length : ℤ) →
                kind (TLA.listNth (ops (TLA.listNth s x)) x_1) = W →
                ¬okey (TLA.listNth (ops (TLA.listNth s x)) x_1) = okey (TLA.listNth (ops (TLA.listNth s j)) i)) ∧
              oval (TLA.listNth (ops (TLA.listNth s j)) i) = noV ∨
            ∃ j_1, 1 ≤ j_1 ∧ j_1 ≤ cut ∧
              (∀ (other : ℤ), 1 ≤ other → other ≤ cut → ∀ (x : ℤ), 1 ≤ x →
                x ≤ ((ops (TLA.listNth s other)).length : ℤ) → kind (TLA.listNth (ops (TLA.listNth s other)) x) = W →
                okey (TLA.listNth (ops (TLA.listNth s other)) x) = okey (TLA.listNth (ops (TLA.listNth s j)) i) → other ≤ j_1) ∧
              ∃ i_1, 1 ≤ i_1 ∧ i_1 ≤ ((ops (TLA.listNth s j_1)).length : ℤ) ∧
                (i_1 ≤ ((ops (TLA.listNth s j_1)).length : ℤ) ∧
                  (kind (TLA.listNth (ops (TLA.listNth s j_1)) i_1) = W ∧
                    okey (TLA.listNth (ops (TLA.listNth s j_1)) i_1) = okey (TLA.listNth (ops (TLA.listNth s j)) i)) ∧
                  ∀ (j_2 : ℤ), 1 ≤ j_2 → j_2 ≤ ((ops (TLA.listNth s j_1)).length : ℤ) →
                    kind (TLA.listNth (ops (TLA.listNth s j_1)) j_2) = W →
                    okey (TLA.listNth (ops (TLA.listNth s j_1)) j_2) = okey (TLA.listNth (ops (TLA.listNth s j)) i) → j_2 ≤ i_1) ∧
                oval (TLA.listNth (ops (TLA.listNth s j)) i) = oval (TLA.listNth (ops (TLA.listNth s j_1)) i_1))) ∧
      ∀ (earlier : ℤ), cut + 1 ≤ earlier → earlier ≤ j - 1 → ∀ (k : Ky) (x : ℤ), 1 ≤ x →
        x ≤ ((ops (TLA.listNth s earlier)).length : ℤ) → kind (TLA.listNth (ops (TLA.listNth s earlier)) x) = W →
        okey (TLA.listNth (ops (TLA.listNth s earlier)) x) = k → ∀ (x : ℤ), 1 ≤ x → x ≤ ((ops (TLA.listNth s j)).length : ℤ) →
        kind (TLA.listNth (ops (TLA.listNth s j)) x) = W → ¬okey (TLA.listNth (ops (TLA.listNth s j)) x) = k := by
  obtain ⟨s, hperm, hsort⟩ := SI_sorted_perm gDone gCt
  have hgnd : gDone.Nodup := SI_inj_nodup gDone h_done_nodup
  have hsnd : s.Nodup := hperm.nodup_iff.2 hgnd
  have hinj := SI_nodup_inj s hsnd
  have hmem : ∀ t, ¬ ops t = [] ↔ ∃ i, 1 ≤ i ∧ i ≤ (s.length : ℤ) ∧ TLA.listNth s i = t := fun t =>
    (SI_len_pos _).symm.trans ((h_done_has_ops t).trans
      ((SI_mem_iff gDone t).symm.trans (hperm.mem_iff.symm.trans (SI_mem_iff s t))))
  have hmono := SI_pairwise_mono s gCt hsort
  exact ⟨s, hinj, hmem, SI_core ops gRt gCt kind W Rd okey oval noV tv (TLA.listNth s) (s.length : ℤ)
    hinj hmem hmono hvc h_done_ct h_ww h_local_read h_write_value h_read_visible h_read_latest⟩
end

-- Head v3 invariant. Groups: A router, B shard lifecycle, C log, D snapshot/reads,
-- E ops bridge (gOff/gDone), N local-vs-2PC mode, V 2PC votes, S global facts (derived), SI (derived).

-- ===================== B: shard lifecycle (representation) =====================
invariant [shard_txns_active] ∀ S T, shardTxns S T ↔ snapActive S T
invariant [active_not_committed] ∀ S T, snapActive S T → ¬ snapCommitted S T
invariant [committed_not_aborted] ∀ S T, snapCommitted S T → ¬ snapAborted S T
invariant [prepared_flag] ∀ S T, shardPreparedTxns S T → snapPrepared S T ∧ (snapActive S T ∨ snapAborted S T)
invariant [active_prepared_flag] ∀ S T, snapActive S T → snapPrepared S T → shardPreparedTxns S T
invariant [reqs_le_one] ∀ S T, TSeq.len (shardTxnReqs S T) ≤ (1 : Int)
invariant [router_catalog] ∀ R K, rCatalog R K = catalog K
-- never started at S: nothing recorded at S
invariant [unstarted_no_ops] ∀ S T, ¬ snapActive S T → ¬ snapCommitted S T → TSeq.len (shardOps S T) = (0 : Int)
invariant [unstarted_clean] ∀ S T, ¬ snapActive S T → ¬ snapCommitted S T → ¬ snapAborted S T →
  ¬ snapPrepared S T ∧ ¬ coordCommitting S T ∧ ¬ coordSelf S T
invariant [unstarted_no_writes] ∀ S T K, ¬ snapActive S T → ¬ snapCommitted S T → ¬ snapAborted S T →
  ¬ snapshotHasWrite (snapValues S T) K

-- ===================== A: router / timestamps =====================
invariant [router_unique] ∀ R1 R2 T, rTxnReadTs R1 T ≠ noCommitStamp → rTxnReadTs R2 T ≠ noCommitStamp → R1 = R2
invariant [router_rt] ∀ R T, rTxnReadTs R T ≠ noCommitStamp → rTxnReadTs R T = timestamped (gRt T)
invariant [participants_router] ∀ R T, (0 : Int) < participantsLen (rParticipants R T) → rTxnReadTs R T ≠ noCommitStamp
invariant [reqs_have_router] ∀ S T, (0 : Int) < TSeq.len (shardTxnReqs S T) → ∃ R, rTxnReadTs R T ≠ noCommitStamp
invariant [started_have_router] ∀ S T, (snapActive S T ∨ snapCommitted S T ∨ snapAborted S T) →
  ∃ R, rTxnReadTs R T ≠ noCommitStamp
invariant [req_rt] ∀ S T I, (1 : Int) ≤ I → I ≤ TSeq.len (shardTxnReqs S T) →
  ¬ isCoordEntry (TSeq.nth (shardTxnReqs S T) I) → reqReadTs (TSeq.nth (shardTxnReqs S T) I) = gRt T
invariant [req_key_shard] ∀ S T I, (1 : Int) ≤ I → I ≤ TSeq.len (shardTxnReqs S T) →
  ¬ isCoordEntry (TSeq.nth (shardTxnReqs S T) I) → catalog (reqKey (TSeq.nth (shardTxnReqs S T) I)) = S
invariant [started_rt] ∀ S T, (snapActive S T ∨ snapCommitted S T ∨ snapAborted S T) → snapTs S T = gRt T

-- ===================== C: log structure =====================
invariant [log_txn_started] ∀ S I, (1 : Int) ≤ I → I ≤ TSeq.len (log S) →
  (snapActive S (logTxn (TSeq.nth (log S) I)) ∨ snapCommitted S (logTxn (TSeq.nth (log S) I)) ∨
   snapAborted S (logTxn (TSeq.nth (log S) I)))
invariant [log_prepare_entry] ∀ S I, (1 : Int) ≤ I → I ≤ TSeq.len (log S) →
  logKind (TSeq.nth (log S) I) = LogKind.prepare →
  snapPrepared S (logTxn (TSeq.nth (log S) I)) ∧
  logTs (TSeq.nth (log S) I) = snapPrepareTs S (logTxn (TSeq.nth (log S) I))
invariant [log_commit_entry] ∀ S I, (1 : Int) ≤ I → I ≤ TSeq.len (log S) →
  logKind (TSeq.nth (log S) I) ≠ LogKind.prepare →
  snapCommitted S (logTxn (TSeq.nth (log S) I)) ∧
  logData (TSeq.nth (log S) I) = snapshotWrites (snapValues S (logTxn (TSeq.nth (log S) I))) ∧
  snapTs S (logTxn (TSeq.nth (log S) I)) < logTs (TSeq.nth (log S) I)
invariant [log_durable_prepared] ∀ S I, (1 : Int) ≤ I → I ≤ TSeq.len (log S) →
  logKind (TSeq.nth (log S) I) = LogKind.commitDurable → snapPrepared S (logTxn (TSeq.nth (log S) I))
invariant [log_local_unprepared] ∀ S I, (1 : Int) ≤ I → I ≤ TSeq.len (log S) →
  logKind (TSeq.nth (log S) I) = LogKind.commit → ¬ snapPrepared S (logTxn (TSeq.nth (log S) I))
invariant [commit_entry_unique] ∀ S I J, (1 : Int) ≤ I → I ≤ TSeq.len (log S) → (1 : Int) ≤ J → J ≤ TSeq.len (log S) →
  logKind (TSeq.nth (log S) I) ≠ LogKind.prepare → logKind (TSeq.nth (log S) J) ≠ LogKind.prepare →
  logTxn (TSeq.nth (log S) I) = logTxn (TSeq.nth (log S) J) → I = J
invariant [committed_has_entry] ∀ S T, snapCommitted S T →
  ∃ I, (1 : Int) ≤ I ∧ I ≤ TSeq.len (log S) ∧ logTxn (TSeq.nth (log S) I) = T ∧
    logKind (TSeq.nth (log S) I) ≠ LogKind.prepare
invariant [prepared_has_entry] ∀ S T, snapPrepared S T →
  ∃ I, (1 : Int) ≤ I ∧ I ≤ TSeq.len (log S) ∧ logTxn (TSeq.nth (log S) I) = T ∧
    logKind (TSeq.nth (log S) I) = LogKind.prepare
invariant [prepared_ts] ∀ S T, snapPrepared S T → snapTs S T < snapPrepareTs S T
-- logReadPrefix only looks at the prefix it is given (needs induction: hand proof, theory only)
invariant [read_prefix_append] ∀ (l : logSeq) (e : logEntry) (k : key) (ts i : Int), (0 : Int) ≤ i → i ≤ TSeq.len l →
  logReadPrefix (TSeq.append l e) k ts i = logReadPrefix l k ts i

-- ===================== D: snapshots, reads, first-committer-wins =====================
invariant [snap_write_value] ∀ S T K, snapshotHasWrite (snapValues S T) K → snapshotAt (snapValues S T) K = txnVersion T
invariant [snap_write_shard] ∀ S T K, snapshotHasWrite (snapValues S T) K → catalog K = S
invariant [one_writer] ∀ S T1 T2 K, T1 ≠ T2 → snapActive S T1 → snapActive S T2 →
  snapshotHasWrite (snapValues S T1) K → ¬ snapshotHasWrite (snapValues S T2) K
-- an active writer of K sees every committed write of K in its snapshot
invariant [fcw_active] ∀ S T I K, snapActive S T → ¬ snapAborted S T → snapshotHasWrite (snapValues S T) K →
  (1 : Int) ≤ I → I ≤ TSeq.len (log S) → logKind (TSeq.nth (log S) I) ≠ LogKind.prepare →
  FinMap.has K (logData (TSeq.nth (log S) I)) → logTs (TSeq.nth (log S) I) ≤ snapTs S T
-- the same fact, kept in the log once the writer has committed
invariant [fcw_committed] ∀ S I J K, (1 : Int) ≤ I → I < J → J ≤ TSeq.len (log S) →
  logKind (TSeq.nth (log S) I) ≠ LogKind.prepare → logKind (TSeq.nth (log S) J) ≠ LogKind.prepare →
  FinMap.has K (logData (TSeq.nth (log S) I)) → FinMap.has K (logData (TSeq.nth (log S) J)) →
  logTs (TSeq.nth (log S) I) ≤ snapTs S (logTxn (TSeq.nth (log S) J))
-- the snapshot taken at start still equals the current log read, unless a prepared txn committed below snapTs
invariant [snapshot_current] ∀ S T K, snapActive S T → ¬ snapshotHasWrite (snapValues S T) K → ¬ TxnReadFromLog S T K →
  snapshotAt (snapValues S T) K = logReadPrefix (log S) K (snapTs S T) (TSeq.len (log S))
invariant [ops_write_in_snap] ∀ S T J, ((snapActive S T ∧ ¬ snapAborted S T) ∨ snapCommitted S T) →
  (1 : Int) ≤ J → J ≤ TSeq.len (shardOps S T) → operationKind (TSeq.nth (shardOps S T) J) = OpKind.write →
  snapshotHasWrite (snapValues S T) (operationKey (TSeq.nth (shardOps S T) J))
invariant [snap_write_in_ops] ∀ S T K, (snapActive S T ∨ snapCommitted S T) → snapshotHasWrite (snapValues S T) K →
  ∃ J, (1 : Int) ≤ J ∧ J ≤ TSeq.len (shardOps S T) ∧ WritesKeyAt (shardOps S T) K J
invariant [shardops_write_value] ∀ S T J, (1 : Int) ≤ J → J ≤ TSeq.len (shardOps S T) →
  operationKind (TSeq.nth (shardOps S T) J) = OpKind.write → operationValue (TSeq.nth (shardOps S T) J) = txnVersion T
invariant [shardops_key_shard] ∀ S T J, (1 : Int) ≤ J → J ≤ TSeq.len (shardOps S T) →
  catalog (operationKey (TSeq.nth (shardOps S T) J)) = S
invariant [shardops_local_read] ∀ S T I J, (1 : Int) ≤ I → I ≤ TSeq.len (shardOps S T) → (1 : Int) ≤ J → J < I →
  operationKind (TSeq.nth (shardOps S T) I) = OpKind.read →
  WritesKeyAt (shardOps S T) (operationKey (TSeq.nth (shardOps S T) I)) J →
  operationValue (TSeq.nth (shardOps S T) I) = txnVersion T
-- a recorded read (no earlier local write of its key) returns the current log value at snapTs
invariant [read_ops_current] ∀ S T I, (snapActive S T ∨ snapCommitted S T) →
  (1 : Int) ≤ I → I ≤ TSeq.len (shardOps S T) → operationKind (TSeq.nth (shardOps S T) I) = OpKind.read →
  (∀ J, (1 : Int) ≤ J → J < I → ¬ WritesKeyAt (shardOps S T) (operationKey (TSeq.nth (shardOps S T) I)) J) →
  operationValue (TSeq.nth (shardOps S T) I) =
    logReadPrefix (log S) (operationKey (TSeq.nth (shardOps S T) I)) (snapTs S T) (TSeq.len (log S))
-- a prepared writer of a key prepared above the snapshot of every reader of that key
invariant [prepared_after_readers] ∀ S T T2 I, snapActive S T2 → snapPrepared S T2 → (snapActive S T ∨ snapCommitted S T) →
  (1 : Int) ≤ I → I ≤ TSeq.len (shardOps S T) → operationKind (TSeq.nth (shardOps S T) I) = OpKind.read →
  snapshotHasWrite (snapValues S T2) (operationKey (TSeq.nth (shardOps S T) I)) →
  (∀ J, (1 : Int) ≤ J → J < I → ¬ WritesKeyAt (shardOps S T) (operationKey (TSeq.nth (shardOps S T) I)) J) →
  snapTs S T < snapPrepareTs S T2

-- ===================== E: ops bridge =====================
invariant [ops_block] ∀ S T I, snapCommitted S T → (1 : Int) ≤ I → I ≤ TSeq.len (shardOps S T) →
  TSeq.nth (ops T) (gOff S T + I) = TSeq.nth (shardOps S T) I
invariant [ops_block_bounds] ∀ S T, snapCommitted S T →
  (0 : Int) ≤ gOff S T ∧ gOff S T + TSeq.len (shardOps S T) ≤ TSeq.len (ops T)
invariant [ops_cover] ∀ T I, (1 : Int) ≤ I → I ≤ TSeq.len (ops T) →
  snapCommitted (catalog (operationKey (TSeq.nth (ops T) I))) T ∧
  gOff (catalog (operationKey (TSeq.nth (ops T) I))) T < I ∧
  I ≤ gOff (catalog (operationKey (TSeq.nth (ops T) I))) T + TSeq.len (shardOps (catalog (operationKey (TSeq.nth (ops T) I))) T)
invariant [done_has_ops] ∀ T, (0 : Int) < TSeq.len (ops T) ↔
  ∃ I, (1 : Int) ≤ I ∧ I ≤ TSeq.len gDone ∧ TSeq.nth gDone I = T
invariant [done_nodup] ∀ I J, (1 : Int) ≤ I → I ≤ TSeq.len gDone → (1 : Int) ≤ J → J ≤ TSeq.len gDone →
  TSeq.nth gDone I = TSeq.nth gDone J → I = J
invariant [ct_after_rt] ∀ S T, snapCommitted S T → gRt T < gCt T
-- every data-carrying commit entry of T is at T's commit timestamp
invariant [entry_ct] ∀ S I K, (1 : Int) ≤ I → I ≤ TSeq.len (log S) → logKind (TSeq.nth (log S) I) ≠ LogKind.prepare →
  FinMap.has K (logData (TSeq.nth (log S) I)) → logTs (TSeq.nth (log S) I) = gCt (logTxn (TSeq.nth (log S) I))

-- ===================== N: local (noCommitStamp) commits vs 2PC =====================
invariant [started_participant] ∀ S T R, rTxnReadTs R T ≠ noCommitStamp →
  (snapActive S T ∨ snapCommitted S T ∨ snapAborted S T ∨ (0 : Int) < TSeq.len (shardTxnReqs S T)) →
  hasParticipant (rParticipants R T) S
invariant [write_recorded] ∀ S T K R, rTxnReadTs R T ≠ noCommitStamp → snapshotHasWrite (snapValues S T) K →
  ∃ I, (1 : Int) ≤ I ∧ I ≤ participantsLen (rParticipants R T) ∧ participantShard (rParticipants R T) I = S ∧
    (participantOps (rParticipants R T) I).hasWrite = true
invariant [write_req_recorded] ∀ S T J R, rTxnReadTs R T ≠ noCommitStamp → (1 : Int) ≤ J → J ≤ TSeq.len (shardTxnReqs S T) →
  ¬ isCoordEntry (TSeq.nth (shardTxnReqs S T) J) → reqOp (TSeq.nth (shardTxnReqs S T) J) = ReqOp.write →
  ∃ I, (1 : Int) ≤ I ∧ I ≤ participantsLen (rParticipants R T) ∧ participantShard (rParticipants R T) I = S ∧
    (participantOps (rParticipants R T) I).hasWrite = true
invariant [local_stamp_mode] ∀ P T R, FinSet.mem noCommitStamp (commitMessages P T) → rTxnReadTs R T ≠ noCommitStamp →
  snapPrepared P T ∨
  (rInCommit R T ∧
    ((participantsLen (rParticipants R T) = (1 : Int) ∧ participantShard (rParticipants R T) (1 : Int) = P) ∨
     (∀ I, (1 : Int) ≤ I → I ≤ participantsLen (rParticipants R T) →
        participantOps (rParticipants R T) I = OpSet.singleton ReqOp.read)))
invariant [local_entry_mode] ∀ S I R, (1 : Int) ≤ I → I ≤ TSeq.len (log S) → logKind (TSeq.nth (log S) I) = LogKind.commit →
  rTxnReadTs R (logTxn (TSeq.nth (log S) I)) ≠ noCommitStamp →
  rInCommit R (logTxn (TSeq.nth (log S) I)) ∧
    ((participantsLen (rParticipants R (logTxn (TSeq.nth (log S) I))) = (1 : Int) ∧
      participantShard (rParticipants R (logTxn (TSeq.nth (log S) I))) (1 : Int) = S) ∨
     (∀ J, (1 : Int) ≤ J → J ≤ participantsLen (rParticipants R (logTxn (TSeq.nth (log S) I))) →
        participantOps (rParticipants R (logTxn (TSeq.nth (log S) I))) J = OpSet.singleton ReqOp.read))

-- ===================== V: 2PC =====================
invariant [vote_msg] ∀ P T C X, FinSet.mem X (voteMessages P T C) →
  snapPrepared P T ∧ X = snapPrepareTs P T ∧ msgsPrepare P T C
invariant [coord_vote] ∀ C T P X, FinSet.mem X (coordVotes C T P) →
  snapPrepared P T ∧ X = snapPrepareTs P T ∧ coordCommitting C T ∧ hasShard (coordParticipants C T) P
invariant [vote_inflight_unreceived] ∀ P T C C2 X X2, FinSet.mem X (voteMessages P T C) → ¬ FinSet.mem X2 (coordVotes C2 T P)
invariant [vote_one_dest] ∀ P T C1 C2 X1 X2, FinSet.mem X1 (voteMessages P T C1) → FinSet.mem X2 (voteMessages P T C2) → C1 = C2
invariant [prepare_msg_coord] ∀ P T C, msgsPrepare P T C → coordSelf C T ∧ coordCommitting C T ∧ hasShard (coordParticipants C T) P
invariant [coord_committing_started] ∀ C T, coordCommitting C T → (snapActive C T ∨ snapCommitted C T ∨ snapAborted C T)
invariant [coord_self_started] ∀ C T, coordSelf C T → (snapActive C T ∨ snapCommitted C T ∨ snapAborted C T)
invariant [coord_committing_no_req] ∀ C T, coordCommitting C T → TSeq.len (shardTxnReqs C T) = (0 : Int)
invariant [coord_committing_incommit] ∀ C T R, coordCommitting C T → rTxnReadTs R T ≠ noCommitStamp → rInCommit R T
invariant [coord_req_incommit] ∀ S T I R, (1 : Int) ≤ I → I ≤ TSeq.len (shardTxnReqs S T) →
  isCoordEntry (TSeq.nth (shardTxnReqs S T) I) → rTxnReadTs R T ≠ noCommitStamp → rInCommit R T
-- one coordinator per txn: only the router's first request carries the coordinator flag
invariant [coord_unique] ∀ C1 C2 T, coordSelf C1 T → coordSelf C2 T → C1 = C2
invariant [coord_req_unique] ∀ S1 S2 T I, (1 : Int) ≤ I → I ≤ TSeq.len (shardTxnReqs S1 T) →
  ¬ isCoordEntry (TSeq.nth (shardTxnReqs S1 T) I) → reqCoord (TSeq.nth (shardTxnReqs S1 T) I) →
  coordSelf S2 T → S1 = S2
invariant [coord_req_req_unique] ∀ S1 S2 T I J, (1 : Int) ≤ I → I ≤ TSeq.len (shardTxnReqs S1 T) →
  (1 : Int) ≤ J → J ≤ TSeq.len (shardTxnReqs S2 T) →
  ¬ isCoordEntry (TSeq.nth (shardTxnReqs S1 T) I) → reqCoord (TSeq.nth (shardTxnReqs S1 T) I) →
  ¬ isCoordEntry (TSeq.nth (shardTxnReqs S2 T) J) → reqCoord (TSeq.nth (shardTxnReqs S2 T) J) → S1 = S2
invariant [coord_flag_rtxn] ∀ S T R, coordSelf S T → rTxnReadTs R T ≠ noCommitStamp → rtxn R T ≠ (0 : Int)
invariant [coord_req_rtxn] ∀ S T I R, (1 : Int) ≤ I → I ≤ TSeq.len (shardTxnReqs S T) →
  ¬ isCoordEntry (TSeq.nth (shardTxnReqs S T) I) → reqCoord (TSeq.nth (shardTxnReqs S T) I) →
  rTxnReadTs R T ≠ noCommitStamp → rtxn R T ≠ (0 : Int)
-- a timestamped decision was taken on a frozen, complete vote set and is its maximum
invariant [stamp_has_coord] ∀ P T X, FinSet.mem (timestamped X) (commitMessages P T) → ∃ C, coordSelf C T
-- (decomposed: no lambda) a timestamped decision is a vote and an upper bound of the complete, frozen vote set
invariant [stamp_committing] ∀ P T X C, FinSet.mem (timestamped X) (commitMessages P T) → coordSelf C T → coordCommitting C T
invariant [stamp_all_voted] ∀ P T X C Q, FinSet.mem (timestamped X) (commitMessages P T) → coordSelf C T →
  hasShard (coordParticipants C T) Q → ∃ Y, FinSet.mem Y (coordVotes C T Q)
invariant [stamp_no_inflight] ∀ P T X Q C2 Y, FinSet.mem (timestamped X) (commitMessages P T) → ¬ FinSet.mem Y (voteMessages Q T C2)
invariant [stamp_upper] ∀ P T X C Q Y, FinSet.mem (timestamped X) (commitMessages P T) → coordSelf C T →
  FinSet.mem Y (coordVotes C T Q) → Y ≤ X
invariant [stamp_member] ∀ P T X C, FinSet.mem (timestamped X) (commitMessages P T) → coordSelf C T →
  ∃ Q, FinSet.mem X (coordVotes C T Q)
invariant [durable_has_coord] ∀ S I, (1 : Int) ≤ I → I ≤ TSeq.len (log S) →
  logKind (TSeq.nth (log S) I) = LogKind.commitDurable → ∃ C, coordSelf C (logTxn (TSeq.nth (log S) I))
invariant [durable_committing] ∀ S I C, (1 : Int) ≤ I → I ≤ TSeq.len (log S) →
  logKind (TSeq.nth (log S) I) = LogKind.commitDurable → coordSelf C (logTxn (TSeq.nth (log S) I)) →
  coordCommitting C (logTxn (TSeq.nth (log S) I))
invariant [durable_all_voted] ∀ S I C Q, (1 : Int) ≤ I → I ≤ TSeq.len (log S) →
  logKind (TSeq.nth (log S) I) = LogKind.commitDurable → coordSelf C (logTxn (TSeq.nth (log S) I)) →
  hasShard (coordParticipants C (logTxn (TSeq.nth (log S) I))) Q →
  ∃ Y, FinSet.mem Y (coordVotes C (logTxn (TSeq.nth (log S) I)) Q)
invariant [durable_no_inflight] ∀ S I Q C2 Y, (1 : Int) ≤ I → I ≤ TSeq.len (log S) →
  logKind (TSeq.nth (log S) I) = LogKind.commitDurable → ¬ FinSet.mem Y (voteMessages Q (logTxn (TSeq.nth (log S) I)) C2)
invariant [durable_upper] ∀ S I C Q Y, (1 : Int) ≤ I → I ≤ TSeq.len (log S) →
  logKind (TSeq.nth (log S) I) = LogKind.commitDurable → coordSelf C (logTxn (TSeq.nth (log S) I)) →
  FinSet.mem Y (coordVotes C (logTxn (TSeq.nth (log S) I)) Q) → Y ≤ logTs (TSeq.nth (log S) I)
invariant [durable_member] ∀ S I C, (1 : Int) ≤ I → I ≤ TSeq.len (log S) →
  logKind (TSeq.nth (log S) I) = LogKind.commitDurable → coordSelf C (logTxn (TSeq.nth (log S) I)) →
  ∃ Q, FinSet.mem (logTs (TSeq.nth (log S) I)) (coordVotes C (logTxn (TSeq.nth (log S) I)) Q)
-- the coordinator is one of its own participants; the coord request lists the coordinator
invariant [coord_member] ∀ C T, coordCommitting C T → hasShard (coordParticipants C T) C
invariant [coord_req_parts] ∀ S T I, (1 : Int) ≤ I → I ≤ TSeq.len (shardTxnReqs S T) →
  isCoordEntry (TSeq.nth (shardTxnReqs S T) I) → hasShard (reqParticipants (TSeq.nth (shardTxnReqs S T) I)) S
-- votes come from a finite participant list, one value each: a complete vote set has a maximum (hand proof)
invariant [votes_max_exists] ∀ C T, (∃ Q, hasShard (coordParticipants C T) Q) →
  (∀ Q, hasShard (coordParticipants C T) Q → ∃ Y, FinSet.mem Y (coordVotes C T Q)) →
  ∃ X, (∃ Q, FinSet.mem X (coordVotes C T Q)) ∧ ∀ Q Y, FinSet.mem Y (coordVotes C T Q) → Y ≤ X
derive [votes_max_exists] from [coord_vote]

-- ===================== supporting facts found while checking preservation =====================
invariant [req_op_kind] ∀ S T I, (1 : Int) ≤ I → I ≤ TSeq.len (shardTxnReqs S T) →
  ¬ isCoordEntry (TSeq.nth (shardTxnReqs S T) I) →
  reqOp (TSeq.nth (shardTxnReqs S T) I) = ReqOp.read ∨ reqOp (TSeq.nth (shardTxnReqs S T) I) = ReqOp.write
invariant [rtxn_nonneg] ∀ R T, (0 : Int) ≤ rtxn R T
invariant [stamp_has_router] ∀ P T X, FinSet.mem X (commitMessages P T) → ∃ R, rTxnReadTs R T ≠ noCommitStamp
invariant [coord_self_member] ∀ C T, snapActive C T → ¬ coordCommitting C T → hasShard (coordParticipants C T) C

-- ===================== derived =====================
derive [read_prefix_append] from []

-- global facts about completed transactions (single state, from the per-shard clauses)
invariant [done_ct] ∀ T, (0 : Int) < TSeq.len (ops T) → gRt T < gCt T
derive [done_ct] from [ct_after_rt, ops_cover]

invariant [ops_write_value] ∀ T I, (1 : Int) ≤ I → I ≤ TSeq.len (ops T) →
  operationKind (TSeq.nth (ops T) I) = OpKind.write → operationValue (TSeq.nth (ops T) I) = txnVersion T
derive [ops_write_value] from [ops_cover, ops_block, ops_block_bounds, shardops_write_value]

invariant [ops_local_read] ∀ T I J, (1 : Int) ≤ I → I ≤ TSeq.len (ops T) → (1 : Int) ≤ J → J < I →
  operationKind (TSeq.nth (ops T) I) = OpKind.read →
  WritesKeyAt (ops T) (operationKey (TSeq.nth (ops T) I)) J →
  operationValue (TSeq.nth (ops T) I) = txnVersion T
derive [ops_local_read] from [ops_cover, ops_block, ops_block_bounds, shardops_local_read]

invariant [ww_order] ∀ T1 T2 K, T1 ≠ T2 → WritesKey (ops T1) K → WritesKey (ops T2) K →
  gCt T1 ≤ gRt T2 ∨ gCt T2 ≤ gRt T1
derive [ww_order] from [ops_cover, ops_block, ops_block_bounds, ops_write_in_snap, log_commit_entry,
  committed_has_entry, commit_entry_unique, fcw_committed, entry_ct, started_rt]

invariant [ops_read_visible] ∀ T I T2, (1 : Int) ≤ I → I ≤ TSeq.len (ops T) →
  operationKind (TSeq.nth (ops T) I) = OpKind.read →
  (∀ J, (1 : Int) ≤ J → J < I → ¬ WritesKeyAt (ops T) (operationKey (TSeq.nth (ops T) I)) J) →
  operationValue (TSeq.nth (ops T) I) = txnVersion T2 →
  WritesKey (ops T2) (operationKey (TSeq.nth (ops T) I)) ∧ gCt T2 ≤ gRt T
invariant [ops_read_latest] ∀ T I T3, (1 : Int) ≤ I → I ≤ TSeq.len (ops T) →
  operationKind (TSeq.nth (ops T) I) = OpKind.read →
  (∀ J, (1 : Int) ≤ J → J < I → ¬ WritesKeyAt (ops T) (operationKey (TSeq.nth (ops T) I)) J) →
  WritesKey (ops T3) (operationKey (TSeq.nth (ops T) I)) → gCt T3 ≤ gRt T →
  operationValue (TSeq.nth (ops T) I) ≠ noVersion ∧
  ∀ T2, operationValue (TSeq.nth (ops T) I) = txnVersion T2 → gCt T3 ≤ gCt T2
derive [ops_read_visible] from [read_ops_current, started_rt, ops_cover, ops_block, ops_block_bounds,
  log_commit_entry, snap_write_value, snap_write_in_ops, ops_write_in_snap, committed_has_entry, entry_ct,
  fcw_committed, commit_entry_unique]
derive [ops_read_latest] from [read_ops_current, started_rt, ops_cover, ops_block, ops_block_bounds,
  log_commit_entry, snap_write_value, snap_write_in_ops, ops_write_in_snap, committed_has_entry, entry_ct,
  fcw_committed, commit_entry_unique]

-- the safety property: sort gDone by gCt; cut(T) = #{T' : gCt T' ≤ gRt T}
derive [SnapshotIsolation] from [done_has_ops, done_nodup, done_ct, ww_order, ops_local_read,
  ops_write_value, ops_read_visible, ops_read_latest]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem read_prefix_append_derived (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
          (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub
          th) →
        (@read_prefix_append ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,happ,_,_,_,_,_,_,_,_,_,hzero,hhit,hmiss,_⟩ := has
  have step : ∀ m : ℤ, 1 ≤ m → m ≤ (l.length : ℤ) →
      th.logReadPrefix (l ++ [e]) k ts (m-1) = th.logReadPrefix l k ts (m-1) →
      th.logReadPrefix (l ++ [e]) k ts m = th.logReadPrefix l k ts m := by
    intro m h1 hm ih
    have hlen : m ≤ ((l ++ [e]).length : ℤ) := by simp; omega
    have hent := happ l e m h1 hm
    by_cases hc : (¬ th.logKind (listNth l m) = LogKind.prepare ∧
        FinMap.has k (th.logData (listNth l m)) = true ∧ th.logTs (listNth l m) ≤ ts)
    · have a1 := hhit (l ++ [e]) k ts m h1 hlen
      have a2 := hhit l k ts m h1 hm
      rw [hent] at a1
      rw [a1 hc.1 hc.2.1 hc.2.2, a2 hc.1 hc.2.1 hc.2.2]
    · have hc' : (¬ th.logKind (listNth l m) = LogKind.prepare → FinMap.has k (th.logData (listNth l m)) = true →
          ts < th.logTs (listNth l m)) := by
        intro a b
        by_contra c
        exact hc ⟨a, b, not_lt.mp c⟩
      have a1 := hmiss (l ++ [e]) k ts m h1 hlen
      have a2 := hmiss l k ts m h1 hm
      rw [hent] at a1
      rw [a1 hc', a2 hc', ih]
  have key : ∀ n : ℕ, (n:ℤ) ≤ (l.length:ℤ) → th.logReadPrefix (l ++ [e]) k ts n = th.logReadPrefix l k ts n := by
    intro n
    induction n with
    | zero => intro _; simp [hzero]
    | succ n ih =>
      intro hn
      push_cast at hn ⊢
      have := step ((n:ℤ)+1) (by omega) hn (by rw [add_sub_cancel_right]; exact ih (by omega))
      exact this
  intro h0 hi
  have := key i.toNat (by omega)
  rwa [Int.toNat_of_nonneg h0] at this

@[veil]
theorem ops_write_value_derived (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
          (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub
          th) →
        (@ops_cover ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
            router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
            (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
            commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
            versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
            (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
            (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
            (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
            snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
            (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
            (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
            (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.timestampMembers)
            (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
            (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
            (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
            (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
            (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
            (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
            χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@ops_block ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
              router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
              (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
              commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
              versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
              (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
              (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
              (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
              snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
              (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
              (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
              (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.timestampMembers)
              (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
              (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
              (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
              (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
              (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
              (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
              χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@ops_block_bounds ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
                (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
                (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
                snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                (@_root_.MongoDB_v3.proof_inst.timestamps)
                (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
                χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
              (@shardops_write_value ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                  router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq
                  operation_inhabited (List operation)
                  (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                  commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                  versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                  (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                  (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                  logEntry_inhabited (List logEntry)
                  (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
                  snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                  (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                  (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                  (@_root_.MongoDB_v3.proof_inst.timestamps)
                  (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                  (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                  (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                  status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                (@ops_write_value ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                  router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
                  (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                  commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                  versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                  (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                  (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                  logEntry_inhabited (List logEntry)
                  (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
                  snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                  (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                  (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                  (@_root_.MongoDB_v3.proof_inst.timestamps)
                  (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                  (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                  (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                  status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [ops_cover, ops_block, ops_block_bounds, shardops_write_value]
  intro hA hB hk
  obtain ⟨hc, hlo, hhi⟩ := h_ops_cover T I hA hB
  generalize hs : st.catalog (th.operationKey (listNth (st.ops T) I)) = s at hc hlo hhi
  have hb := h_ops_block s T (I - st.gOff s T) hc (by omega) (by omega)
  simp only [add_sub_cancel] at hb
  rw [hb] at hk ⊢
  exact h_shardops_write_value s T _ (by omega) (by omega) hk

@[veil]
theorem ops_local_read_derived (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
          (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub
          th) →
        (@ops_cover ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
            router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
            (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
            commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
            versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
            (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
            (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
            (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
            snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
            (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
            (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
            (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.timestampMembers)
            (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
            (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
            (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
            (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
            (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
            (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
            χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@ops_block ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
              router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
              (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
              commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
              versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
              (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
              (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
              (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
              snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
              (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
              (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
              (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.timestampMembers)
              (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
              (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
              (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
              (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
              (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
              (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
              χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@ops_block_bounds ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
                (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
                (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
                snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                (@_root_.MongoDB_v3.proof_inst.timestamps)
                (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
                χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
              (@shardops_local_read ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                  router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq
                  operation_inhabited (List operation)
                  (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                  commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                  versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                  (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                  (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                  logEntry_inhabited (List logEntry)
                  (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
                  snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                  (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                  (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                  (@_root_.MongoDB_v3.proof_inst.timestamps)
                  (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                  (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                  (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                  status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                (@ops_local_read ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                  router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
                  (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                  commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                  versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                  (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                  (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                  logEntry_inhabited (List logEntry)
                  (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
                  snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                  (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                  (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                  (@_root_.MongoDB_v3.proof_inst.timestamps)
                  (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                  (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                  (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                  status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [ops_cover, ops_block, ops_block_bounds, shardops_local_read]
  intro hI1 hI2 hJ1 hJ2 hread hwk hkey
  obtain ⟨hcI, hloI, hhiI⟩ := h_ops_cover T I hI1 hI2
  obtain ⟨hcJ, hloJ, hhiJ⟩ := h_ops_cover T J hJ1 (by omega)
  rw [hkey] at hcJ hloJ hhiJ
  generalize hs : st.catalog (th.operationKey (listNth (st.ops T) I)) = s at hcI hloI hhiI hcJ hloJ hhiJ
  have hbI := h_ops_block s T (I - st.gOff s T) hcI (by omega) (by omega)
  have hbJ := h_ops_block s T (J - st.gOff s T) hcJ (by omega) (by omega)
  simp only [add_sub_cancel] at hbI hbJ
  rw [hbJ] at hwk hkey
  rw [hbI] at hread hkey ⊢
  exact h_shardops_local_read s T _ _ (by omega) (by omega) (by omega) (by omega) hread hwk hkey

@[veil]
theorem ops_read_visible_derived (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
          (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub
          th) →
        (@read_ops_current ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
            router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
            (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
            commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
            versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
            (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
            (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
            (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
            snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
            (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
            (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
            (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.timestampMembers)
            (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
            (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
            (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
            (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
            (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
            (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
            χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@started_rt ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
              router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
              (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
              commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
              versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
              (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
              (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
              (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
              snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
              (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
              (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
              (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.timestampMembers)
              (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
              (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
              (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
              (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
              (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
              (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
              χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@ops_cover ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
                (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
                (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
                snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                (@_root_.MongoDB_v3.proof_inst.timestamps)
                (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
                χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
              (@ops_block ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                  router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
                  (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                  commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                  versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                  (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                  (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                  logEntry_inhabited (List logEntry)
                  (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
                  snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                  (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                  (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                  (@_root_.MongoDB_v3.proof_inst.timestamps)
                  (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                  (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                  (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                  status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                (@ops_block_bounds ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                    router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
                    (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                    commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                    versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                    (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                    (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                    logEntry_inhabited (List logEntry)
                    (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                    writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                    (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                    (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                    (@_root_.MongoDB_v3.proof_inst.timestamps)
                    (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                    (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                    (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                    (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                    (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                    (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                    (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                    status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                  (@log_commit_entry ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                      router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq
                      operation_inhabited (List operation)
                      (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                      commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                      versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                      (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                      (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                      logEntry_inhabited (List logEntry)
                      (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                      writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                      (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                      (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                      (@_root_.MongoDB_v3.proof_inst.timestamps)
                      (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                      (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                      (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                      (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                      (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                      (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                      (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                      status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                    (@snap_write_value ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                        router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq
                        operation_inhabited (List operation)
                        (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                        commitStamp_inhabited (List txid)
                        (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                        versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited
                        (List shard) (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                        request_inhabited (List request)
                        (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                        logEntry_inhabited (List logEntry)
                        (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                        writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                        (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                        (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                        (@_root_.MongoDB_v3.proof_inst.timestamps)
                        (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                        (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                        (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                        (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                        (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                        (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                        (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                        status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                      (@snap_write_in_ops ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                          router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq
                          operation_inhabited (List operation)
                          (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                          commitStamp_inhabited (List txid)
                          (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited
                          (List shard) (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                          request_inhabited (List request)
                          (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                          logEntry_inhabited (List logEntry)
                          (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                          writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                          (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                          (@_root_.MongoDB_v3.proof_inst.timestamps)
                          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                          status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                        (@ops_write_in_snap ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                            router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq
                            operation_inhabited (List operation)
                            (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                            (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                            commitStamp_inhabited (List txid)
                            (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                            (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                            versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited
                            (List shard) (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                            (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                            request_inhabited (List request)
                            (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                            (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                            logEntry_inhabited (List logEntry)
                            (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                            (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                            writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                            (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                            (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                            (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                            (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                            (@_root_.MongoDB_v3.proof_inst.timestamps)
                            (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                            (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                            (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                            (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                            (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                            (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                            (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                            (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                            status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                          (@committed_has_entry ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                              router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation
                              operation_dec_eq operation_inhabited (List operation)
                              (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                              commitStamp_inhabited (List txid)
                              (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                              versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited
                              (List shard) (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                              request_inhabited (List request)
                              (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                              logEntry_inhabited (List logEntry)
                              (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                              writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                              (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                              (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                              (@_root_.MongoDB_v3.proof_inst.timestamps)
                              (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                              (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                              (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                              (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                              (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                              (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                              (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq
                              status_inhabited status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                            (@entry_ct ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                                router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation
                                operation_dec_eq operation_inhabited (List operation)
                                (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                                (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                                commitStamp_inhabited (List txid)
                                (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                                (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                                versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited
                                (List shard) (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                                (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                                request_inhabited (List request)
                                (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                                (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                                logEntry_inhabited (List logEntry)
                                (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                                writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                                (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                                (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                                (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                                (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                                (@_root_.MongoDB_v3.proof_inst.timestamps)
                                (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                                (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                                (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                                (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                                (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                                (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                                (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                                (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq
                                status_inhabited status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                              (@fcw_committed ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                                  router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation
                                  operation_dec_eq operation_inhabited (List operation)
                                  (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                                  (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp
                                  commitStamp_dec_eq commitStamp_inhabited (List txid)
                                  (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                                  (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue
                                  versionValue_dec_eq versionValue_inhabited participantSeq participantSeq_dec_eq
                                  participantSeq_inhabited (List shard)
                                  (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                                  (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                                  request_inhabited (List request)
                                  (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                                  (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                                  logEntry_inhabited (List logEntry)
                                  (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                  (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                                  writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                                  (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                                  (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                                  (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                                  (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                                  (@_root_.MongoDB_v3.proof_inst.timestamps)
                                  (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                                  (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                                  (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                                  (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                                  (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                                  (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                                  (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                                  (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq
                                  status_inhabited status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                (@commit_entry_unique ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited
                                    router router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation
                                    operation_dec_eq operation_inhabited (List operation)
                                    (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp
                                    commitStamp_dec_eq commitStamp_inhabited (List txid)
                                    (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue
                                    versionValue_dec_eq versionValue_inhabited participantSeq participantSeq_dec_eq
                                    participantSeq_inhabited (List shard)
                                    (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                                    request_inhabited (List request)
                                    (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry
                                    logEntry_dec_eq logEntry_inhabited (List logEntry)
                                    (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                                    writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                                    (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                                    (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                                    (@_root_.MongoDB_v3.proof_inst.timestamps)
                                    (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                                    (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                                    (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                                    (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                                    (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                                    (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                                    (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq
                                    status_inhabited status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                  (@ops_read_visible ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited
                                    router router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation
                                    operation_dec_eq operation_inhabited (List operation)
                                    (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp
                                    commitStamp_dec_eq commitStamp_inhabited (List txid)
                                    (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue
                                    versionValue_dec_eq versionValue_inhabited participantSeq participantSeq_dec_eq
                                    participantSeq_inhabited (List shard)
                                    (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                                    request_inhabited (List request)
                                    (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry
                                    logEntry_dec_eq logEntry_inhabited (List logEntry)
                                    (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                                    writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                                    (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                                    (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                                    (@_root_.MongoDB_v3.proof_inst.timestamps)
                                    (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                                    (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                                    (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                                    (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                                    (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                                    (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                                    (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq
                                    status_inhabited status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [read_ops_current, started_rt, ops_cover, ops_block, ops_block_bounds, log_commit_entry, snap_write_value, snap_write_in_ops, entry_ct]
  intro hI1 hI2 hread hnw hval
  have hvd : ∀ t, ¬ th.txnVersion t = th.noVersion := has.2.1
  have hvi : ∀ t u, th.txnVersion t = th.txnVersion u → t = u := has.2.2.1
  have hwd : ∀ (m : snapshotMap) (k : key), FinMap.has k (th.snapshotWrites m) = th.snapshotHasWrite m k := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwv : ∀ (m : snapshotMap) (k : key), th.snapshotHasWrite m k = true → FinMap.lookup (th.snapshotWrites m) k = th.snapshotAt m k := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hz : ∀ (l : List logEntry) (k : key) (ts : ℤ), th.logReadPrefix l k ts 0 = th.noVersion := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hh := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hm := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear has
  obtain ⟨hcomm, hoff, hend⟩ := h_ops_cover T I hI1 hI2
  generalize hk : th.operationKey (listNth (st.ops T) I) = k at hcomm hoff hend hnw ⊢
  generalize hs : st.catalog k = s at hcomm hoff hend
  have hb := h_ops_block_bounds s T hcomm
  have hJ1 : 1 ≤ I - st.gOff s T := by omega
  have hJ2 : I - st.gOff s T ≤ ↑(st.shardOps s T).length := by omega
  have hblk : listNth (st.ops T) I = listNth (st.shardOps s T) (I - st.gOff s T) := by
    rw [← h_ops_block s T _ hcomm hJ1 hJ2]; congr 1; omega
  rw [hblk] at hread hval hk
  have hnw' : ∀ J, 1 ≤ J → J < I - st.gOff s T → th.operationKind (listNth (st.shardOps s T) J) = OpKind.write → ¬ th.operationKey (listNth (st.shardOps s T) J) = th.operationKey (listNth (st.shardOps s T) (I - st.gOff s T)) := by
    intro J h1 h2 h3
    rw [hk]
    rw [← h_ops_block s T J hcomm h1 (by omega)] at h3 ⊢
    exact hnw _ (by omega) (by omega) h3
  have hrc := h_read_ops_current s T _ (Or.inr hcomm) hJ1 hJ2 hread hnw'
  rw [hk, hval] at hrc
  have hrt := h_started_rt s T (Or.inr (Or.inl hcomm))
  have hlen0 : (0:ℤ) ≤ ↑(st.log s).length := by omega
  have hhit' : ∀ i, 1 ≤ i → i ≤ ↑(st.log s).length → (¬th.logKind (listNth (st.log s) i) = LogKind.prepare ∧ FinMap.has k (th.logData (listNth (st.log s) i)) = true ∧ th.logTs (listNth (st.log s) i) ≤ st.snapTs s T) → th.logReadPrefix (st.log s) k (st.snapTs s T) i = FinMap.lookup (th.logData (listNth (st.log s) i)) k :=
    fun i h1 h2 hc => hh _ _ _ _ h1 h2 hc.1 hc.2.1 hc.2.2
  have hmiss' : ∀ i, 1 ≤ i → i ≤ ↑(st.log s).length → ¬(¬th.logKind (listNth (st.log s) i) = LogKind.prepare ∧ FinMap.has k (th.logData (listNth (st.log s) i)) = true ∧ th.logTs (listNth (st.log s) i) ≤ st.snapTs s T) → th.logReadPrefix (st.log s) k (st.snapTs s T) i = th.logReadPrefix (st.log s) k (st.snapTs s T) (i - 1) :=
    fun i h1 h2 hc => hm _ _ _ _ h1 h2 (fun a b => by by_contra hx; exact hc ⟨a, b, by omega⟩)
  obtain ⟨m, hm1, hm2, ⟨hmk, hmh, hmts⟩, hmv, -⟩ := lrp_last_hit (fun n => th.logReadPrefix (st.log s) k (st.snapTs s T) n) th.noVersion (fun i => ¬th.logKind (listNth (st.log s) i) = LogKind.prepare ∧ FinMap.has k (th.logData (listNth (st.log s) i)) = true ∧ th.logTs (listNth (st.log s) i) ≤ st.snapTs s T) (fun i => FinMap.lookup (th.logData (listNth (st.log s) i)) k) _ (hz _ _ _) hhit' hmiss' hlen0 (by intro h; apply hvd T2; rw [hrc]; exact h)
  have hmv' : th.logReadPrefix (st.log s) k (st.snapTs s T) ↑(st.log s).length = FinMap.lookup (th.logData (listNth (st.log s) m)) k := hmv
  obtain ⟨hcm, hdata, hts⟩ := h_log_commit_entry s m hm1 hm2 hmk
  have hct := h_entry_ct s m k hm1 hm2 hmk hmh
  rw [hdata] at hmh hmv'
  rw [hwd] at hmh
  rw [hwv _ _ hmh, h_snap_write_value _ _ _ hmh] at hmv'
  have hT2 : T2 = th.logTxn (listNth (st.log s) m) := hvi _ _ (hrc.trans hmv')
  subst hT2
  obtain ⟨J, hJa, hJb, hJk, hJkey⟩ := h_snap_write_in_ops s _ k (Or.inr hcm) hmh
  have hb2 := h_ops_block_bounds s _ hcm
  have hob := h_ops_block s _ J hcm hJa hJb
  refine ⟨⟨st.gOff s (th.logTxn (listNth (st.log s) m)) + J, by omega, by omega, ?_, ?_⟩, ?_⟩
  · rw [hob]; exact hJk
  · rw [hob, hJkey]
  · omega

@[veil]
theorem ww_order_derived (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
          (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub
          th) →
        (@ops_cover ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
            router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
            (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
            commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
            versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
            (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
            (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
            (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
            snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
            (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
            (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
            (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.timestampMembers)
            (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
            (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
            (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
            (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
            (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
            (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
            χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@ops_block ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
              router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
              (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
              commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
              versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
              (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
              (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
              (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
              snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
              (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
              (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
              (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.timestampMembers)
              (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
              (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
              (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
              (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
              (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
              (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
              χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@ops_block_bounds ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
                (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
                (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
                snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                (@_root_.MongoDB_v3.proof_inst.timestamps)
                (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
                χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
              (@ops_write_in_snap ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                  router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
                  (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                  commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                  versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                  (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                  (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                  logEntry_inhabited (List logEntry)
                  (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
                  snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                  (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                  (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                  (@_root_.MongoDB_v3.proof_inst.timestamps)
                  (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                  (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                  (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                  status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                (@log_commit_entry ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                    router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
                    (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                    commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                    versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                    (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                    (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                    logEntry_inhabited (List logEntry)
                    (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                    writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                    (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                    (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                    (@_root_.MongoDB_v3.proof_inst.timestamps)
                    (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                    (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                    (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                    (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                    (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                    (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                    (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                    status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                  (@committed_has_entry ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                      router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq
                      operation_inhabited (List operation)
                      (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                      commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                      versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                      (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                      (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                      logEntry_inhabited (List logEntry)
                      (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                      writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                      (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                      (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                      (@_root_.MongoDB_v3.proof_inst.timestamps)
                      (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                      (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                      (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                      (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                      (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                      (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                      (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                      status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                    (@commit_entry_unique ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                        router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq
                        operation_inhabited (List operation)
                        (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                        commitStamp_inhabited (List txid)
                        (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                        versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited
                        (List shard) (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                        request_inhabited (List request)
                        (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                        logEntry_inhabited (List logEntry)
                        (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                        writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                        (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                        (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                        (@_root_.MongoDB_v3.proof_inst.timestamps)
                        (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                        (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                        (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                        (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                        (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                        (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                        (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                        status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                      (@fcw_committed ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                          router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq
                          operation_inhabited (List operation)
                          (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                          commitStamp_inhabited (List txid)
                          (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited
                          (List shard) (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                          request_inhabited (List request)
                          (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                          logEntry_inhabited (List logEntry)
                          (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                          writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                          (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                          (@_root_.MongoDB_v3.proof_inst.timestamps)
                          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                          status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                        (@entry_ct ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                            router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq
                            operation_inhabited (List operation)
                            (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                            (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                            commitStamp_inhabited (List txid)
                            (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                            (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                            versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited
                            (List shard) (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                            (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                            request_inhabited (List request)
                            (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                            (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                            logEntry_inhabited (List logEntry)
                            (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                            (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                            writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                            (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                            (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                            (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                            (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                            (@_root_.MongoDB_v3.proof_inst.timestamps)
                            (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                            (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                            (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                            (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                            (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                            (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                            (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                            (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                            status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                          (@started_rt ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                              router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation
                              operation_dec_eq operation_inhabited (List operation)
                              (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                              commitStamp_inhabited (List txid)
                              (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                              versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited
                              (List shard) (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                              request_inhabited (List request)
                              (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                              logEntry_inhabited (List logEntry)
                              (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                              writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                              (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                              (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                              (@_root_.MongoDB_v3.proof_inst.timestamps)
                              (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                              (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                              (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                              (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                              (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                              (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                              (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq
                              status_inhabited status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                            (@ww_order ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                              router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation
                              operation_dec_eq operation_inhabited (List operation)
                              (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                              commitStamp_inhabited (List txid)
                              (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                              versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited
                              (List shard) (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                              request_inhabited (List request)
                              (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                              logEntry_inhabited (List logEntry)
                              (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                              writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                              (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                              (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                              (@_root_.MongoDB_v3.proof_inst.timestamps)
                              (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                              (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                              (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                              (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                              (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                              (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                              (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq
                              status_inhabited status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [ops_cover, ops_block, ops_block_bounds, ops_write_in_snap, log_commit_entry, committed_has_entry, commit_entry_unique, fcw_committed, entry_ct, started_rt]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hdom,_⟩ := has
  have aux : ∀ (T : txid) (K : key) (x : ℤ), 1 ≤ x → x ≤ ((st.ops T).length : ℤ) →
      th.operationKind (listNth (st.ops T) x) = OpKind.write →
      th.operationKey (listNth (st.ops T) x) = K →
      ∃ I : ℤ, 1 ≤ I ∧ I ≤ ((st.log (st.catalog K)).length : ℤ) ∧
        th.logTxn (listNth (st.log (st.catalog K)) I) = T ∧
        ¬ th.logKind (listNth (st.log (st.catalog K)) I) = LogKind.prepare ∧
        FinMap.has K (th.logData (listNth (st.log (st.catalog K)) I)) = true := by
    intro T K x hx1 hx2 hxk hxK
    obtain ⟨hc, hlo, hhi⟩ := h_ops_cover T x hx1 hx2
    generalize hs : st.catalog (th.operationKey (listNth (st.ops T) x)) = s at hc hlo hhi
    have hb := h_ops_block s T (x - st.gOff s T) hc (by omega) (by omega)
    simp only [add_sub_cancel] at hb
    rw [hb] at hxk hxK
    have hw := h_ops_write_in_snap s T (x - st.gOff s T) (Or.inr hc) (by omega) (by omega) hxk
    rw [hxK] at hw
    rw [hb, hxK] at hs
    subst hs
    obtain ⟨I, hI1, hI2, hI3, hI4⟩ := h_committed_has_entry _ T hc
    obtain ⟨_, hdata, _⟩ := h_log_commit_entry _ I hI1 hI2 hI4
    refine ⟨I, hI1, hI2, hI3, hI4, ?_⟩
    rw [hdata, hdom, hI3]
    exact hw
  intro hne x1 hx11 hx12 hk1 hK1 x2 hx21 hx22 hk2 hK2
  obtain ⟨I1, h11, h12, h13, h14, h15⟩ := aux T1 K x1 hx11 hx12 hk1 hK1
  obtain ⟨I2, h21, h22, h23, h24, h25⟩ := aux T2 K x2 hx21 hx22 hk2 hK2
  have hcm1 := (h_log_commit_entry _ I1 h11 h12 h14).1
  have hcm2 := (h_log_commit_entry _ I2 h21 h22 h24).1
  rw [h13] at hcm1
  rw [h23] at hcm2
  have hne' : I1 ≠ I2 := by
    intro h
    subst h
    exact hne (h13.symm.trans h23)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · left
    have := h_fcw_committed _ I1 I2 K h11 hlt h22 h14 h24 h15 h25
    rw [h23, h_started_rt _ T2 (Or.inr (Or.inl hcm2))] at this
    have e := h_entry_ct _ I1 K h11 h12 h14 h15
    rw [h13] at e
    omega
  · right
    have := h_fcw_committed _ I2 I1 K h21 hgt h12 h24 h14 h25 h15
    rw [h13, h_started_rt _ T1 (Or.inr (Or.inl hcm1))] at this
    have e := h_entry_ct _ I2 K h21 h22 h24 h25
    rw [h23] at e
    omega

@[veil]
theorem ops_read_latest_derived (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
          (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub
          th) →
        (@read_ops_current ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
            router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
            (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
            commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
            versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
            (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
            (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
            (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
            snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
            (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
            (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
            (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.timestampMembers)
            (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
            (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
            (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
            (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
            (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
            (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
            χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@started_rt ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
              router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
              (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
              commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
              versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
              (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
              (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
              (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
              snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
              (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
              (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
              (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.timestampMembers)
              (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
              (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
              (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
              (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
              (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
              (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
              χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@ops_cover ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
                (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
                (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
                snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                (@_root_.MongoDB_v3.proof_inst.timestamps)
                (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
                χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
              (@ops_block ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                  router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
                  (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                  commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                  versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                  (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                  (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                  logEntry_inhabited (List logEntry)
                  (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
                  snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                  (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                  (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                  (@_root_.MongoDB_v3.proof_inst.timestamps)
                  (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                  (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                  (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                  status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                (@ops_block_bounds ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                    router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
                    (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                    commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                    versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                    (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                    (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                    logEntry_inhabited (List logEntry)
                    (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                    writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                    (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                    (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                    (@_root_.MongoDB_v3.proof_inst.timestamps)
                    (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                    (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                    (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                    (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                    (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                    (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                    (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                    status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                  (@log_commit_entry ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                      router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq
                      operation_inhabited (List operation)
                      (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                      commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                      versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                      (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                      (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                      logEntry_inhabited (List logEntry)
                      (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                      writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                      (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                      (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                      (@_root_.MongoDB_v3.proof_inst.timestamps)
                      (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                      (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                      (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                      (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                      (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                      (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                      (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                      status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                    (@snap_write_value ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                        router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq
                        operation_inhabited (List operation)
                        (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                        commitStamp_inhabited (List txid)
                        (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                        versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited
                        (List shard) (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                        request_inhabited (List request)
                        (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                        logEntry_inhabited (List logEntry)
                        (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                        writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                        (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                        (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                        (@_root_.MongoDB_v3.proof_inst.timestamps)
                        (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                        (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                        (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                        (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                        (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                        (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                        (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                        status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                      (@snap_write_in_ops ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                          router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq
                          operation_inhabited (List operation)
                          (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                          commitStamp_inhabited (List txid)
                          (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited
                          (List shard) (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                          request_inhabited (List request)
                          (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                          logEntry_inhabited (List logEntry)
                          (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                          writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                          (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                          (@_root_.MongoDB_v3.proof_inst.timestamps)
                          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                          status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                        (@ops_write_in_snap ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                            router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq
                            operation_inhabited (List operation)
                            (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                            (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                            commitStamp_inhabited (List txid)
                            (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                            (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                            versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited
                            (List shard) (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                            (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                            request_inhabited (List request)
                            (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                            (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                            logEntry_inhabited (List logEntry)
                            (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                            (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                            writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                            (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                            (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                            (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                            (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                            (@_root_.MongoDB_v3.proof_inst.timestamps)
                            (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                            (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                            (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                            (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                            (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                            (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                            (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                            (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                            status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                          (@committed_has_entry ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                              router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation
                              operation_dec_eq operation_inhabited (List operation)
                              (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                              commitStamp_inhabited (List txid)
                              (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                              versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited
                              (List shard) (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                              request_inhabited (List request)
                              (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                              logEntry_inhabited (List logEntry)
                              (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                              writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                              (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                              (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                              (@_root_.MongoDB_v3.proof_inst.timestamps)
                              (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                              (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                              (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                              (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                              (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                              (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                              (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                              (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq
                              status_inhabited status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                            (@entry_ct ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                                router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation
                                operation_dec_eq operation_inhabited (List operation)
                                (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                                (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                                commitStamp_inhabited (List txid)
                                (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                                (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                                versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited
                                (List shard) (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                                (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                                request_inhabited (List request)
                                (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                                (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                                logEntry_inhabited (List logEntry)
                                (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                                writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                                (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                                (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                                (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                                (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                                (@_root_.MongoDB_v3.proof_inst.timestamps)
                                (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                                (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                                (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                                (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                                (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                                (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                                (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                                (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq
                                status_inhabited status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                              (@fcw_committed ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                                  router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation
                                  operation_dec_eq operation_inhabited (List operation)
                                  (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                                  (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp
                                  commitStamp_dec_eq commitStamp_inhabited (List txid)
                                  (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                                  (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue
                                  versionValue_dec_eq versionValue_inhabited participantSeq participantSeq_dec_eq
                                  participantSeq_inhabited (List shard)
                                  (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                                  (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                                  request_inhabited (List request)
                                  (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                                  (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                                  logEntry_inhabited (List logEntry)
                                  (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                  (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                                  writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                                  (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                                  (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                                  (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                                  (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                                  (@_root_.MongoDB_v3.proof_inst.timestamps)
                                  (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                                  (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                                  (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                                  (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                                  (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                                  (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                                  (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                                  (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq
                                  status_inhabited status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                (@commit_entry_unique ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited
                                    router router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation
                                    operation_dec_eq operation_inhabited (List operation)
                                    (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp
                                    commitStamp_dec_eq commitStamp_inhabited (List txid)
                                    (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue
                                    versionValue_dec_eq versionValue_inhabited participantSeq participantSeq_dec_eq
                                    participantSeq_inhabited (List shard)
                                    (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                                    request_inhabited (List request)
                                    (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry
                                    logEntry_dec_eq logEntry_inhabited (List logEntry)
                                    (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                                    writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                                    (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                                    (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                                    (@_root_.MongoDB_v3.proof_inst.timestamps)
                                    (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                                    (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                                    (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                                    (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                                    (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                                    (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                                    (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq
                                    status_inhabited status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                  (@ops_read_latest ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited
                                    router router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation
                                    operation_dec_eq operation_inhabited (List operation)
                                    (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp
                                    commitStamp_dec_eq commitStamp_inhabited (List txid)
                                    (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue
                                    versionValue_dec_eq versionValue_inhabited participantSeq participantSeq_dec_eq
                                    participantSeq_inhabited (List shard)
                                    (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                                    request_inhabited (List request)
                                    (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry
                                    logEntry_dec_eq logEntry_inhabited (List logEntry)
                                    (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                                    writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                                    (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                                    (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                                    (@_root_.MongoDB_v3.proof_inst.timestamps)
                                    (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                                    (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                                    (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                                    (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                                    (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                                    (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                                    (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                                    (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq
                                    status_inhabited status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [read_ops_current, started_rt, ops_cover, ops_block, ops_block_bounds, log_commit_entry, snap_write_value, ops_write_in_snap, committed_has_entry, entry_ct, fcw_committed]
  intro hI1 hI2 hread hnw i3 hi1 hi2 hik hikey hct3
  have hvd : ∀ t, ¬ th.txnVersion t = th.noVersion := has.2.1
  have hvi : ∀ t u, th.txnVersion t = th.txnVersion u → t = u := has.2.2.1
  have hwd : ∀ (m : snapshotMap) (k : key), FinMap.has k (th.snapshotWrites m) = th.snapshotHasWrite m k := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwv : ∀ (m : snapshotMap) (k : key), th.snapshotHasWrite m k = true → FinMap.lookup (th.snapshotWrites m) k = th.snapshotAt m k := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hz : ∀ (l : List logEntry) (k : key) (ts : ℤ), th.logReadPrefix l k ts 0 = th.noVersion := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hh := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hm := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear has
  obtain ⟨hcomm, hoff, hend⟩ := h_ops_cover T I hI1 hI2
  generalize hk : th.operationKey (listNth (st.ops T) I) = k at hcomm hoff hend hnw hikey
  generalize hs : st.catalog k = s at hcomm hoff hend
  have hb := h_ops_block_bounds s T hcomm
  have hJ1 : 1 ≤ I - st.gOff s T := by omega
  have hJ2 : I - st.gOff s T ≤ ↑(st.shardOps s T).length := by omega
  have hblk : listNth (st.ops T) I = listNth (st.shardOps s T) (I - st.gOff s T) := by
    rw [← h_ops_block s T _ hcomm hJ1 hJ2]; congr 1; omega
  rw [hblk] at hread hk ⊢
  have hnw' : ∀ J, 1 ≤ J → J < I - st.gOff s T → th.operationKind (listNth (st.shardOps s T) J) = OpKind.write → ¬ th.operationKey (listNth (st.shardOps s T) J) = th.operationKey (listNth (st.shardOps s T) (I - st.gOff s T)) := by
    intro J h1 h2 h3
    rw [hk]
    rw [← h_ops_block s T J hcomm h1 (by omega)] at h3 ⊢
    exact hnw _ (by omega) (by omega) h3
  have hrc := h_read_ops_current s T _ (Or.inr hcomm) hJ1 hJ2 hread hnw'
  rw [hk] at hrc
  rw [hrc]
  have hrt := h_started_rt s T (Or.inr (Or.inl hcomm))
  have hlen0 : (0:ℤ) ≤ ↑(st.log s).length := by omega
  have hhit' : ∀ i, 1 ≤ i → i ≤ ↑(st.log s).length → (¬th.logKind (listNth (st.log s) i) = LogKind.prepare ∧ FinMap.has k (th.logData (listNth (st.log s) i)) = true ∧ th.logTs (listNth (st.log s) i) ≤ st.snapTs s T) → th.logReadPrefix (st.log s) k (st.snapTs s T) i = FinMap.lookup (th.logData (listNth (st.log s) i)) k :=
    fun i h1 h2 hc => hh _ _ _ _ h1 h2 hc.1 hc.2.1 hc.2.2
  have hmiss' : ∀ i, 1 ≤ i → i ≤ ↑(st.log s).length → ¬(¬th.logKind (listNth (st.log s) i) = LogKind.prepare ∧ FinMap.has k (th.logData (listNth (st.log s) i)) = true ∧ th.logTs (listNth (st.log s) i) ≤ st.snapTs s T) → th.logReadPrefix (st.log s) k (st.snapTs s T) i = th.logReadPrefix (st.log s) k (st.snapTs s T) (i - 1) :=
    fun i h1 h2 hc => hm _ _ _ _ h1 h2 (fun a b => by by_contra hx; exact hc ⟨a, b, by omega⟩)
  obtain ⟨hc3, ho3, he3⟩ := h_ops_cover T3 i3 hi1 hi2
  rw [hikey, hs] at hc3 ho3 he3
  have hob3 := h_ops_block s T3 (i3 - st.gOff s T3) hc3 (by omega) (by omega)
  have hidx : st.gOff s T3 + (i3 - st.gOff s T3) = i3 := by omega
  rw [hidx] at hob3
  rw [hob3] at hik hikey
  have hsw := h_ops_write_in_snap s T3 _ (Or.inr hc3) (by omega) (by omega) hik
  rw [hikey] at hsw
  obtain ⟨e3, he31, he32, he3t, he3k⟩ := h_committed_has_entry s T3 hc3
  obtain ⟨-, hd3, -⟩ := h_log_commit_entry s e3 he31 he32 he3k
  have hhas3 : FinMap.has k (th.logData (listNth (st.log s) e3)) = true := by
    rw [hd3, hwd, he3t]; exact hsw
  have hct_e3 := h_entry_ct s e3 k he31 he32 he3k hhas3
  rw [he3t] at hct_e3
  obtain ⟨m, hm1, hm2, hle, ⟨hmk, hmh, hmts⟩, hmv, -⟩ := lrp_some_hit (fun n => th.logReadPrefix (st.log s) k (st.snapTs s T) n) th.noVersion (fun i => ¬th.logKind (listNth (st.log s) i) = LogKind.prepare ∧ FinMap.has k (th.logData (listNth (st.log s) i)) = true ∧ th.logTs (listNth (st.log s) i) ≤ st.snapTs s T) (fun i => FinMap.lookup (th.logData (listNth (st.log s) i)) k) _ (hz _ _ _) hhit' hmiss' e3 he31 he32 ⟨he3k, hhas3, by omega⟩
  have hmv' : th.logReadPrefix (st.log s) k (st.snapTs s T) ↑(st.log s).length = FinMap.lookup (th.logData (listNth (st.log s) m)) k := hmv
  have hmh0 := hmh
  obtain ⟨hcm, hdata, hts⟩ := h_log_commit_entry s m hm1 hm2 hmk
  have hctm := h_entry_ct s m k hm1 hm2 hmk hmh
  rw [hdata] at hmh hmv'
  rw [hwd] at hmh
  rw [hwv _ _ hmh, h_snap_write_value _ _ _ hmh] at hmv'
  rw [hmv']
  refine ⟨hvd _, fun T2 hT2 => ?_⟩
  have hTe := hvi _ _ hT2
  subst hTe
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hf := h_fcw_committed s e3 m k he31 hlt hm2 he3k hmk hhas3 hmh0
    omega
  · subst heq
    omega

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
          (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub
          th) →
        (@done_has_ops ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
            router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
            (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
            commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
            versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
            (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
            (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
            (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
            snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
            (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
            (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
            (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.timestampMembers)
            (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
            (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
            (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
            (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
            (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
            (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
            χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@done_nodup ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
              router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
              (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
              commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
              versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
              (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
              (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
              (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
              snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
              (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
              (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
              (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
              (@_root_.MongoDB_v3.proof_inst.timestampMembers)
              (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
              (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
              (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
              (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
              (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
              (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
              χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@done_ct ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
                (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
                (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
                snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                (@_root_.MongoDB_v3.proof_inst.timestamps)
                (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
                χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
              (@ww_order ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                  router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
                  (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                  commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                  versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                  (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                  (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                  logEntry_inhabited (List logEntry)
                  (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
                  snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                  (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                  (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                  (@_root_.MongoDB_v3.proof_inst.timestamps)
                  (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                  (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                  (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                  (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                  (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                  status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                (@ops_local_read ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
                    router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
                    (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                    commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                    versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                    (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                    (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                    logEntry_inhabited (List logEntry)
                    (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                    writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                    (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                    (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                    (@_root_.MongoDB_v3.proof_inst.timestamps)
                    (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                    (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                    (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                    (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                    (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                    (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                    (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                    (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                    status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                  (@ops_write_value ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                      router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq
                      operation_inhabited (List operation)
                      (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                      commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                      versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
                      (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
                      (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                      logEntry_inhabited (List logEntry)
                      (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                      writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                      (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                      (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                      (@_root_.MongoDB_v3.proof_inst.timestamps)
                      (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                      (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                      (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                      (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                      (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                      (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                      (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                      (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                      status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                    (@ops_read_visible ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                        router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq
                        operation_inhabited (List operation)
                        (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                        commitStamp_inhabited (List txid)
                        (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                        versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited
                        (List shard) (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                        request_inhabited (List request)
                        (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                        logEntry_inhabited (List logEntry)
                        (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                        writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                        (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                        (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                        (@_root_.MongoDB_v3.proof_inst.timestamps)
                        (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                        (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                        (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                        (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                        (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                        (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                        (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                        (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                        status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                      (@ops_read_latest ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                          router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq
                          operation_inhabited (List operation)
                          (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                          commitStamp_inhabited (List txid)
                          (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited
                          (List shard) (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                          request_inhabited (List request)
                          (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                          logEntry_inhabited (List logEntry)
                          (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                          writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                          (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                          (@_root_.MongoDB_v3.proof_inst.timestamps)
                          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                          status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                        (@SnapshotIsolation ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router
                          router_dec_eq router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq
                          operation_inhabited (List operation)
                          (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
                          commitStamp_inhabited (List txid)
                          (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
                          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited
                          (List shard) (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq
                          request_inhabited (List request)
                          (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq
                          logEntry_inhabited (List logEntry)
                          (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq
                          writeMap_inhabited snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
                          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited) (Finset commitStamp)
                          (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp)
                          (@_root_.MongoDB_v3.proof_inst.timestamps)
                          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
                          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
                          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
                          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
                          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
                          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
                          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
                          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited
                          status_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [done_has_ops, done_nodup, done_ct, ww_order, ops_local_read, ops_write_value, ops_read_visible, ops_read_latest]
  exact SI_main has.1 h_done_has_ops h_done_nodup h_done_ct h_ww_order h_ops_local_read h_ops_write_value h_ops_read_visible h_ops_read_latest

@[veil]
theorem ShardTxnCommit_log_txn_started (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v3.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v3.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@log_txn_started ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [log_txn_started]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcf,hdf,_,_,happ,hlast,_⟩ := has
  intro hsh a ha
  by_cases hc : a = th.noCommitStamp
  · rw [if_pos hc]
    intro mx hm1 hm2 hst hact hnp hnab hww S I hI1 hI2
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, true_implies, List.length_append, List.length_singleton] at hI2 ⊢
      by_cases hIl : I ≤ ((st.log s).length : ℤ)
      · rw [happ (st.log s) _ I hI1 hIl]
        have h := h_log_txn_started s I hI1 hIl
        by_cases ht : tid = th.logTxn (listNth (st.log s) I)
        · simp [ht]
        · simp [ht]
          tauto
      · have : I = ((st.log s).length : ℤ) + 1 := by push_cast at hI2; omega
        rw [this, hlast]
        simp [(hcf _ _ _).2.2.1]
    · simp only [if_neg hS] at hI2 ⊢
      simp [hS]
      exact h_log_txn_started S I hI1 hI2
  · rw [if_neg hc]
    intro h1 h2 h3 h4 h5 hww S I hI1 hI2
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, true_implies, List.length_append, List.length_singleton] at hI2 ⊢
      by_cases hIl : I ≤ ((st.log s).length : ℤ)
      · rw [happ (st.log s) _ I hI1 hIl]
        have h := h_log_txn_started s I hI1 hIl
        by_cases ht : tid = th.logTxn (listNth (st.log s) I)
        · simp [ht]
        · simp [ht]
          tauto
      · have : I = ((st.log s).length : ℤ) + 1 := by push_cast at hI2; omega
        rw [this, hlast]
        simp [(hdf _ _ _ _).2.2.1]
    · simp only [if_neg hS] at hI2 ⊢
      simp [hS]
      exact h_log_txn_started S I hI1 hI2

@[veil]
theorem ShardTxnCommit_fcw_active (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v3.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v3.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@fcw_active ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [fcw_active, one_writer]
  have hlb : ∀ (s : List logEntry) (x : logEntry) (i : ℤ), 1 ≤ i → i ≤ ↑s.length → listNth (s ++ [x]) i = listNth s i := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hll : ∀ (s : List logEntry) (x : logEntry), listNth (s ++ [x]) (↑s.length + 1) = x := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcf := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdf := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwd : ∀ (m : snapshotMap) (k : key), FinMap.has k (th.snapshotWrites m) = th.snapshotHasWrite m k := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear has
  intro hst c hc
  split_ifs with hc0
  · intro mx hmx1 hmx2 hstable hact hnp hna hwe S T I K hne hTa hTna hw hI1 hI2 hk hd
    by_cases hS : s = S
    · subst hS
      have hT : tid ≠ T := hne rfl
      simp only [↓reduceIte, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hI2 hk hd ⊢
      by_cases hI : I ≤ ↑(st.log s).length
      · rw [hlb _ _ _ hI1 hI] at hk hd ⊢
        exact h_fcw_active s T I K hTa hTna hw hI1 hI hk hd
      · have hIe : I = ↑(st.log s).length + 1 := by omega
        subst hIe
        rw [hll, (hcf _ _ _).2.2.2, hwd] at hd
        have := h_one_writer s tid T K hT hact hTa hd
        rw [hw] at this
        exact absurd this (by decide)
    · simp only [hS, ↓reduceIte] at hI2 hk hd ⊢
      exact h_fcw_active S T I K hTa hTna hw hI1 hI2 hk hd
  · intro hstable hact hprep hna hge hwe S T I K hne hTa hTna hw hI1 hI2 hk hd
    by_cases hS : s = S
    · subst hS
      have hT : tid ≠ T := hne rfl
      simp only [↓reduceIte, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hI2 hk hd ⊢
      by_cases hI : I ≤ ↑(st.log s).length
      · rw [hlb _ _ _ hI1 hI] at hk hd ⊢
        exact h_fcw_active s T I K hTa hTna hw hI1 hI hk hd
      · have hIe : I = ↑(st.log s).length + 1 := by omega
        subst hIe
        rw [hll, (hdf _ _ _ _).2.2.2.1, hwd] at hd
        have := h_one_writer s tid T K hT hact hTa hd
        rw [hw] at this
        exact absurd this (by decide)
    · simp only [hS, ↓reduceIte] at hI2 hk hd ⊢
      exact h_fcw_active S T I K hTa hTna hw hI1 hI2 hk hd

@[veil]
theorem ShardTxnCommit_log_prepare_entry (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v3.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v3.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@log_prepare_entry ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [log_prepare_entry]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcf,hdf,_,_,happ,hlast,_⟩ := has
  intro hsh a ha
  by_cases hc : a = th.noCommitStamp
  · rw [if_pos hc]
    intro mx hm1 hm2 hst hact hnp hnab hww S I hI1 hI2
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, true_implies, List.length_append, List.length_singleton] at hI2 ⊢
      by_cases hIl : I ≤ ((st.log s).length : ℤ)
      · rw [happ (st.log s) _ I hI1 hIl]
        exact h_log_prepare_entry s I hI1 hIl
      · have : I = ((st.log s).length : ℤ) + 1 := by push_cast at hI2; omega
        rw [this, hlast, (hcf _ _ _).1]
        intro h
        cases h
    · simp only [if_neg hS] at hI2 ⊢
      exact h_log_prepare_entry S I hI1 hI2
  · rw [if_neg hc]
    intro h1 h2 h3 h4 h5 hww S I hI1 hI2
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, true_implies, List.length_append, List.length_singleton] at hI2 ⊢
      by_cases hIl : I ≤ ((st.log s).length : ℤ)
      · rw [happ (st.log s) _ I hI1 hIl]
        exact h_log_prepare_entry s I hI1 hIl
      · have : I = ((st.log s).length : ℤ) + 1 := by push_cast at hI2; omega
        rw [this, hlast, (hdf _ _ _ _).1]
        intro h
        cases h
    · simp only [if_neg hS] at hI2 ⊢
      exact h_log_prepare_entry S I hI1 hI2

@[veil]
theorem ShardTxnCommit_fcw_committed (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v3.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v3.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@fcw_committed ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [fcw_active, fcw_committed]
  have hlb : ∀ (s : List logEntry) (x : logEntry) (i : ℤ), 1 ≤ i → i ≤ ↑s.length → listNth (s ++ [x]) i = listNth s i := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hll : ∀ (s : List logEntry) (x : logEntry), listNth (s ++ [x]) (↑s.length + 1) = x := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcf := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdf := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwd : ∀ (m : snapshotMap) (k : key), FinMap.has k (th.snapshotWrites m) = th.snapshotHasWrite m k := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear has
  intro hst c hc
  split_ifs with hc0
  · intro mx hmx1 hmx2 hstable hact hnp hna hwe S I J K hI1 hIJ hJ2 hkI hkJ hdI hdJ
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hJ2 hkI hkJ hdI hdJ ⊢
      have hI : I ≤ ↑(st.log s).length := by omega
      rw [hlb _ _ _ hI1 hI] at hkI hdI ⊢
      by_cases hJ : J ≤ ↑(st.log s).length
      · rw [hlb _ _ _ (by omega) hJ] at hkJ hdJ ⊢
        exact h_fcw_committed s I J K hI1 hIJ hJ hkI hkJ hdI hdJ
      · have hJe : J = ↑(st.log s).length + 1 := by omega
        subst hJe
        rw [hll, (hcf _ _ _).2.2.2, hwd] at hdJ
        rw [hll, (hcf _ _ _).2.2.1]
        exact h_fcw_active s tid I K hact hna hdJ hI1 hI hkI hdI
    · simp only [hS, ↓reduceIte] at hJ2 hkI hkJ hdI hdJ ⊢
      exact h_fcw_committed S I J K hI1 hIJ hJ2 hkI hkJ hdI hdJ
  · intro hstable hact hprep hna hge hwe S I J K hI1 hIJ hJ2 hkI hkJ hdI hdJ
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hJ2 hkI hkJ hdI hdJ ⊢
      have hI : I ≤ ↑(st.log s).length := by omega
      rw [hlb _ _ _ hI1 hI] at hkI hdI ⊢
      by_cases hJ : J ≤ ↑(st.log s).length
      · rw [hlb _ _ _ (by omega) hJ] at hkJ hdJ ⊢
        exact h_fcw_committed s I J K hI1 hIJ hJ hkI hkJ hdI hdJ
      · have hJe : J = ↑(st.log s).length + 1 := by omega
        subst hJe
        rw [hll, (hdf _ _ _ _).2.2.2.1, hwd] at hdJ
        rw [hll, (hdf _ _ _ _).2.2.1]
        exact h_fcw_active s tid I K hact hna hdJ hI1 hI hkI hdI
    · simp only [hS, ↓reduceIte] at hJ2 hkI hkJ hdI hdJ ⊢
      exact h_fcw_committed S I J K hI1 hIJ hJ2 hkI hkJ hdI hdJ

@[veil]
theorem ShardTxnCommit_local_entry_mode (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v3.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v3.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@local_entry_mode ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [local_entry_mode, local_stamp_mode]
  have hlb : ∀ (s : List logEntry) (x : logEntry) (i : ℤ), 1 ≤ i → i ≤ ↑s.length → listNth (s ++ [x]) i = listNth s i := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hll : ∀ (s : List logEntry) (x : logEntry), listNth (s ++ [x]) (↑s.length + 1) = x := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcf := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdf := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear has
  intro hst c hc
  split_ifs with hc0
  · intro mx hmx1 hmx2 hstable hact hnp hna hwe S I R hI1 hI2 hk hr
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hI2 hk hr ⊢
      by_cases hI : I ≤ ↑(st.log s).length
      · rw [hlb _ _ _ hI1 hI] at hk hr ⊢
        exact h_local_entry_mode s I R hI1 hI hk hr
      · have hIe : I = ↑(st.log s).length + 1 := by omega
        subst hIe
        rw [hll, (hcf _ _ _).2.2.1] at hr ⊢
        subst hc0
        rcases h_local_stamp_mode s tid R hc hr with hp | hm
        · rw [hnp hact] at hp; exact absurd hp (by decide)
        · exact hm
    · simp only [hS, ↓reduceIte] at hI2 hk hr ⊢
      exact h_local_entry_mode S I R hI1 hI2 hk hr
  · intro hstable hact hprep hna hge hwe S I R hI1 hI2 hk hr
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hI2 hk hr ⊢
      by_cases hI : I ≤ ↑(st.log s).length
      · rw [hlb _ _ _ hI1 hI] at hk hr ⊢
        exact h_local_entry_mode s I R hI1 hI hk hr
      · have hIe : I = ↑(st.log s).length + 1 := by omega
        subst hIe
        rw [hll, (hdf _ _ _ _).1] at hk
        exact absurd hk (by decide)
    · simp only [hS, ↓reduceIte] at hI2 hk hr ⊢
      exact h_local_entry_mode S I R hI1 hI2 hk hr

@[veil]
theorem ShardTxnCommit_log_commit_entry (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v3.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v3.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@log_commit_entry ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [log_commit_entry, prepared_ts]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcf,hdf,_,_,happ,hlast,_⟩ := has
  intro hsh a ha
  by_cases hc : a = th.noCommitStamp
  · rw [if_pos hc]
    intro mx hm1 hm2 hst hact hnp hnab hww S I hI1 hI2
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, true_implies, List.length_append, List.length_singleton] at hI2 ⊢
      by_cases hIl : I ≤ ((st.log s).length : ℤ)
      · rw [happ (st.log s) _ I hI1 hIl]
        intro hk
        obtain ⟨x, y, z⟩ := h_log_commit_entry s I hI1 hIl hk
        exact ⟨fun _ => x, y, z⟩
      · have : I = ((st.log s).length : ℤ) + 1 := by push_cast at hI2; omega
        rw [this, hlast]
        simp only [(hcf _ _ _).1, (hcf _ _ _).2.1, (hcf _ _ _).2.2.1, (hcf _ _ _).2.2.2]
        intro _
        refine ⟨fun h => (h trivial).elim, trivial, ?_⟩
        have := hm2 tid hact
        omega
    · simp only [if_neg hS] at hI2 ⊢
      intro hk
      obtain ⟨x, y, z⟩ := h_log_commit_entry S I hI1 hI2 hk
      exact ⟨fun _ => x, y, z⟩
  · rw [if_neg hc]
    intro h1 h2 h3 h4 h5 hww S I hI1 hI2
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, true_implies, List.length_append, List.length_singleton] at hI2 ⊢
      by_cases hIl : I ≤ ((st.log s).length : ℤ)
      · rw [happ (st.log s) _ I hI1 hIl]
        intro hk
        obtain ⟨x, y, z⟩ := h_log_commit_entry s I hI1 hIl hk
        exact ⟨fun _ => x, y, z⟩
      · have : I = ((st.log s).length : ℤ) + 1 := by push_cast at hI2; omega
        rw [this, hlast]
        simp only [(hdf _ _ _ _).1, (hdf _ _ _ _).2.1, (hdf _ _ _ _).2.2.1, (hdf _ _ _ _).2.2.2.1]
        intro _
        refine ⟨fun h => (h trivial).elim, trivial, ?_⟩
        have := h_prepared_ts s tid h3
        omega
    · simp only [if_neg hS] at hI2 ⊢
      intro hk
      obtain ⟨x, y, z⟩ := h_log_commit_entry S I hI1 hI2 hk
      exact ⟨fun _ => x, y, z⟩

@[veil]
theorem ShardTxnCommit_log_durable_prepared (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v3.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v3.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@log_durable_prepared ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [log_durable_prepared]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcf,hdf,_,_,happ,hlast,_⟩ := has
  intro hsh a ha
  by_cases hc : a = th.noCommitStamp
  · rw [if_pos hc]
    intro mx hm1 hm2 hst hact hnp hnab hww S I hI1 hI2
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, true_implies, List.length_append, List.length_singleton] at hI2 ⊢
      by_cases hIl : I ≤ ((st.log s).length : ℤ)
      · rw [happ (st.log s) _ I hI1 hIl]
        exact h_log_durable_prepared s I hI1 hIl
      · have : I = ((st.log s).length : ℤ) + 1 := by push_cast at hI2; omega
        rw [this, hlast, (hcf _ _ _).1]
        intro h
        cases h
    · simp only [if_neg hS] at hI2 ⊢
      exact h_log_durable_prepared S I hI1 hI2
  · rw [if_neg hc]
    intro h1 h2 h3 h4 h5 hww S I hI1 hI2
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, true_implies, List.length_append, List.length_singleton] at hI2 ⊢
      by_cases hIl : I ≤ ((st.log s).length : ℤ)
      · rw [happ (st.log s) _ I hI1 hIl]
        exact h_log_durable_prepared s I hI1 hIl
      · have : I = ((st.log s).length : ℤ) + 1 := by push_cast at hI2; omega
        rw [this, hlast, (hdf _ _ _ _).1, (hdf _ _ _ _).2.2.1]
        intro _
        exact h3
    · simp only [if_neg hS] at hI2 ⊢
      exact h_log_durable_prepared S I hI1 hI2

@[veil]
theorem votes_max_exists_derived (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
          (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum ρ_sub
          th) →
        (@coord_vote ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
            router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
            (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
            commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
            versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
            (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
            (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
            (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
            snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
            (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
            (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
            (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.timestampMembers)
            (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
            (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
            (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
            (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
            (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
            (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
            χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@votes_max_exists ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
            router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
            (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq
            commitStamp_inhabited (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
            versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
            (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
            (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
            (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
            snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
            (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
            (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
            (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
            (@_root_.MongoDB_v3.proof_inst.timestampMembers)
            (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
            (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
            (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
            (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
            (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
            (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
            χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [coord_vote]
  have hs : ∀ (s : List shard) (x : shard), th.hasShard s x = true ↔ ∃ i : ℤ, 1 ≤ i ∧ i ≤ (s.length : ℤ) ∧ listNth s i = x := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmx : ∀ (f : ℤ → ℤ) (n : ℕ), ∃ i : ℤ, 1 ≤ i ∧ i ≤ (n:ℤ) + 1 ∧ ∀ j : ℤ, 1 ≤ j → j ≤ (n:ℤ) + 1 → f j ≤ f i := by
    intro f n
    induction n with
    | zero =>
      refine ⟨1, by omega, by omega, fun j h1 h2 => ?_⟩
      have : j = 1 := by omega
      subst this
      exact le_refl _
    | succ m ih =>
      obtain ⟨i, h1, h2, h3⟩ := ih
      by_cases hc : f ((m:ℤ)+1+1) ≤ f i
      · refine ⟨i, h1, by push_cast; omega, fun j hj1 hj2 => ?_⟩
        by_cases hj : j = (m:ℤ)+1+1
        · subst hj; exact hc
        · exact h3 j hj1 (by push_cast at hj2; omega)
      · refine ⟨(m:ℤ)+1+1, by omega, by push_cast; omega, fun j hj1 hj2 => ?_⟩
        by_cases hj : j = (m:ℤ)+1+1
        · subst hj; exact le_refl _
        · have := h3 j hj1 (by push_cast at hj2; omega); omega
  have key : ∀ (C : shard) (T : txid) (Q1 : shard), th.hasShard (st.coordParticipants C T) Q1 = true →
      (∀ Q : shard, th.hasShard (st.coordParticipants C T) Q = true → ∃ Y, Y ∈ st.coordVotes C T Q) →
      ∃ X, (∃ Q, X ∈ st.coordVotes C T Q) ∧ ∀ (Q : shard), ∀ Y ∈ st.coordVotes C T Q, Y ≤ X := by
    intro C T Q1 hQ1 hall
    obtain ⟨i1, h1, h2, h3⟩ := (hs _ _).1 hQ1
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (st.coordParticipants C T).length = n + 1 := ⟨(st.coordParticipants C T).length - 1, by omega⟩
    obtain ⟨i0, hi01, hi02, hmax⟩ := hmx (fun i => st.snapPrepareTs (listNth (st.coordParticipants C T) i) T) n
    have hQ0 : th.hasShard (st.coordParticipants C T) (listNth (st.coordParticipants C T) i0) = true := (hs _ _).2 ⟨i0, hi01, by omega, rfl⟩
    obtain ⟨Y0, hY0⟩ := hall _ hQ0
    have hc0 := h_coord_vote _ _ _ _ hY0
    refine ⟨Y0, ⟨_, hY0⟩, ?_⟩
    intro Q Y hY
    have hc := h_coord_vote _ _ _ _ hY
    obtain ⟨j, hj1, hj2, hj3⟩ := (hs _ _).1 hc.2.2.2
    have := hmax j hj1 (by omega)
    rw [hj3] at this
    rw [hc.2.1, hc0.2.1]
    exact this
  intro Q1 hQ1 hall
  exact key _ _ Q1 hQ1 hall

@[veil]
theorem ShardTxnCommit_log_local_unprepared (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v3.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v3.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@log_local_unprepared ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [log_local_unprepared]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcf,hdf,_,_,happ,hlast,_⟩ := has
  intro hsh a ha
  by_cases hc : a = th.noCommitStamp
  · rw [if_pos hc]
    intro mx hm1 hm2 hst hact hnp hnab hww S I hI1 hI2
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, true_implies, List.length_append, List.length_singleton] at hI2 ⊢
      by_cases hIl : I ≤ ((st.log s).length : ℤ)
      · rw [happ (st.log s) _ I hI1 hIl]
        exact h_log_local_unprepared s I hI1 hIl
      · have : I = ((st.log s).length : ℤ) + 1 := by push_cast at hI2; omega
        rw [this, hlast, (hcf _ _ _).1, (hcf _ _ _).2.2.1]
        intro _
        simpa using hnp hact
    · simp only [if_neg hS] at hI2 ⊢
      exact h_log_local_unprepared S I hI1 hI2
  · rw [if_neg hc]
    intro h1 h2 h3 h4 h5 hww S I hI1 hI2
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, true_implies, List.length_append, List.length_singleton] at hI2 ⊢
      by_cases hIl : I ≤ ((st.log s).length : ℤ)
      · rw [happ (st.log s) _ I hI1 hIl]
        exact h_log_local_unprepared s I hI1 hIl
      · have : I = ((st.log s).length : ℤ) + 1 := by push_cast at hI2; omega
        rw [this, hlast, (hdf _ _ _ _).1]
        intro h
        cases h
    · simp only [if_neg hS] at hI2 ⊢
      exact h_log_local_unprepared S I hI1 hI2

@[veil]
theorem ShardTxnCommit_snapshot_current (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v3.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v3.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@snapshot_current ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [snapshot_current, read_prefix_append, prepared_has_entry]
  have hlb : ∀ (s : List logEntry) (x : logEntry) (i : ℤ), 1 ≤ i → i ≤ ↑s.length → listNth (s ++ [x]) i = listNth s i := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hll : ∀ (s : List logEntry) (x : logEntry), listNth (s ++ [x]) (↑s.length + 1) = x := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcf := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdf := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwd : ∀ (m : snapshotMap) (k : key), FinMap.has k (th.snapshotWrites m) = th.snapshotHasWrite m k := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hm := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear has
  intro hst c hc
  split_ifs with hc0
  · intro mx hmx1 hmx2 hstable hact hnp hna hwe S T K hne hTa hnw hnr
    by_cases hS : s = S
    · subst hS
      have hT : tid ≠ T := hne rfl
      generalize he : th.makeCommit (th.snapshotWrites (st.snapValues s tid)) (mx + 1) tid = e at hnr ⊢
      have het : th.logTs e = mx + 1 := by rw [← he]; exact (hcf _ _ _).2.1
      simp only [↓reduceIte, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hnr ⊢
      have hold := h_snapshot_current s T K hTa hnw (by
        intro x hx hx1 hx2 y hy1 hy2 hkx hky hxy hts hd
        have e1 := hlb (st.log s) e x hx1 hx2
        have e2 := hlb (st.log s) e y hy1 hy2
        exact hnr x (by rw [e1]; exact hx) hx1 (by omega) y hy1 (by omega) (by rw [e1]; exact hkx) (by rw [e2]; exact hky) (by rw [e1, e2]; exact hxy) (by rw [e2]; exact hts) (by rw [e2]; exact hd))
      have hstep : th.logReadPrefix (st.log s ++ [e]) K (st.snapTs s T) (↑(st.log s).length + 1) = th.logReadPrefix (st.log s ++ [e]) K (st.snapTs s T) (↑(st.log s).length + 1 - 1) := by
        apply hm _ _ _ _ (by omega) (by simp)
        rw [hll, het]
        intro _ _
        have := hmx2 T hTa
        omega
      rw [hold, hstep, add_sub_cancel_right, h_read_prefix_append _ _ _ _ _ (by omega) le_rfl]
    · simp only [hS, ↓reduceIte] at hnr ⊢
      exact h_snapshot_current S T K hTa hnw hnr
  · intro hstable hact hprep hna hge hwe S T K hne hTa hnw hnr
    by_cases hS : s = S
    · subst hS
      have hT : tid ≠ T := hne rfl
      generalize he : th.makeDurableCommit (th.snapshotWrites (st.snapValues s tid)) (th.stampValue c) tid (th.stampValue c) = e at hnr ⊢
      have hek : th.logKind e = LogKind.commitDurable := by rw [← he]; exact (hdf _ _ _ _).1
      have het : th.logTs e = th.stampValue c := by rw [← he]; exact (hdf _ _ _ _).2.1
      have hex : th.logTxn e = tid := by rw [← he]; exact (hdf _ _ _ _).2.2.1
      simp only [↓reduceIte, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hnr ⊢
      have hold := h_snapshot_current s T K hTa hnw (by
        intro x hx hx1 hx2 y hy1 hy2 hkx hky hxy hts hd
        have e1 := hlb (st.log s) e x hx1 hx2
        have e2 := hlb (st.log s) e y hy1 hy2
        exact hnr x (by rw [e1]; exact hx) hx1 (by omega) y hy1 (by omega) (by rw [e1]; exact hkx) (by rw [e2]; exact hky) (by rw [e1, e2]; exact hxy) (by rw [e2]; exact hts) (by rw [e2]; exact hd))
      have hstep : th.logReadPrefix (st.log s ++ [e]) K (st.snapTs s T) (↑(st.log s).length + 1) = th.logReadPrefix (st.log s ++ [e]) K (st.snapTs s T) (↑(st.log s).length + 1 - 1) := by
        apply hm _ _ _ _ (by omega) (by simp)
        rw [hll]
        intro _ hd
        by_contra hlt
        obtain ⟨i, hi1, hi2, hix, hik⟩ := h_prepared_has_entry s tid hprep
        have := hnr i (by rw [hlb _ _ _ hi1 hi2, hix]; exact hT) hi1 (by omega) (↑(st.log s).length + 1) (by omega) le_rfl (by rw [hlb _ _ _ hi1 hi2]; exact hik) (by rw [hll, hek]; decide) (by rw [hll, hlb _ _ _ hi1 hi2, hix, hex]) (by rw [hll]; omega) (by rw [hll]; exact hd)
        rw [hnw] at this
        exact absurd this (by decide)
      rw [hold, hstep, add_sub_cancel_right, h_read_prefix_append _ _ _ _ _ (by omega) le_rfl]
    · simp only [hS, ↓reduceIte] at hnr ⊢
      exact h_snapshot_current S T K hTa hnw hnr

@[veil]
theorem ShardTxnCommit_commit_entry_unique (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v3.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v3.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@commit_entry_unique ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [commit_entry_unique, log_commit_entry, active_not_committed]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcf,hdf,_,_,happ,hlast,_⟩ := has
  have core : ∀ (E : logEntry), th.logTxn E = tid → st.snapActive s tid = true →
      ∀ I J : ℤ, 1 ≤ I → I ≤ ((st.log s).length : ℤ) + 1 → 1 ≤ J → J ≤ ((st.log s).length : ℤ) + 1 →
      ¬ th.logKind (listNth (st.log s ++ [E]) I) = LogKind.prepare →
      ¬ th.logKind (listNth (st.log s ++ [E]) J) = LogKind.prepare →
      th.logTxn (listNth (st.log s ++ [E]) I) = th.logTxn (listNth (st.log s ++ [E]) J) → I = J := by
    intro E hE hact I J hI1 hI2 hJ1 hJ2 kI kJ ht
    have hnc := h_active_not_committed s tid hact
    by_cases hIl : I ≤ ((st.log s).length : ℤ)
    · by_cases hJl : J ≤ ((st.log s).length : ℤ)
      · rw [happ (st.log s) _ I hI1 hIl] at kI ht
        rw [happ (st.log s) _ J hJ1 hJl] at kJ ht
        exact h_commit_entry_unique s I J hI1 hIl hJ1 hJl kI kJ ht
      · have hJ : J = ((st.log s).length : ℤ) + 1 := by omega
        rw [hJ, hlast, hE, happ (st.log s) _ I hI1 hIl] at ht
        rw [happ (st.log s) _ I hI1 hIl] at kI
        obtain ⟨hcm, _, _⟩ := h_log_commit_entry s I hI1 hIl kI
        rw [ht] at hcm
        simp [hnc] at hcm
    · by_cases hJl : J ≤ ((st.log s).length : ℤ)
      · have hI : I = ((st.log s).length : ℤ) + 1 := by omega
        rw [hI, hlast, hE, happ (st.log s) _ J hJ1 hJl] at ht
        rw [happ (st.log s) _ J hJ1 hJl] at kJ
        obtain ⟨hcm, _, _⟩ := h_log_commit_entry s J hJ1 hJl kJ
        rw [← ht] at hcm
        simp [hnc] at hcm
      · omega
  intro hsh a ha
  by_cases hc : a = th.noCommitStamp
  · rw [if_pos hc]
    intro mx hm1 hm2 hst hact hnp hnab hww S I J hI1 hI2 hJ1 hJ2
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, List.length_append, List.length_singleton] at hI2 hJ2 ⊢
      push_cast at hI2 hJ2
      exact core _ (hcf _ _ _).2.2.1 hact I J hI1 hI2 hJ1 hJ2
    · simp only [if_neg hS] at hI2 hJ2 ⊢
      exact h_commit_entry_unique S I J hI1 hI2 hJ1 hJ2
  · rw [if_neg hc]
    intro h1 h2 h3 h4 h5 hww S I J hI1 hI2 hJ1 hJ2
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, List.length_append, List.length_singleton] at hI2 hJ2 ⊢
      push_cast at hI2 hJ2
      exact core _ (hdf _ _ _ _).2.2.1 h2 I J hI1 hI2 hJ1 hJ2
    · simp only [if_neg hS] at hI2 hJ2 ⊢
      exact h_commit_entry_unique S I J hI1 hI2 hJ1 hJ2

@[veil]
theorem ShardTxnPrepare_prepared_has_entry (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnPrepare.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnPrepare_dec_0 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@prepared_has_entry ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [prepared_has_entry]
  have hap : ∀ (l : List logEntry) (x : logEntry) (i : ℤ), 1 ≤ i → i ≤ (l.length:ℤ) → listNth (l ++ [x]) i = listNth l i := by
    have h := has
    iterate 30 (replace h := h.2)
    exact h.1
  have hal : ∀ (l : List logEntry) (x : logEntry), listNth (l ++ [x]) ((l.length:ℤ)+1) = x := by
    have h := has
    iterate 31 (replace h := h.2)
    exact h.1
  have hpl : ∀ (ts : ℤ) (t : txid), th.logKind (th.makePrepare ts t) = LogKind.prepare ∧ th.logTs (th.makePrepare ts t) = ts ∧ th.logTxn (th.makePrepare ts t) = t := by
    have h := has
    iterate 25 (replace h := h.2)
    exact h.1
  intro hmp hsh hpr hab mx hm1 hm2 hst hact hnp hnab S T hpre
  by_cases hS : s = S
  · subst hS
    by_cases hT : tid = T
    · subst hT
      rw [if_pos rfl]
      refine ⟨((st.log s).length : ℤ) + 1, by omega, by simp, ?_, ?_⟩
      · rw [hal]; exact (hpl _ _).2.2
      · rw [hal]; exact (hpl _ _).1
    · obtain ⟨I, h1, h2, h3, h4⟩ := h_prepared_has_entry s T (hpre (fun _ h => hT h))
      rw [if_pos rfl]
      refine ⟨I, h1, by simp; omega, ?_, ?_⟩
      · rw [hap _ _ _ h1 h2]; exact h3
      · rw [hap _ _ _ h1 h2]; exact h4
  · obtain ⟨I, h1, h2, h3, h4⟩ := h_prepared_has_entry S T (hpre (fun h => absurd h hS))
    rw [if_neg hS]
    exact ⟨I, h1, h2, h3, h4⟩

@[veil]
theorem ShardTxnCommit_committed_has_entry (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v3.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v3.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@committed_has_entry ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [committed_has_entry]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcf,hdf,_,_,happ,hlast,_⟩ := has
  intro hsh a ha
  by_cases hc : a = th.noCommitStamp
  · rw [if_pos hc]
    intro mx hm1 hm2 hst hact hnp hnab hww S T
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, true_implies, List.length_append, List.length_singleton]
      intro hcm
      by_cases ht : tid = T
      · subst ht
        refine ⟨((st.log s).length : ℤ) + 1, by omega, by push_cast; omega, ?_, ?_⟩
        · rw [hlast, (hcf _ _ _).2.2.1]
        · rw [hlast, (hcf _ _ _).1]; intro h; cases h
      · obtain ⟨I, h1, h2, h3, h4⟩ := h_committed_has_entry s T (hcm ht)
        refine ⟨I, h1, by push_cast; omega, ?_, ?_⟩
        · rw [happ _ _ I h1 h2]; exact h3
        · rw [happ _ _ I h1 h2]; exact h4
    · simp only [if_neg hS]
      intro hcm
      exact h_committed_has_entry S T (hcm (fun h => absurd h hS))
  · rw [if_neg hc]
    intro h1 h2 h3 h4 h5 hww S T
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, true_implies, List.length_append, List.length_singleton]
      intro hcm
      by_cases ht : tid = T
      · subst ht
        refine ⟨((st.log s).length : ℤ) + 1, by omega, by push_cast; omega, ?_, ?_⟩
        · rw [hlast, (hdf _ _ _ _).2.2.1]
        · rw [hlast, (hdf _ _ _ _).1]; intro h; cases h
      · obtain ⟨I, h1, h2, h3, h4⟩ := h_committed_has_entry s T (hcm ht)
        refine ⟨I, h1, by push_cast; omega, ?_, ?_⟩
        · rw [happ _ _ I h1 h2]; exact h3
        · rw [happ _ _ I h1 h2]; exact h4
    · simp only [if_neg hS]
      intro hcm
      exact h_committed_has_entry S T (hcm (fun h => absurd h hS))

@[veil]
theorem ShardTxnCommit_read_ops_current (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v3.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v3.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@read_ops_current ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [read_ops_current, read_prefix_append, prepared_after_readers, committed_has_entry, log_commit_entry]
  have hlb : ∀ (s : List logEntry) (x : logEntry) (i : ℤ), 1 ≤ i → i ≤ ↑s.length → listNth (s ++ [x]) i = listNth s i := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hll : ∀ (s : List logEntry) (x : logEntry), listNth (s ++ [x]) (↑s.length + 1) = x := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcf := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdf := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwd : ∀ (m : snapshotMap) (k : key), FinMap.has k (th.snapshotWrites m) = th.snapshotHasWrite m k := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hm := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear has
  intro hst c hc
  split_ifs with hc0
  · intro mx hmx1 hmx2 hstable hact hnp hna hwe S T I hpre hI1 hI2 hread hnw
    by_cases hS : s = S
    · subst hS
      have hold : st.snapActive s T = true ∨ st.snapCommitted s T = true := by
        by_cases hT : tid = T
        · subst hT; exact Or.inl hact
        · exact hpre (fun _ => hT)
      generalize he : th.makeCommit (th.snapshotWrites (st.snapValues s tid)) (mx + 1) tid = e
      have het : th.logTs e = mx + 1 := by rw [← he]; exact (hcf _ _ _).2.1
      simp only [↓reduceIte, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      have hstep : th.logReadPrefix (st.log s ++ [e]) (th.operationKey (listNth (st.shardOps s T) I)) (st.snapTs s T) (↑(st.log s).length + 1) = th.logReadPrefix (st.log s ++ [e]) (th.operationKey (listNth (st.shardOps s T) I)) (st.snapTs s T) (↑(st.log s).length + 1 - 1) := by
        apply hm _ _ _ _ (by omega) (by simp)
        rw [hll, het]
        intro _ _
        rcases hold with ha | hcm
        · have := hmx2 T ha
          omega
        · obtain ⟨i, hi1, hi2, hix, hik⟩ := h_committed_has_entry s T hcm
          have h1 := (h_log_commit_entry s i hi1 hi2 hik).2.2
          have h2 := hmx1 i hi1 hi2
          rw [hix] at h1
          omega
      rw [hstep, add_sub_cancel_right, h_read_prefix_append _ _ _ _ _ (by omega) le_rfl]
      exact h_read_ops_current s T I hold hI1 hI2 hread hnw
    · simp only [hS, ↓reduceIte]
      exact h_read_ops_current S T I (hpre (fun h => absurd h hS)) hI1 hI2 hread hnw
  · intro hstable hact hprep hna hge hwe S T I hpre hI1 hI2 hread hnw
    by_cases hS : s = S
    · subst hS
      have hold : st.snapActive s T = true ∨ st.snapCommitted s T = true := by
        by_cases hT : tid = T
        · subst hT; exact Or.inl hact
        · exact hpre (fun _ => hT)
      generalize he : th.makeDurableCommit (th.snapshotWrites (st.snapValues s tid)) (th.stampValue c) tid (th.stampValue c) = e
      have het : th.logTs e = th.stampValue c := by rw [← he]; exact (hdf _ _ _ _).2.1
      have hed : th.logData e = th.snapshotWrites (st.snapValues s tid) := by rw [← he]; exact (hdf _ _ _ _).2.2.2.1
      simp only [↓reduceIte, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      have hstep : th.logReadPrefix (st.log s ++ [e]) (th.operationKey (listNth (st.shardOps s T) I)) (st.snapTs s T) (↑(st.log s).length + 1) = th.logReadPrefix (st.log s ++ [e]) (th.operationKey (listNth (st.shardOps s T) I)) (st.snapTs s T) (↑(st.log s).length + 1 - 1) := by
        apply hm _ _ _ _ (by omega) (by simp)
        rw [hll, het, hed, hwd]
        intro _ hw
        have := h_prepared_after_readers s T tid I hact hprep hold hI1 hI2 hread hw hnw
        omega
      rw [hstep, add_sub_cancel_right, h_read_prefix_append _ _ _ _ _ (by omega) le_rfl]
      exact h_read_ops_current s T I hold hI1 hI2 hread hnw
    · simp only [hS, ↓reduceIte]
      exact h_read_ops_current S T I (hpre (fun h => absurd h hS)) hI1 hI2 hread hnw

@[veil]
theorem ShardTxnCommit_prepared_has_entry (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v3.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v3.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@prepared_has_entry ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [prepared_has_entry]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcf,hdf,_,_,happ,hlast,_⟩ := has
  intro hsh a ha
  by_cases hc : a = th.noCommitStamp
  · rw [if_pos hc]
    intro mx hm1 hm2 hst hact hnp hnab hww S T
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, true_implies, List.length_append, List.length_singleton]
      intro hp
      obtain ⟨I, h1, h2, h3, h4⟩ := h_prepared_has_entry s T hp
      refine ⟨I, h1, by push_cast; omega, ?_, ?_⟩
      · rw [happ _ _ I h1 h2]; exact h3
      · rw [happ _ _ I h1 h2]; exact h4
    · simp only [if_neg hS]
      intro hp
      exact h_prepared_has_entry S T hp
  · rw [if_neg hc]
    intro h1 h2 h3 h4 h5 hww S T
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, true_implies, List.length_append, List.length_singleton]
      intro hp
      obtain ⟨I, h1, h2, h3, h4⟩ := h_prepared_has_entry s T hp
      refine ⟨I, h1, by push_cast; omega, ?_, ?_⟩
      · rw [happ _ _ I h1 h2]; exact h3
      · rw [happ _ _ I h1 h2]; exact h4
    · simp only [if_neg hS]
      intro hp
      exact h_prepared_has_entry S T hp

@[veil]
theorem ShardTxnPrepare_durable_has_coord (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnPrepare.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnPrepare_dec_0 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@durable_has_coord ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [durable_has_coord]
  have hap : ∀ (l : List logEntry) (x : logEntry) (i : ℤ), 1 ≤ i → i ≤ (l.length:ℤ) → listNth (l ++ [x]) i = listNth l i := by
    have h := has
    iterate 30 (replace h := h.2)
    exact h.1
  have hal : ∀ (l : List logEntry) (x : logEntry), listNth (l ++ [x]) ((l.length:ℤ)+1) = x := by
    have h := has
    iterate 31 (replace h := h.2)
    exact h.1
  have hpl : ∀ (ts : ℤ) (t : txid), th.logKind (th.makePrepare ts t) = LogKind.prepare ∧ th.logTs (th.makePrepare ts t) = ts ∧ th.logTxn (th.makePrepare ts t) = t := by
    have h := has
    iterate 25 (replace h := h.2)
    exact h.1
  intro hmp hsh hpr hab mx hm1 hm2 hst hact hnp hnab S I h1 h2 hk
  by_cases hS : s = S
  · subst hS
    rw [if_pos rfl] at h2 hk ⊢
    by_cases hI : I ≤ ((st.log s).length : ℤ)
    · rw [hap _ _ _ h1 hI] at hk ⊢
      exact h_durable_has_coord s I h1 hI hk
    · have : I = ((st.log s).length : ℤ) + 1 := by simp at h2; omega
      subst this
      rw [hal, (hpl _ _).1] at hk
      cases hk
  · rw [if_neg hS] at h2 hk ⊢
    exact h_durable_has_coord S I h1 h2 hk

@[veil]
theorem ShardTxnPrepare_durable_member (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnPrepare.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnPrepare_dec_0 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@durable_member ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [durable_member]
  have hap : ∀ (l : List logEntry) (x : logEntry) (i : ℤ), 1 ≤ i → i ≤ (l.length:ℤ) → listNth (l ++ [x]) i = listNth l i := by
    have h := has
    iterate 30 (replace h := h.2)
    exact h.1
  have hal : ∀ (l : List logEntry) (x : logEntry), listNth (l ++ [x]) ((l.length:ℤ)+1) = x := by
    have h := has
    iterate 31 (replace h := h.2)
    exact h.1
  have hpl : ∀ (ts : ℤ) (t : txid), th.logKind (th.makePrepare ts t) = LogKind.prepare ∧ th.logTs (th.makePrepare ts t) = ts ∧ th.logTxn (th.makePrepare ts t) = t := by
    have h := has
    iterate 25 (replace h := h.2)
    exact h.1
  intro hmp hsh hpr hab mx hm1 hm2 hst hact hnp hnab S I C h1 h2 hk hcs
  by_cases hS : s = S
  · subst hS
    rw [if_pos rfl] at h2 hk hcs ⊢
    by_cases hI : I ≤ ((st.log s).length : ℤ)
    · rw [hap _ _ _ h1 hI] at hk hcs ⊢
      exact h_durable_member s I C h1 hI hk hcs
    · have : I = ((st.log s).length : ℤ) + 1 := by simp at h2; omega
      subst this
      rw [hal, (hpl _ _).1] at hk
      cases hk
  · rw [if_neg hS] at h2 hk hcs ⊢
    exact h_durable_member S I C h1 h2 hk hcs

@[veil]
theorem ShardTxnPrepare_durable_all_voted (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnPrepare.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnPrepare_dec_0 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@durable_all_voted ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [durable_all_voted]
  have hap : ∀ (l : List logEntry) (x : logEntry) (i : ℤ), 1 ≤ i → i ≤ (l.length:ℤ) → listNth (l ++ [x]) i = listNth l i := by
    have h := has
    iterate 30 (replace h := h.2)
    exact h.1
  have hal : ∀ (l : List logEntry) (x : logEntry), listNth (l ++ [x]) ((l.length:ℤ)+1) = x := by
    have h := has
    iterate 31 (replace h := h.2)
    exact h.1
  have hpl : ∀ (ts : ℤ) (t : txid), th.logKind (th.makePrepare ts t) = LogKind.prepare ∧ th.logTs (th.makePrepare ts t) = ts ∧ th.logTxn (th.makePrepare ts t) = t := by
    have h := has
    iterate 25 (replace h := h.2)
    exact h.1
  intro hmp hsh hpr hab mx hm1 hm2 hst hact hnp hnab S I C Q h1 h2 hk hcs hhs
  by_cases hS : s = S
  · subst hS
    rw [if_pos rfl] at h2 hk hcs hhs ⊢
    by_cases hI : I ≤ ((st.log s).length : ℤ)
    · rw [hap _ _ _ h1 hI] at hk hcs hhs ⊢
      exact h_durable_all_voted s I C Q h1 hI hk hcs hhs
    · have : I = ((st.log s).length : ℤ) + 1 := by simp at h2; omega
      subst this
      rw [hal, (hpl _ _).1] at hk
      cases hk
  · rw [if_neg hS] at h2 hk hcs hhs ⊢
    exact h_durable_all_voted S I C Q h1 h2 hk hcs hhs

@[veil]
theorem ShardTxnPrepare_durable_no_inflight (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnPrepare.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnPrepare_dec_0 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@durable_no_inflight ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [durable_no_inflight, durable_has_coord, durable_all_voted, prepare_msg_coord, coord_unique, coord_vote]
  have hap : ∀ (l : List logEntry) (x : logEntry) (i : ℤ), 1 ≤ i → i ≤ (l.length:ℤ) → listNth (l ++ [x]) i = listNth l i := by
    have h := has
    iterate 30 (replace h := h.2)
    exact h.1
  have hal : ∀ (l : List logEntry) (x : logEntry), listNth (l ++ [x]) ((l.length:ℤ)+1) = x := by
    have h := has
    iterate 31 (replace h := h.2)
    exact h.1
  have hpl : ∀ (ts : ℤ) (t : txid), th.logKind (th.makePrepare ts t) = LogKind.prepare ∧ th.logTs (th.makePrepare ts t) = ts ∧ th.logTxn (th.makePrepare ts t) = t := by
    have h := has
    iterate 25 (replace h := h.2)
    exact h.1
  intro hmp hsh hpr hab mx hm1 hm2 hst hact hnp hnab S I Q C2 Y h1 h2 hk
  have hI : I ≤ ((st.log S).length : ℤ) ∧ listNth (if s = S then st.log s ++ [th.makePrepare (mx + 1) tid] else st.log S) I = listNth (st.log S) I := by
    by_cases hS : s = S
    · subst hS
      rw [if_pos rfl] at h2 hk ⊢
      by_cases hI : I ≤ ((st.log s).length : ℤ)
      · exact ⟨hI, hap _ _ _ h1 hI⟩
      · exfalso
        have : I = ((st.log s).length : ℤ) + 1 := by simp at h2; omega
        subst this
        rw [hal, (hpl _ _).1] at hk
        cases hk
    · rw [if_neg hS] at h2 ⊢
      exact ⟨h2, rfl⟩
  rw [hI.2] at hk ⊢
  split_ifs with hc
  · exfalso
    have ht := hc.2.1
    have hcs : st.coordSelf coordinator (th.logTxn (listNth (st.log S) I)) = true := by
      rw [← ht]; exact (h_prepare_msg_coord _ _ _ hmp).1
    have hhs : th.hasShard (st.coordParticipants coordinator (th.logTxn (listNth (st.log S) I))) s = true := by
      rw [← ht]; exact (h_prepare_msg_coord _ _ _ hmp).2.2
    obtain ⟨Y', hY'⟩ := h_durable_all_voted S I coordinator s h1 hI.1 hk hcs hhs
    have := (h_coord_vote _ _ _ _ hY').1
    rw [← ht, hnp] at this
    cases this
  · exact h_durable_no_inflight S I Q C2 Y h1 hI.1 hk

@[veil]
theorem ShardTxnCommit_done_has_ops (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v3.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v3.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@done_has_ops ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [done_has_ops]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hob,hol,_⟩ := has
  have coreA : (st.ops tid = [] ∧ 0 < (st.shardOps s tid).length) → ∀ T : txid,
      (0 < (if tid = T then st.ops tid ++ st.shardOps s tid else st.ops T).length ↔
        ∃ I : ℤ, 1 ≤ I ∧ I ≤ (st.gDone.length : ℤ) + 1 ∧ listNth (st.gDone ++ [tid]) I = T) := by
    intro ⟨hnil, hpos⟩ T
    by_cases ht : tid = T
    · subst ht
      rw [if_pos rfl]
      constructor
      · intro _
        exact ⟨(st.gDone.length : ℤ) + 1, by omega, by omega, hol _ _⟩
      · intro _
        rw [hnil]
        simpa using hpos
    · rw [if_neg ht]
      have hd := h_done_has_ops T
      constructor
      · intro h0
        obtain ⟨I, h1, h2, h3⟩ := hd.1 (by exact_mod_cast h0)
        exact ⟨I, h1, by omega, by rw [hob _ _ I h1 h2]; exact h3⟩
      · rintro ⟨I, h1, h2, h3⟩
        by_cases hI : I ≤ (st.gDone.length : ℤ)
        · rw [hob _ _ I h1 hI] at h3
          exact_mod_cast hd.2 ⟨I, h1, hI, h3⟩
        · have : I = (st.gDone.length : ℤ) + 1 := by omega
          rw [this, hol] at h3
          exact absurd h3 ht
  have coreB : ¬ (st.ops tid = [] ∧ 0 < (st.shardOps s tid).length) → ∀ T : txid,
      (0 < (if tid = T then st.ops tid ++ st.shardOps s tid else st.ops T).length ↔
        ∃ I : ℤ, 1 ≤ I ∧ I ≤ (st.gDone.length : ℤ) ∧ listNth st.gDone I = T) := by
    intro hcond T
    have hd := h_done_has_ops T
    by_cases ht : tid = T
    · subst ht
      rw [if_pos rfl]
      have hl : (st.ops tid).length = 0 → (st.shardOps s tid).length = 0 := by
        intro h0
        by_contra hne
        exact hcond ⟨List.length_eq_zero_iff.mp h0, by omega⟩
      rw [← hd]
      simp only [List.length_append]
      push_cast
      constructor <;> intro h <;> omega
    · rw [if_neg ht]
      rw [← hd]
  intro hsh a ha
  by_cases hc : a = th.noCommitStamp
  · rw [if_pos hc]
    intro mx hm1 hm2 hst hact hnp hnab
    by_cases hcond : st.ops tid = [] ∧ 0 < (st.shardOps s tid).length
    · rw [if_pos hcond]
      intro _
      exact coreA hcond
    · rw [if_neg hcond]
      intro _
      exact coreB hcond
  · rw [if_neg hc]
    intro h1 h2 h3 h4 h5
    by_cases hcond : st.ops tid = [] ∧ 0 < (st.shardOps s tid).length
    · rw [if_pos hcond]
      intro _
      exact coreA hcond
    · rw [if_neg hcond]
      intro _
      exact coreB hcond

@[veil]
theorem ShardTxnPrepare_snapshot_current (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnPrepare.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnPrepare_dec_0 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@snapshot_current ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [snapshot_current, read_prefix_append]
  have hap : ∀ (l : List logEntry) (x : logEntry) (i : ℤ), 1 ≤ i → i ≤ (l.length:ℤ) → listNth (l ++ [x]) i = listNth l i := by
    have h := has
    iterate 30 (replace h := h.2)
    exact h.1
  have hal : ∀ (l : List logEntry) (x : logEntry), listNth (l ++ [x]) ((l.length:ℤ)+1) = x := by
    have h := has
    iterate 31 (replace h := h.2)
    exact h.1
  have hpl : ∀ (ts : ℤ) (t : txid), th.logKind (th.makePrepare ts t) = LogKind.prepare ∧ th.logTs (th.makePrepare ts t) = ts ∧ th.logTxn (th.makePrepare ts t) = t := by
    have h := has
    iterate 25 (replace h := h.2)
    exact h.1
  have hmiss : ∀ (l : List logEntry) (k : key) (ts i : ℤ), 1 ≤ i → i ≤ (l.length:ℤ) →
      (¬ th.logKind (listNth l i) = LogKind.prepare → FinMap.has k (th.logData (listNth l i)) = true → ts < th.logTs (listNth l i)) →
      th.logReadPrefix l k ts i = th.logReadPrefix l k ts (i - 1) := by
    have h := has
    iterate 42 (replace h := h.2)
    exact h.1
  intro hmp hsh hpr hab mx hm1 hm2 hst hact hnp hnab S T K h1 h2 h3
  by_cases hS : s = S
  · subst hS
    rw [if_pos rfl] at h3 ⊢
    have hlen : (((st.log s ++ [th.makePrepare (mx + 1) tid]).length : ℕ) : ℤ) = ((st.log s).length : ℤ) + 1 := by simp
    have hpre := h_snapshot_current s T K h1 h2 (by
      intro x hx hx1 hx2 y hy1 hy2 hk1 hk2 hk3 hk4 hk5
      apply h3 x (by rw [hap _ _ _ hx1 hx2]; exact hx) hx1 (by omega) y hy1 (by omega)
        (by rw [hap _ _ _ hx1 hx2]; exact hk1) (by rw [hap _ _ _ hy1 hy2]; exact hk2)
        (by rw [hap _ _ _ hy1 hy2, hap _ _ _ hx1 hx2]; exact hk3) (by rw [hap _ _ _ hy1 hy2]; exact hk4)
        (by rw [hap _ _ _ hy1 hy2]; exact hk5))
    rw [hlen]
    rw [hmiss (st.log s ++ [th.makePrepare (mx + 1) tid]) K (st.snapTs s T) (((st.log s).length : ℤ) + 1) (by omega) (by omega)
      (fun hk => absurd (by rw [hal]; exact (hpl _ _).1) hk)]
    have e1 : ((st.log s).length : ℤ) + 1 - 1 = ((st.log s).length : ℤ) := by omega
    rw [e1, h_read_prefix_append _ _ _ _ _ (by omega) (by omega)]
    exact hpre
  · rw [if_neg hS] at h3 ⊢
    exact h_snapshot_current S T K h1 h2 h3

@[veil]
theorem ShardTxnCommit_durable_has_coord (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v3.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v3.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@durable_has_coord ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [durable_has_coord, stamp_has_coord]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcf,hdf,_,_,happ,hlast,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hsc,_,hsr,_⟩ := has
  intro hsh a ha
  by_cases hc : a = th.noCommitStamp
  · rw [if_pos hc]
    intro mx hm1 hm2 hst hact hnp hnab hww S I hI1 hI2
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, true_implies, List.length_append, List.length_singleton] at hI2 ⊢
      by_cases hIl : I ≤ ((st.log s).length : ℤ)
      · rw [happ (st.log s) _ I hI1 hIl]
        exact h_durable_has_coord s I hI1 hIl
      · have : I = ((st.log s).length : ℤ) + 1 := by push_cast at hI2; omega
        rw [this, hlast, (hcf _ _ _).1]
        intro h
        cases h
    · simp only [if_neg hS] at hI2 ⊢
      exact h_durable_has_coord S I hI1 hI2
  · rw [if_neg hc]
    intro h1 h2 h3 h4 h5 hww S I hI1 hI2
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, true_implies, List.length_append, List.length_singleton] at hI2 ⊢
      by_cases hIl : I ≤ ((st.log s).length : ℤ)
      · rw [happ (st.log s) _ I hI1 hIl]
        exact h_durable_has_coord s I hI1 hIl
      · have : I = ((st.log s).length : ℤ) + 1 := by push_cast at hI2; omega
        rw [this, hlast, (hdf _ _ _ _).1, (hdf _ _ _ _).2.2.1]
        intro _
        rcases hsc a with h | ⟨n, hn⟩
        · exact absurd h hc
        · subst hn
          exact h_stamp_has_coord s tid n ha
    · simp only [if_neg hS] at hI2 ⊢
      exact h_durable_has_coord S I hI1 hI2

@[veil]
theorem ShardTxnCommit_durable_committing (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v3.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v3.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@durable_committing ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [durable_committing, stamp_committing]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcf,hdf,_,_,happ,hlast,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hsc,_,hsr,_⟩ := has
  intro hsh a ha
  by_cases hc : a = th.noCommitStamp
  · rw [if_pos hc]
    intro mx hm1 hm2 hst hact hnp hnab hww S I C hI1 hI2
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, true_implies, List.length_append, List.length_singleton] at hI2 ⊢
      by_cases hIl : I ≤ ((st.log s).length : ℤ)
      · rw [happ (st.log s) _ I hI1 hIl]
        exact h_durable_committing s I C hI1 hIl
      · have : I = ((st.log s).length : ℤ) + 1 := by push_cast at hI2; omega
        rw [this, hlast, (hcf _ _ _).1]
        intro h
        cases h
    · simp only [if_neg hS] at hI2 ⊢
      exact h_durable_committing S I C hI1 hI2
  · rw [if_neg hc]
    intro h1 h2 h3 h4 h5 hww S I C hI1 hI2
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, true_implies, List.length_append, List.length_singleton] at hI2 ⊢
      by_cases hIl : I ≤ ((st.log s).length : ℤ)
      · rw [happ (st.log s) _ I hI1 hIl]
        exact h_durable_committing s I C hI1 hIl
      · have : I = ((st.log s).length : ℤ) + 1 := by push_cast at hI2; omega
        rw [this, hlast, (hdf _ _ _ _).1, (hdf _ _ _ _).2.2.1]
        intro _ hcs
        rcases hsc a with h | ⟨n, hn⟩
        · exact absurd h hc
        · subst hn
          exact h_stamp_committing s tid n C ha hcs
    · simp only [if_neg hS] at hI2 ⊢
      exact h_durable_committing S I C hI1 hI2

@[veil]
theorem ShardTxnCommit_durable_all_voted (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v3.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v3.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@durable_all_voted ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [durable_all_voted, stamp_all_voted]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcf,hdf,_,_,happ,hlast,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hsc,_,hsr,_⟩ := has
  intro hsh a ha
  by_cases hc : a = th.noCommitStamp
  · rw [if_pos hc]
    intro mx hm1 hm2 hst hact hnp hnab hww S I C Q hI1 hI2
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, true_implies, List.length_append, List.length_singleton] at hI2 ⊢
      by_cases hIl : I ≤ ((st.log s).length : ℤ)
      · rw [happ (st.log s) _ I hI1 hIl]
        exact h_durable_all_voted s I C Q hI1 hIl
      · have : I = ((st.log s).length : ℤ) + 1 := by push_cast at hI2; omega
        rw [this, hlast, (hcf _ _ _).1]
        intro h
        cases h
    · simp only [if_neg hS] at hI2 ⊢
      exact h_durable_all_voted S I C Q hI1 hI2
  · rw [if_neg hc]
    intro h1 h2 h3 h4 h5 hww S I C Q hI1 hI2
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, true_implies, List.length_append, List.length_singleton] at hI2 ⊢
      by_cases hIl : I ≤ ((st.log s).length : ℤ)
      · rw [happ (st.log s) _ I hI1 hIl]
        exact h_durable_all_voted s I C Q hI1 hIl
      · have : I = ((st.log s).length : ℤ) + 1 := by push_cast at hI2; omega
        rw [this, hlast, (hdf _ _ _ _).1, (hdf _ _ _ _).2.2.1]
        intro _ hcs hq
        rcases hsc a with h | ⟨n, hn⟩
        · exact absurd h hc
        · subst hn
          exact h_stamp_all_voted s tid n C Q ha hcs hq
    · simp only [if_neg hS] at hI2 ⊢
      exact h_durable_all_voted S I C Q hI1 hI2

@[veil]
theorem ShardTxnCommit_durable_no_inflight (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v3.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v3.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@durable_no_inflight ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [durable_no_inflight, stamp_no_inflight]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcf,hdf,_,_,happ,hlast,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hsc,_,hsr,_⟩ := has
  intro hsh a ha
  by_cases hc : a = th.noCommitStamp
  · rw [if_pos hc]
    intro mx hm1 hm2 hst hact hnp hnab hww S I Q C2 Y hI1 hI2
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, true_implies, List.length_append, List.length_singleton] at hI2 ⊢
      by_cases hIl : I ≤ ((st.log s).length : ℤ)
      · rw [happ (st.log s) _ I hI1 hIl]
        exact h_durable_no_inflight s I Q C2 Y hI1 hIl
      · have : I = ((st.log s).length : ℤ) + 1 := by push_cast at hI2; omega
        rw [this, hlast, (hcf _ _ _).1]
        intro h
        cases h
    · simp only [if_neg hS] at hI2 ⊢
      exact h_durable_no_inflight S I Q C2 Y hI1 hI2
  · rw [if_neg hc]
    intro h1 h2 h3 h4 h5 hww S I Q C2 Y hI1 hI2
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, true_implies, List.length_append, List.length_singleton] at hI2 ⊢
      by_cases hIl : I ≤ ((st.log s).length : ℤ)
      · rw [happ (st.log s) _ I hI1 hIl]
        exact h_durable_no_inflight s I Q C2 Y hI1 hIl
      · have : I = ((st.log s).length : ℤ) + 1 := by push_cast at hI2; omega
        rw [this, hlast, (hdf _ _ _ _).1, (hdf _ _ _ _).2.2.1]
        intro _
        rcases hsc a with h | ⟨n, hn⟩
        · exact absurd h hc
        · subst hn
          exact h_stamp_no_inflight s tid n Q C2 Y ha
    · simp only [if_neg hS] at hI2 ⊢
      exact h_durable_no_inflight S I Q C2 Y hI1 hI2

@[veil]
theorem ShardTxnCommit_entry_ct (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v3.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v3.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@entry_ct ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [entry_ct, log_commit_entry, active_not_committed, started_have_router, started_participant, write_recorded, local_entry_mode, local_stamp_mode, durable_has_coord, durable_member, durable_upper, stamp_member, stamp_upper]
  have hlb : ∀ (s : List logEntry) (x : logEntry) (i : ℤ), 1 ≤ i → i ≤ ↑s.length → listNth (s ++ [x]) i = listNth s i := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hll : ∀ (s : List logEntry) (x : logEntry), listNth (s ++ [x]) (↑s.length + 1) = x := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcf := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdf := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwd : ∀ (m : snapshotMap) (k : key), FinMap.has k (th.snapshotWrites m) = th.snapshotHasWrite m k := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsc := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsr := has.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpart := has.2.2.2.2.2.2.1
  clear has
  have hOld : st.snapActive s tid = true → ∀ S I K, 1 ≤ I → I ≤ ↑(st.log S).length → ¬ th.logKind (listNth (st.log S) I) = LogKind.prepare → FinMap.has K (th.logData (listNth (st.log S) I)) = true → th.logTxn (listNth (st.log S) I) = tid →
      th.logKind (listNth (st.log S) I) = LogKind.commitDurable ∧ (∀ R, ¬ st.rTxnReadTs R tid = th.noCommitStamp → ¬((th.participantsLen (st.rParticipants R tid) = 1 ∧ th.participantShard (st.rParticipants R tid) 1 = s) ∨ ∀ i, 1 ≤ i → i ≤ th.participantsLen (st.rParticipants R tid) → th.participantOps (st.rParticipants R tid) i = OpSet.singleton ReqOp.read)) := by
    intro hact S I K hI1 hI2 hk hd hx
    obtain ⟨hcm, hdat, -⟩ := h_log_commit_entry S I hI1 hI2 hk
    rw [hx] at hcm hdat
    rw [hdat, hwd] at hd
    have hSs : S ≠ s := by
      rintro rfl
      rw [h_active_not_committed S tid hact] at hcm
      exact absurd hcm (by decide)
    have hbad : ∀ R, ¬ st.rTxnReadTs R tid = th.noCommitStamp → ¬((th.participantsLen (st.rParticipants R tid) = 1 ∧ th.participantShard (st.rParticipants R tid) 1 = s) ∨ (th.participantsLen (st.rParticipants R tid) = 1 ∧ th.participantShard (st.rParticipants R tid) 1 = S) ∨ ∀ i, 1 ≤ i → i ≤ th.participantsLen (st.rParticipants R tid) → th.participantOps (st.rParticipants R tid) i = OpSet.singleton ReqOp.read) := by
      intro R hR hmode
      obtain ⟨i, hi1, hi2, hi⟩ := (hpart _ _).1 (h_started_participant s tid R hR (Or.inl hact))
      obtain ⟨j, hj1, hj2, hj⟩ := (hpart _ _).1 (h_started_participant S tid R hR (Or.inr (Or.inl hcm)))
      rcases hmode with ⟨hl, h1⟩ | ⟨hl, h1⟩ | hall
      · have hj' : j = 1 := by omega
        rw [hj', h1] at hj
        exact hSs hj.symm
      · have hi' : i = 1 := by omega
        rw [hi', h1] at hi
        exact hSs hi
      · obtain ⟨m, hm1, hm2, hmS, hmw⟩ := h_write_recorded S tid K R hR hd
        rw [hall m hm1 hm2] at hmw
        exact absurd hmw (by decide)
    refine ⟨?_, fun R hR h => hbad R hR (h.elim Or.inl (fun h => Or.inr (Or.inr h)))⟩
    obtain ⟨R, hR⟩ := h_started_have_router s tid (Or.inl hact)
    cases hkind : th.logKind (listNth (st.log S) I) with
    | prepare => exact absurd hkind hk
    | commit =>
      have := h_local_entry_mode S I R hI1 hI2 hkind (by rw [hx]; exact hR)
      rw [hx] at this
      exact absurd (this.2.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h))) (hbad R hR)
    | commitDurable => rfl
  intro hst c hc
  split_ifs with hc0
  · intro mx hmx1 hmx2 hstable hact hnp hna hwe S I K hI1 hI2 hk hd
    have hold : ∀ I, 1 ≤ I → I ≤ ↑(st.log S).length → ¬ th.logKind (listNth (st.log S) I) = LogKind.prepare → FinMap.has K (th.logData (listNth (st.log S) I)) = true → th.logTs (listNth (st.log S) I) = (if tid = th.logTxn (listNth (st.log S) I) then mx + 1 else st.gCt (th.logTxn (listNth (st.log S) I))) := by
      intro I hI1 hI2 hk hd
      split_ifs with hx
      · exfalso
        obtain ⟨-, hb⟩ := hOld hact S I K hI1 hI2 hk hd hx.symm
        obtain ⟨R, hR⟩ := h_started_have_router s tid (Or.inl hact)
        subst hc0
        rcases h_local_stamp_mode s tid R hc hR with hp | ⟨-, hmode⟩
        · rw [hnp hact] at hp
          exact absurd hp (by decide)
        · exact hb R hR hmode
      · exact h_entry_ct S I K hI1 hI2 hk hd
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hI2 hk hd ⊢
      by_cases hI : I ≤ ↑(st.log s).length
      · rw [hlb _ _ _ hI1 hI] at hk hd ⊢
        exact hold I hI1 hI hk hd
      · have hIe : I = ↑(st.log s).length + 1 := by omega
        subst hIe
        rw [hll, (hcf _ _ _).2.2.1, (hcf _ _ _).2.1]
        simp
    · simp only [hS, ↓reduceIte] at hI2 hk hd ⊢
      exact hold I hI1 hI2 hk hd
  · intro hstable hact hprep hna hge hwe S I K hI1 hI2 hk hd
    obtain ⟨n, hn⟩ := (hsc c).resolve_left hc0
    have hcv : th.stampValue c = n := by rw [← hn, hsr]
    have hc' : th.timestamped n ∈ st.commitMessages s tid := by rw [hn]; exact hc
    have hold : ∀ I, 1 ≤ I → I ≤ ↑(st.log S).length → ¬ th.logKind (listNth (st.log S) I) = LogKind.prepare → FinMap.has K (th.logData (listNth (st.log S) I)) = true → th.logTs (listNth (st.log S) I) = (if tid = th.logTxn (listNth (st.log S) I) then th.stampValue c else st.gCt (th.logTxn (listNth (st.log S) I))) := by
      intro I hI1 hI2 hk hd
      split_ifs with hx
      · obtain ⟨hkd, -⟩ := hOld hact S I K hI1 hI2 hk hd hx.symm
        obtain ⟨C, hC⟩ := h_durable_has_coord S I hI1 hI2 hkd
        obtain ⟨Q, hQ⟩ := h_durable_member S I C hI1 hI2 hkd hC
        rw [← hx] at hC
        obtain ⟨Q', hQ'⟩ := h_stamp_member s tid n C hc' hC
        have h1 := h_stamp_upper s tid n C Q _ hc' hC (by rw [hx]; exact hQ)
        have h2 := h_durable_upper S I C Q' n hI1 hI2 hkd (by rw [← hx]; exact hC) (by rw [← hx]; exact hQ')
        rw [hcv]
        omega
      · exact h_entry_ct S I K hI1 hI2 hk hd
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hI2 hk hd ⊢
      by_cases hI : I ≤ ↑(st.log s).length
      · rw [hlb _ _ _ hI1 hI] at hk hd ⊢
        exact hold I hI1 hI hk hd
      · have hIe : I = ↑(st.log s).length + 1 := by omega
        subst hIe
        rw [hll, (hdf _ _ _ _).2.2.1, (hdf _ _ _ _).2.1]
        simp
    · simp only [hS, ↓reduceIte] at hI2 hk hd ⊢
      exact hold I hI1 hI2 hk hd

@[veil]
theorem ShardTxnRead_read_ops_current (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnRead._veil_dec_type_0 shard txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ χ_rep]
    [ShardTxnRead_dec_1 :
      veil_delta%
        @MongoDB_v3.ShardTxnRead._veil_dec_type_1 shard txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep writes] :
    ∀ (s : shard) (tid : txid) (k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnRead.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnRead_dec_0 ShardTxnRead_dec_1 s tid k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@read_ops_current ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [read_ops_current, snapshot_current, snap_write_in_ops]
  have hap : ∀ (l : List operation) (x : operation) (i : ℤ), 1 ≤ i → i ≤ (l.length:ℤ) → listNth (l ++ [x]) i = listNth l i := by
    have h := has
    iterate 47 (replace h := h.2)
    exact h.1
  have hal : ∀ (l : List operation) (x : operation), listNth (l ++ [x]) ((l.length:ℤ)+1) = x := by
    have h := has
    iterate 48 (replace h := h.2)
    exact h.1
  have hof : ∀ (kd : OpKind) (x : key) (v : versionValue), th.operationKind (th.makeOperation kd x v) = kd ∧ th.operationKey (th.makeOperation kd x v) = x ∧ th.operationValue (th.makeOperation kd x v) = v := by
    have h := has
    iterate 44 (replace h := h.2)
    exact h.1
  have core : ((∀ J : ℤ, 1 ≤ J → J ≤ ((st.shardOps s tid).length : ℤ) → th.operationKind (listNth (st.shardOps s tid) J) = OpKind.write → ¬ th.operationKey (listNth (st.shardOps s tid) J) = k) → v = th.logReadPrefix (st.log s) k (st.snapTs s tid) ((st.log s).length : ℤ)) →
    ∀ (S : shard) (T : txid) (I : ℤ), st.snapActive S T = true ∨ st.snapCommitted S T = true → 1 ≤ I →
      I ≤ ↑(if s = S ∧ tid = T then st.shardOps s tid ++ [th.makeOperation OpKind.read k v] else st.shardOps S T).length →
      th.operationKind (listNth (if s = S ∧ tid = T then st.shardOps s tid ++ [th.makeOperation OpKind.read k v] else st.shardOps S T) I) = OpKind.read →
      (∀ J : ℤ, 1 ≤ J → J < I → th.operationKind (listNth (if s = S ∧ tid = T then st.shardOps s tid ++ [th.makeOperation OpKind.read k v] else st.shardOps S T) J) = OpKind.write → ¬ th.operationKey (listNth (if s = S ∧ tid = T then st.shardOps s tid ++ [th.makeOperation OpKind.read k v] else st.shardOps S T) J) = th.operationKey (listNth (if s = S ∧ tid = T then st.shardOps s tid ++ [th.makeOperation OpKind.read k v] else st.shardOps S T) I)) →
      th.operationValue (listNth (if s = S ∧ tid = T then st.shardOps s tid ++ [th.makeOperation OpKind.read k v] else st.shardOps S T) I) = th.logReadPrefix (st.log S) (th.operationKey (listNth (if s = S ∧ tid = T then st.shardOps s tid ++ [th.makeOperation OpKind.read k v] else st.shardOps S T) I)) (st.snapTs S T) ((st.log S).length : ℤ) := by
    intro hv' S T I hsa h1 h2 h3 hJ
    by_cases hST : s = S ∧ tid = T
    · obtain ⟨rfl, rfl⟩ := hST
      have hc : s = s ∧ tid = tid := ⟨rfl, rfl⟩
      rw [if_pos hc] at h2 h3 hJ ⊢
      by_cases hI : I ≤ ((st.shardOps s tid).length : ℤ)
      · rw [hap _ _ _ h1 hI] at h3 ⊢
        exact h_read_ops_current s tid I hsa h1 hI h3 (fun J hJ1 hJ2 hw => by
          have := hJ J hJ1 hJ2 (by rw [hap (st.shardOps s tid) _ J hJ1 (by omega)]; exact hw)
          rwa [hap (st.shardOps s tid) _ J hJ1 (by omega), hap _ _ _ h1 hI] at this)
      · have hI' : I = ((st.shardOps s tid).length : ℤ) + 1 := by simp at h2; omega
        subst hI'
        rw [hal, (hof _ _ _).2.2, (hof _ _ _).2.1]
        apply hv'
        intro J hJ1 hJ2 hw hk
        exact hJ J hJ1 (by omega) (by rw [hap (st.shardOps s tid) _ J hJ1 hJ2]; exact hw) (by rw [hap (st.shardOps s tid) _ J hJ1 hJ2, hal, (hof _ _ _).2.1]; exact hk)
    · rw [if_neg hST] at h2 h3 hJ ⊢
      exact h_read_ops_current S T I hsa h1 h2 h3 hJ
  intro hne hsh hpr hreq hcoord hkey hact hnp hnab
  by_cases hTR : ∃ tOther : txid, ¬ tOther = tid ∧ ∃ i : ℤ, 1 ≤ i ∧ i ≤ ↑(List.length (st.log s)) ∧ ∃ j : ℤ, 1 ≤ j ∧ j ≤ ↑(List.length (st.log s)) ∧ th.logKind (listNth (st.log s) i) = LogKind.prepare ∧ th.logTxn (listNth (st.log s) i) = tOther ∧ ¬ th.logKind (listNth (st.log s) j) = LogKind.prepare ∧ th.logTxn (listNth (st.log s) j) = tOther ∧ th.logTs (listNth (st.log s) j) ≤ st.snapTs s tid ∧ FinMap.has k (th.logData (listNth (st.log s) j)) = true ∧ ¬ th.snapshotHasWrite (st.snapValues s tid) k = true
  · rw [if_pos hTR]
    intro hv hpc
    by_cases hnv : v = th.noVersion
    · rw [if_pos hnv]; intro _; exact core (fun _ => hv)
    · rw [if_neg hnv]; intro _; exact core (fun _ => hv)
  · rw [if_neg hTR]
    intro hv hpc
    have hv' : (∀ J : ℤ, 1 ≤ J → J ≤ ((st.shardOps s tid).length : ℤ) → th.operationKind (listNth (st.shardOps s tid) J) = OpKind.write → ¬ th.operationKey (listNth (st.shardOps s tid) J) = k) → v = th.logReadPrefix (st.log s) k (st.snapTs s tid) ((st.log s).length : ℤ) := by
      intro hnoW
      have hnw : th.snapshotHasWrite (st.snapValues s tid) k = false := by
        by_contra hw
        have hw' : th.snapshotHasWrite (st.snapValues s tid) k = true := by simpa using hw
        obtain ⟨J, hJ1, hJ2, hJ3, hJ4⟩ := h_snap_write_in_ops s tid k (Or.inl hact) hw'
        exact hnoW J hJ1 hJ2 hJ3 hJ4
      rw [hv]
      exact h_snapshot_current s tid k hact hnw (by
        intro x hx1 hx2 hx3 y hy1 hy2 hk1 hk2 hk3 hk4 hk5
        by_contra hns
        exact hTR ⟨th.logTxn (listNth (st.log s) x), hx1, x, hx2, hx3, y, hy1, hy2, hk1, rfl, hk2, hk3, hk4, hk5, hns⟩)
    by_cases hnv : v = th.noVersion
    · rw [if_pos hnv]; intro _; exact core hv'
    · rw [if_neg hnv]; intro _; exact core hv'

@[veil]
theorem ShardTxnCommit_durable_upper (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v3.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v3.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@durable_upper ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [durable_upper, stamp_upper]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcf,hdf,_,_,happ,hlast,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hsc,_,hsr,_⟩ := has
  intro hsh a ha
  by_cases hc : a = th.noCommitStamp
  · rw [if_pos hc]
    intro mx hm1 hm2 hst hact hnp hnab hww S I C Q Y hI1 hI2
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, true_implies, List.length_append, List.length_singleton] at hI2 ⊢
      by_cases hIl : I ≤ ((st.log s).length : ℤ)
      · rw [happ (st.log s) _ I hI1 hIl]
        exact h_durable_upper s I C Q Y hI1 hIl
      · have : I = ((st.log s).length : ℤ) + 1 := by push_cast at hI2; omega
        rw [this, hlast, (hcf _ _ _).1]
        intro h
        cases h
    · simp only [if_neg hS] at hI2 ⊢
      exact h_durable_upper S I C Q Y hI1 hI2
  · rw [if_neg hc]
    intro h1 h2 h3 h4 h5 hww S I C Q Y hI1 hI2
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, true_implies, List.length_append, List.length_singleton] at hI2 ⊢
      by_cases hIl : I ≤ ((st.log s).length : ℤ)
      · rw [happ (st.log s) _ I hI1 hIl]
        exact h_durable_upper s I C Q Y hI1 hIl
      · have : I = ((st.log s).length : ℤ) + 1 := by push_cast at hI2; omega
        rw [this, hlast, (hdf _ _ _ _).1, (hdf _ _ _ _).2.2.1, (hdf _ _ _ _).2.1]
        intro _ hcs hy
        rcases hsc a with h | ⟨n, hn⟩
        · exact absurd h hc
        · subst hn
          rw [hsr]
          exact h_stamp_upper s tid n C Q Y ha hcs hy
    · simp only [if_neg hS] at hI2 ⊢
      exact h_durable_upper S I C Q Y hI1 hI2

@[veil]
theorem ShardTxnCommit_durable_member (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v3.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v3.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@durable_member ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [durable_member, stamp_member]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcf,hdf,_,_,happ,hlast,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hsc,_,hsr,_⟩ := has
  intro hsh a ha
  by_cases hc : a = th.noCommitStamp
  · rw [if_pos hc]
    intro mx hm1 hm2 hst hact hnp hnab hww S I C hI1 hI2
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, true_implies, List.length_append, List.length_singleton] at hI2 ⊢
      by_cases hIl : I ≤ ((st.log s).length : ℤ)
      · rw [happ (st.log s) _ I hI1 hIl]
        exact h_durable_member s I C hI1 hIl
      · have : I = ((st.log s).length : ℤ) + 1 := by push_cast at hI2; omega
        rw [this, hlast, (hcf _ _ _).1]
        intro h
        cases h
    · simp only [if_neg hS] at hI2 ⊢
      exact h_durable_member S I C hI1 hI2
  · rw [if_neg hc]
    intro h1 h2 h3 h4 h5 hww S I C hI1 hI2
    by_cases hS : s = S
    · subst hS
      simp only [↓reduceIte, true_implies, List.length_append, List.length_singleton] at hI2 ⊢
      by_cases hIl : I ≤ ((st.log s).length : ℤ)
      · rw [happ (st.log s) _ I hI1 hIl]
        exact h_durable_member s I C hI1 hIl
      · have : I = ((st.log s).length : ℤ) + 1 := by push_cast at hI2; omega
        rw [this, hlast, (hdf _ _ _ _).1, (hdf _ _ _ _).2.2.1, (hdf _ _ _ _).2.1]
        intro _ hcs
        rcases hsc a with h | ⟨n, hn⟩
        · exact absurd h hc
        · subst hn
          rw [hsr]
          exact h_stamp_member s tid n C ha hcs
    · simp only [if_neg hS] at hI2 ⊢
      exact h_durable_member S I C hI1 hI2

@[veil]
theorem ShardTxnRead_prepared_after_readers (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnRead._veil_dec_type_0 shard txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ χ_rep]
    [ShardTxnRead_dec_1 :
      veil_delta%
        @MongoDB_v3.ShardTxnRead._veil_dec_type_1 shard txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep writes] :
    ∀ (s : shard) (tid : txid) (k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnRead.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnRead_dec_0 ShardTxnRead_dec_1 s tid k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@prepared_after_readers ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [prepared_after_readers]
  have hap : ∀ (l : List operation) (x : operation) (i : ℤ), 1 ≤ i → i ≤ (l.length:ℤ) → listNth (l ++ [x]) i = listNth l i := by
    have h := has
    iterate 47 (replace h := h.2)
    exact h.1
  have hal : ∀ (l : List operation) (x : operation), listNth (l ++ [x]) ((l.length:ℤ)+1) = x := by
    have h := has
    iterate 48 (replace h := h.2)
    exact h.1
  have hof : ∀ (kd : OpKind) (x : key) (v : versionValue), th.operationKind (th.makeOperation kd x v) = kd ∧ th.operationKey (th.makeOperation kd x v) = x ∧ th.operationValue (th.makeOperation kd x v) = v := by
    have h := has
    iterate 44 (replace h := h.2)
    exact h.1
  intro hne hsh hpr hreq hcoord hkey hact hnp hnab
  have core : (∀ (x : txid), ¬x = tid → st.snapActive s x = true → st.snapPrepared s x = true → st.snapActive s x = true → th.snapshotHasWrite (st.snapValues s x) k = true → st.snapTs s tid < st.snapPrepareTs s x) →
    ∀ (S : shard) (T T2 : txid) (I : ℤ), st.snapActive S T2 = true → st.snapPrepared S T2 = true → (st.snapActive S T = true ∨ st.snapCommitted S T = true) → 1 ≤ I →
      I ≤ ↑(if s = S ∧ tid = T then st.shardOps s tid ++ [th.makeOperation OpKind.read k v] else st.shardOps S T).length →
      th.operationKind (listNth (if s = S ∧ tid = T then st.shardOps s tid ++ [th.makeOperation OpKind.read k v] else st.shardOps S T) I) = OpKind.read →
      th.snapshotHasWrite (st.snapValues S T2) (th.operationKey (listNth (if s = S ∧ tid = T then st.shardOps s tid ++ [th.makeOperation OpKind.read k v] else st.shardOps S T) I)) = true →
      (∀ J : ℤ, 1 ≤ J → J < I → th.operationKind (listNth (if s = S ∧ tid = T then st.shardOps s tid ++ [th.makeOperation OpKind.read k v] else st.shardOps S T) J) = OpKind.write → ¬ th.operationKey (listNth (if s = S ∧ tid = T then st.shardOps s tid ++ [th.makeOperation OpKind.read k v] else st.shardOps S T) J) = th.operationKey (listNth (if s = S ∧ tid = T then st.shardOps s tid ++ [th.makeOperation OpKind.read k v] else st.shardOps S T) I)) →
      st.snapTs S T < st.snapPrepareTs S T2 := by
    intro hpc S T T2 I ha2 hp2 hsa h1 h2 h3 hw hJ
    by_cases hST : s = S ∧ tid = T
    · obtain ⟨rfl, rfl⟩ := hST
      have hc : s = s ∧ tid = tid := ⟨rfl, rfl⟩
      rw [if_pos hc] at h2 h3 hw hJ
      by_cases hI : I ≤ ((st.shardOps s tid).length : ℤ)
      · rw [hap _ _ _ h1 hI] at h3 hw hJ
        exact h_prepared_after_readers s tid T2 I ha2 hp2 hsa h1 hI h3 hw (fun J hJ1 hJ2 hwr => by
          have := hJ J hJ1 hJ2 (by rw [hap (st.shardOps s tid) _ J hJ1 (by omega)]; exact hwr)
          rwa [hap (st.shardOps s tid) _ J hJ1 (by omega)] at this)
      · have hI' : I = ((st.shardOps s tid).length : ℤ) + 1 := by simp at h2; omega
        subst hI'
        rw [hal, (hof _ _ _).2.1] at hw
        have hT2 : ¬ T2 = tid := by
          intro h
          subst h
          have := hnp hact
          rw [this] at hp2
          cases hp2
        exact hpc T2 hT2 ha2 hp2 ha2 hw
    · rw [if_neg hST] at h2 h3 hw hJ
      exact h_prepared_after_readers S T T2 I ha2 hp2 hsa h1 h2 h3 hw hJ
  by_cases hTR : ∃ tOther : txid, ¬ tOther = tid ∧ ∃ i : ℤ, 1 ≤ i ∧ i ≤ ↑(List.length (st.log s)) ∧ ∃ j : ℤ, 1 ≤ j ∧ j ≤ ↑(List.length (st.log s)) ∧ th.logKind (listNth (st.log s) i) = LogKind.prepare ∧ th.logTxn (listNth (st.log s) i) = tOther ∧ ¬ th.logKind (listNth (st.log s) j) = LogKind.prepare ∧ th.logTxn (listNth (st.log s) j) = tOther ∧ th.logTs (listNth (st.log s) j) ≤ st.snapTs s tid ∧ FinMap.has k (th.logData (listNth (st.log s) j)) = true ∧ ¬ th.snapshotHasWrite (st.snapValues s tid) k = true
  · rw [if_pos hTR]
    intro hv hpc
    by_cases hnv : v = th.noVersion
    · rw [if_pos hnv]; intro _; exact core hpc
    · rw [if_neg hnv]; intro _; exact core hpc
  · rw [if_neg hTR]
    intro hv hpc
    by_cases hnv : v = th.noVersion
    · rw [if_pos hnv]; intro _; exact core hpc
    · rw [if_neg hnv]; intro _; exact core hpc

@[veil]
theorem ShardTxnCommit_stamp_all_voted (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnCommit._veil_dec_type_0 key txid router shard operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited) χ_rep]
    [ShardTxnStart_dec_1 :
      veil_delta%
        @MongoDB_v3.ShardTxnStart._veil_dec_type_1 shard χ txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep]
    [ShardTxnPrepare_dec_0 :
      veil_delta%
        @MongoDB_v3.ShardTxnPrepare._veil_dec_type_0 shard key txid router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) χ_rep] :
    ∀ (s : shard) (tid : txid) (_k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnCommit.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnCommit_dec_0 ShardTxnStart_dec_1 ShardTxnPrepare_dec_0 s tid _k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@stamp_all_voted ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [stamp_all_voted]
  have aux : ∀ (a : commitStamp) (P : shard) (T : txid) (X : ℤ),
      (th.timestamped X ∈ if s = P ∧ tid = T then Finset.erase (st.commitMessages s tid) a else st.commitMessages P T) →
      th.timestamped X ∈ st.commitMessages P T := by
    intro a P T X hm
    by_cases h : s = P ∧ tid = T
    · rw [if_pos h] at hm
      obtain ⟨h1, h2⟩ := h
      subst h1
      subst h2
      exact Finset.mem_of_mem_erase hm
    · rw [if_neg h] at hm
      exact hm
  intro hsh a ha
  by_cases hc : a = th.noCommitStamp
  · rw [if_pos hc]
    intro mx hm1 hm2 hst hact hnp hnab hww P T X C Q hm hcs hq
    exact h_stamp_all_voted P T X C Q (aux a P T X hm) hcs hq
  · rw [if_neg hc]
    intro h1 h2 h3 h4 h5 hww P T X C Q hm hcs hq
    exact h_stamp_all_voted P T X C Q (aux a P T X hm) hcs hq

@[veil]
theorem ShardTxnWrite_read_ops_current (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.ShardTxnWrite._veil_dec_type_0 shard txid key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ χ_rep
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited) writes] :
    ∀ (s : shard) (tid : txid) (k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ShardTxnWrite.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub ShardTxnWrite_dec_0 s tid k)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@read_ops_current ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [read_ops_current]
  have hap : ∀ (l : List operation) (x : operation) (i : ℤ), 1 ≤ i → i ≤ (l.length:ℤ) → listNth (l ++ [x]) i = listNth l i := by
    have h := has
    iterate 47 (replace h := h.2)
    exact h.1
  have hal : ∀ (l : List operation) (x : operation), listNth (l ++ [x]) ((l.length:ℤ)+1) = x := by
    have h := has
    iterate 48 (replace h := h.2)
    exact h.1
  have hof : ∀ (kd : OpKind) (x : key) (v : versionValue), th.operationKind (th.makeOperation kd x v) = kd ∧ th.operationKey (th.makeOperation kd x v) = x ∧ th.operationValue (th.makeOperation kd x v) = v := by
    have h := has
    iterate 44 (replace h := h.2)
    exact h.1
  intro hsh hpr hne hreq hcoord hkey hact hnp hnab S T I hsa h1 h2 h3 hJ
  by_cases hST : s = S ∧ tid = T
  · obtain ⟨rfl, rfl⟩ := hST
    have hc : s = s ∧ tid = tid := ⟨rfl, rfl⟩
    rw [if_pos hc] at h2 h3 hJ ⊢
    by_cases hI : I ≤ ((st.shardOps s tid).length : ℤ)
    · rw [hap _ _ _ h1 hI] at h3 ⊢
      exact h_read_ops_current s tid I hsa h1 hI h3 (fun J hJ1 hJ2 hw => by
        have := hJ J hJ1 hJ2 (by rw [hap (st.shardOps s tid) _ J hJ1 (by omega)]; exact hw)
        rwa [hap (st.shardOps s tid) _ J hJ1 (by omega), hap _ _ _ h1 hI] at this)
    · have hI' : I = ((st.shardOps s tid).length : ℤ) + 1 := by simp at h2; omega
      subst hI'
      rw [hal, (hof _ _ _).1] at h3
      cases h3
  · rw [if_neg hST] at h2 h3 hJ ⊢
    exact h_read_ops_current S T I hsa h1 h2 h3 hJ

@[veil]
theorem RouterTxnOp_started_participant (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.RouterTxnOp._veil_dec_type_0 txid χ shard key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep] :
    ∀ (r : router) (s : shard) (tid : txid) (k : key) (op : ReqOp),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@RouterTxnOp.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub RouterTxnOp_dec_0 r s tid k op)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@started_participant ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [started_participant, router_unique]
  have hhp : ∀ (p : participantSeq) (s : shard), th.hasParticipant p s = true ↔ ∃ i : ℤ, 1 ≤ i ∧ i ≤ th.participantsLen p ∧ th.participantShard p i = s := by
    have h := has
    iterate 6 (replace h := h.2)
    exact h.1
  have hnn : ∀ (p : participantSeq), 0 ≤ th.participantsLen p := by
    have h := has
    iterate 3 (replace h := h.2)
    exact h.1
  have hul : ∀ (p : participantSeq) (s : shard) (o : ReqOp), (th.hasParticipant p s = true → th.participantsLen (th.updateParticipants p s o) = th.participantsLen p) ∧ (th.hasParticipant p s = false → th.participantsLen (th.updateParticipants p s o) = th.participantsLen p + 1) := by
    have h := has
    iterate 7 (replace h := h.2)
    intro p s o
    have h' := h.1 p s o
    constructor
    · intro hh
      rw [if_pos hh] at h'
      omega
    · intro hh
      rw [if_neg (by simp [hh])] at h'
      omega
  have hlen : ∀ (p : participantSeq) (s : shard) (o : ReqOp), th.participantsLen p ≤ th.participantsLen (th.updateParticipants p s o) := by
    intro p s o
    cases hb : th.hasParticipant p s
    · have := (hul p s o).2 hb; omega
    · have := (hul p s o).1 hb; omega
  have hus : ∀ (p : participantSeq) (s : shard) (o : ReqOp) (i : ℤ), 1 ≤ i → i ≤ th.participantsLen p → th.participantShard (th.updateParticipants p s o) i = th.participantShard p i := by
    have h := has
    iterate 8 (replace h := h.2)
    exact h.1
  have hulast : ∀ (p : participantSeq) (s : shard) (o : ReqOp), th.hasParticipant p s = false → th.participantShard (th.updateParticipants p s o) (th.participantsLen p + 1) = s ∧ th.participantOps (th.updateParticipants p s o) (th.participantsLen p + 1) = OpSet.singleton o := by
    have h := has
    iterate 10 (replace h := h.2)
    exact h.1
  have hupd : ∀ (p : participantSeq) (s : shard) (o : ReqOp), th.hasParticipant (th.updateParticipants p s o) s = true := by
    intro p s o
    by_cases hh : th.hasParticipant p s = true
    · obtain ⟨i, h1, h2, h3⟩ := (hhp _ _).1 hh
      refine (hhp _ _).2 ⟨i, h1, ?_, ?_⟩
      · have := hlen p s o; omega
      · rw [hus _ _ _ _ h1 h2]; exact h3
    · have hf : th.hasParticipant p s = false := by simpa using hh
      have := hnn p
      refine (hhp _ _).2 ⟨th.participantsLen p + 1, by omega, ?_, (hulast _ _ _ hf).1⟩
      have := (hul p s o).2 hf
      omega
  intro hop hab hric hrts hcat hreq S T R hRs hcase
  by_cases hRT : r = R ∧ tid = T
  · obtain ⟨rfl, rfl⟩ := hRT
    have hc : r = r ∧ tid = tid := ⟨rfl, rfl⟩
    rw [if_pos hc]
    by_cases hSs : s = S
    · subst hSs; exact hupd _ _ _
    · rw [if_neg (fun h => hSs h.1)] at hcase
      have hp := h_started_participant S tid r hRs hcase
      obtain ⟨i, h1, h2, h3⟩ := (hhp _ _).1 hp
      refine (hhp _ _).2 ⟨i, h1, ?_, ?_⟩
      · have := hlen (st.rParticipants r tid) s op; omega
      · rw [hus _ _ _ _ h1 h2]; exact h3
  · have hT : ¬ tid = T := by
      intro h
      exact hRT ⟨h_router_unique r R tid hrts (by rw [h]; exact hRs), h⟩
    rw [if_neg hRT]
    rw [if_neg (fun h => hT h.2)] at hcase
    exact h_started_participant S T R hRs hcase

@[veil]
theorem RouterTxnOp_write_recorded (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.RouterTxnOp._veil_dec_type_0 txid χ shard key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep] :
    ∀ (r : router) (s : shard) (tid : txid) (k : key) (op : ReqOp),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@RouterTxnOp.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub RouterTxnOp_dec_0 r s tid k op)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@write_recorded ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [write_recorded, router_unique]
  have hul : ∀ (p : participantSeq) (s : shard) (o : ReqOp), (th.hasParticipant p s = true → th.participantsLen (th.updateParticipants p s o) = th.participantsLen p) ∧ (th.hasParticipant p s = false → th.participantsLen (th.updateParticipants p s o) = th.participantsLen p + 1) := by
    have h := has
    iterate 7 (replace h := h.2)
    intro p s o
    have h' := h.1 p s o
    constructor
    · intro hh
      rw [if_pos hh] at h'
      omega
    · intro hh
      rw [if_neg (by simp [hh])] at h'
      omega
  have hlen : ∀ (p : participantSeq) (s : shard) (o : ReqOp), th.participantsLen p ≤ th.participantsLen (th.updateParticipants p s o) := by
    intro p s o
    cases hb : th.hasParticipant p s
    · have := (hul p s o).2 hb; omega
    · have := (hul p s o).1 hb; omega
  have hus : ∀ (p : participantSeq) (s : shard) (o : ReqOp) (i : ℤ), 1 ≤ i → i ≤ th.participantsLen p → th.participantShard (th.updateParticipants p s o) i = th.participantShard p i := by
    have h := has
    iterate 8 (replace h := h.2)
    exact h.1
  have hupo : ∀ (p : participantSeq) (s : shard) (o : ReqOp) (i : ℤ), 1 ≤ i → i ≤ th.participantsLen p →
      (th.participantShard p i = s → th.participantOps (th.updateParticipants p s o) i = (th.participantOps p i).insert o) ∧
      (¬ th.participantShard p i = s → th.participantOps (th.updateParticipants p s o) i = th.participantOps p i) := by
    have h := has
    iterate 9 (replace h := h.2)
    intro p s o i h1 h2
    have h' := h.1 p s o i h1 h2
    constructor
    · intro hh
      rw [if_pos hh] at h'
      exact h'
    · intro hh
      rw [if_neg hh] at h'
      exact h'
  have hins : ∀ (os : OpSet) (o : ReqOp), os.hasWrite = true → (os.insert o).hasWrite = true := by
    intro os o h
    cases o <;> simp [OpSet.insert, h]
  intro hop hab hric hrts hcat hreq S T K R hRs hw
  by_cases hRT : r = R ∧ tid = T
  · obtain ⟨rfl, rfl⟩ := hRT
    have hc : r = r ∧ tid = tid := ⟨rfl, rfl⟩
    rw [if_pos hc]
    obtain ⟨I, h1, h2, h3, h4⟩ := h_write_recorded S tid K r hRs hw
    refine ⟨I, h1, ?_, ?_, ?_⟩
    · have := hlen (st.rParticipants r tid) s op; omega
    · rw [hus _ _ _ _ h1 h2]; exact h3
    · by_cases hs : th.participantShard (st.rParticipants r tid) I = s
      · rw [(hupo _ _ _ _ h1 h2).1 hs]; exact hins _ _ h4
      · rw [(hupo _ _ _ _ h1 h2).2 hs]; exact h4
  · have hT : ¬ tid = T := by
      intro h
      exact hRT ⟨h_router_unique r R tid hrts (by rw [h]; exact hRs), h⟩
    rw [if_neg hRT]
    exact h_write_recorded S T K R hRs hw

@[veil]
theorem RouterTxnOp_write_req_recorded (ρ : Type) (σ : Type) (key : Type) [key_dec_eq : DecidableEq.{1} key]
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
        @MongoDB_v3.RouterTxnOp._veil_dec_type_0 txid χ shard key router operation (List operation) commitStamp
          (List txid) versionValue participantSeq (List shard) request (List request) logEntry (List logEntry) writeMap
          snapshotMap (Finset Int) (Finset commitStamp) status χ_rep] :
    ∀ (r : router) (s : shard) (tid : txid) (k : key) (op : ReqOp),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@RouterTxnOp.ext ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub RouterTxnOp_dec_0 r s tid k op)
        (@Assumptions ρ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum
          ρ_sub)
        (@Invariants ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@write_req_recorded ρ σ key key_dec_eq key_inhabited txid txid_dec_eq txid_inhabited router router_dec_eq
          router_inhabited shard shard_dec_eq shard_inhabited operation operation_dec_eq operation_inhabited
          (List operation) (@_root_.MongoDB_v3.proof_inst.opSeq_dec_eq operation operation_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.opSeq_inhabited operation) commitStamp commitStamp_dec_eq commitStamp_inhabited
          (List txid) (@_root_.MongoDB_v3.proof_inst.txnOrder_dec_eq txid txid_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.txnOrder_inhabited txid) versionValue versionValue_dec_eq
          versionValue_inhabited participantSeq participantSeq_dec_eq participantSeq_inhabited (List shard)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_dec_eq shard shard_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.shardSeq_inhabited shard) request request_dec_eq request_inhabited
          (List request) (@_root_.MongoDB_v3.proof_inst.requestSeq_dec_eq request request_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.requestSeq_inhabited request) logEntry logEntry_dec_eq logEntry_inhabited
          (List logEntry) (@_root_.MongoDB_v3.proof_inst.logSeq_dec_eq logEntry logEntry_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.logSeq_inhabited logEntry) writeMap writeMap_dec_eq writeMap_inhabited
          snapshotMap snapshotMap_dec_eq snapshotMap_inhabited (Finset Int)
          (@_root_.MongoDB_v3.proof_inst.timestampSet_dec_eq) (@_root_.MongoDB_v3.proof_inst.timestampSet_inhabited)
          (Finset commitStamp) (@_root_.MongoDB_v3.proof_inst.stampSet_dec_eq commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.stampSet_inhabited commitStamp) (@_root_.MongoDB_v3.proof_inst.timestamps)
          (@_root_.MongoDB_v3.proof_inst.stamps commitStamp commitStamp_dec_eq)
          (@_root_.MongoDB_v3.proof_inst.timestampMembers)
          (@_root_.MongoDB_v3.proof_inst.stampMembers commitStamp commitStamp_dec_eq) writes
          (@_root_.MongoDB_v3.proof_inst.sq shard shard_inhabited)
          (@_root_.MongoDB_v3.proof_inst.rq request request_inhabited)
          (@_root_.MongoDB_v3.proof_inst.lq logEntry logEntry_inhabited)
          (@_root_.MongoDB_v3.proof_inst.oq operation operation_inhabited)
          (@_root_.MongoDB_v3.proof_inst.tq txid txid_inhabited) status status_dec_eq status_inhabited status_Enum χ
          χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [write_req_recorded, router_unique]
  have hhp : ∀ (p : participantSeq) (s : shard), th.hasParticipant p s = true ↔ ∃ i : ℤ, 1 ≤ i ∧ i ≤ th.participantsLen p ∧ th.participantShard p i = s := by
    have h := has
    iterate 6 (replace h := h.2)
    exact h.1
  have hnn : ∀ (p : participantSeq), 0 ≤ th.participantsLen p := by
    have h := has
    iterate 3 (replace h := h.2)
    exact h.1
  have hul : ∀ (p : participantSeq) (s : shard) (o : ReqOp), (th.hasParticipant p s = true → th.participantsLen (th.updateParticipants p s o) = th.participantsLen p) ∧ (th.hasParticipant p s = false → th.participantsLen (th.updateParticipants p s o) = th.participantsLen p + 1) := by
    have h := has
    iterate 7 (replace h := h.2)
    intro p s o
    have h' := h.1 p s o
    constructor
    · intro hh
      rw [if_pos hh] at h'
      omega
    · intro hh
      rw [if_neg (by simp [hh])] at h'
      omega
  have hlen : ∀ (p : participantSeq) (s : shard) (o : ReqOp), th.participantsLen p ≤ th.participantsLen (th.updateParticipants p s o) := by
    intro p s o
    cases hb : th.hasParticipant p s
    · have := (hul p s o).2 hb; omega
    · have := (hul p s o).1 hb; omega
  have hus : ∀ (p : participantSeq) (s : shard) (o : ReqOp) (i : ℤ), 1 ≤ i → i ≤ th.participantsLen p → th.participantShard (th.updateParticipants p s o) i = th.participantShard p i := by
    have h := has
    iterate 8 (replace h := h.2)
    exact h.1
  have hupo : ∀ (p : participantSeq) (s : shard) (o : ReqOp) (i : ℤ), 1 ≤ i → i ≤ th.participantsLen p →
      (th.participantShard p i = s → th.participantOps (th.updateParticipants p s o) i = (th.participantOps p i).insert o) ∧
      (¬ th.participantShard p i = s → th.participantOps (th.updateParticipants p s o) i = th.participantOps p i) := by
    have h := has
    iterate 9 (replace h := h.2)
    intro p s o i h1 h2
    have h' := h.1 p s o i h1 h2
    constructor
    · intro hh
      rw [if_pos hh] at h'
      exact h'
    · intro hh
      rw [if_neg hh] at h'
      exact h'
  have hulast : ∀ (p : participantSeq) (s : shard) (o : ReqOp), th.hasParticipant p s = false → th.participantShard (th.updateParticipants p s o) (th.participantsLen p + 1) = s ∧ th.participantOps (th.updateParticipants p s o) (th.participantsLen p + 1) = OpSet.singleton o := by
    have h := has
    iterate 10 (replace h := h.2)
    exact h.1
  have hins : ∀ (os : OpSet) (o : ReqOp), os.hasWrite = true → (os.insert o).hasWrite = true := by
    intro os o h
    cases o <;> simp [OpSet.insert, h]
  have hkeep : ∀ (p : participantSeq) (S s : shard) (o : ReqOp), (∃ I : ℤ, 1 ≤ I ∧ I ≤ th.participantsLen p ∧ th.participantShard p I = S ∧ (th.participantOps p I).hasWrite = true) →
      ∃ I : ℤ, 1 ≤ I ∧ I ≤ th.participantsLen (th.updateParticipants p s o) ∧ th.participantShard (th.updateParticipants p s o) I = S ∧ (th.participantOps (th.updateParticipants p s o) I).hasWrite = true := by
    intro p S s o ⟨I, h1, h2, h3, h4⟩
    refine ⟨I, h1, ?_, ?_, ?_⟩
    · have := hlen p s o; omega
    · rw [hus _ _ _ _ h1 h2]; exact h3
    · by_cases hs : th.participantShard p I = s
      · rw [(hupo _ _ _ _ h1 h2).1 hs]; exact hins _ _ h4
      · rw [(hupo _ _ _ _ h1 h2).2 hs]; exact h4
  have hnewp : ∀ (p : participantSeq) (s : shard), ∃ I : ℤ, 1 ≤ I ∧ I ≤ th.participantsLen (th.updateParticipants p s ReqOp.write) ∧ th.participantShard (th.updateParticipants p s ReqOp.write) I = s ∧ (th.participantOps (th.updateParticipants p s ReqOp.write) I).hasWrite = true := by
    intro p s
    by_cases hh : th.hasParticipant p s = true
    · obtain ⟨i, h1, h2, h3⟩ := (hhp _ _).1 hh
      refine ⟨i, h1, ?_, ?_, ?_⟩
      · have := hlen p s ReqOp.write; omega
      · rw [hus _ _ _ _ h1 h2]; exact h3
      · rw [(hupo _ _ _ _ h1 h2).1 h3]; rfl
    · have hf : th.hasParticipant p s = false := by simpa using hh
      have := hnn p
      have := (hul p s ReqOp.write).2 hf
      refine ⟨th.participantsLen p + 1, by omega, by omega, (hulast _ _ _ hf).1, ?_⟩
      rw [(hulast _ _ _ hf).2]; rfl
  have hal : ∀ (l : List request) (x : request), listNth (l ++ [x]) ((l.length:ℤ)+1) = x := by
    have h := has
    iterate 22 (replace h := h.2)
    exact h.1
  have hrop : ∀ (kk : key) (o : ReqOp) (sh : shard) (c f : Bool) (ts : ℤ), th.reqOp (th.makeRequest kk o sh c f ts) = o := by
    intro kk o sh c f ts
    have h := has
    iterate 17 (replace h := h.2)
    have h' := h.1 kk o sh
    cases c <;> cases f
    · exact (h'.1.1 ts).2.2.1
    · exact (h'.1.2 ts).2.2.1
    · exact (h'.2.1 ts).2.2.1
    · exact (h'.2.2 ts).2.2.1
  intro hop hab hric hrts hcat hreq S T J R hRs h1 h2 h3 h4
  by_cases hST : s = S ∧ tid = T
  · obtain ⟨rfl, rfl⟩ := hST
    have hc : s = s ∧ tid = tid := ⟨rfl, rfl⟩
    rw [if_pos hc] at h2 h3 h4
    have hl0 : ((st.shardTxnReqs s tid).length : ℤ) = 0 := by simp [hreq]
    have hJ : J = ((st.shardTxnReqs s tid).length : ℤ) + 1 := by simp at h2; omega
    subst hJ
    rw [hal, hrop] at h4
    have hRr : r = R := h_router_unique r R tid hrts hRs
    subst hRr
    have hc2 : r = r ∧ tid = tid := ⟨rfl, rfl⟩
    rw [if_pos hc2]
    subst h4
    exact hnewp _ _
  · rw [if_neg hST] at h2 h3 h4
    have hold := h_write_req_recorded S T J R hRs h1 h2 h3 h4
    by_cases hRT : r = R ∧ tid = T
    · obtain ⟨rfl, rfl⟩ := hRT
      have hc : r = r ∧ tid = tid := ⟨rfl, rfl⟩
      rw [if_pos hc]
      exact hkeep _ _ _ _ hold
    · rw [if_neg hRT]
      exact hold
end InVeilProofs

#shrink_vc_premises "results/ablation/premise-selection/proofs/mongodb-distributed-transactions-premises-off/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end MongoDB_v3
