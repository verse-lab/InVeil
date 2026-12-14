import Mathlib.Data.FinEnum
import VeilRefinement.AssumptionWitness
import VeilRefinement.TLA.FinSetOfTSet
import VeilRefinement.Frontend
import VeilRefinement.TLA.Sequences
import VeilRefinement.TLA.FinSet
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

/-! Faithful finite-function/integer port of CahillSSIModel.tla.
Sequences are extensional values with domain 1..Len; arithmetic uses Int.
CHOOSE is fixed by theory functions, including AbortOpSeq; no action enumerates
a runtime container. -/

namespace CahillEvents

/-- The `reason` strings of the `abort` records, one constructor each. Only
    `op` is ever inspected upstream, so the reason never affects a guard or
    the property; it is kept for record equality. -/
@[veil_decl] inductive AbortReason where
  /-- "in attempted commit, to preserve serializability" -/
  | commitSSI
  /-- "forced by First Committer Wins" -/
  | firstCommitterWins
  /-- "voluntary" -/
  | voluntary
  /-- "in attempted read, to preserve serializability" -/
  | readSSI
  /-- "in attempted write, to preserve serializability" -/
  | writeSSI
  /-- "forced by deadlock-prevention" -/
  | deadlockPrevention

/-- A nonempty directed path can share vertices and may return to its start. -/
def hasPath {α π : Type} [TLA.TSeq α π] (edge : α → α → Prop) (a b : α) : Prop :=
  ∃ p : π, 2 ≤ TLA.TSeq.len p ∧ TLA.TSeq.nth p 1 = a ∧ TLA.TSeq.nth p (TLA.TSeq.len p) = b ∧
    ∀ i : Int, 1 ≤ i → i < TLA.TSeq.len p → edge (TLA.TSeq.nth p i) (TLA.TSeq.nth p (i + 1))

end CahillEvents

veil module CahillSSI

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
open CahillEvents
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

type txn
type key
type event
type historySeq
instantiate histories : TLA.TSeq event historySeq
type txnSet
instantiate transactions : TLA.FinSet txn txnSet
open TLA
type lockMap
type waitMap
type txnPath
instantiate paths : TLA.TSeq txn txnPath
enum HistoryFilter = {byCommit, byWrite, byCommittedWrite}
enum EventKind = {ebegin, ecommit, eabort, eread, ewrite}

-- A tag determines which fields exist on the TLA+ record.
immutable function beginEvent : txn → event
immutable function commitEvent : txn → event
immutable function abortEvent : txn → AbortReason → event
immutable function readEvent : txn → key → txn → event
immutable function writeEvent : txn → key → event
immutable function eventKind : event → EventKind
immutable function eventTxn : event → txn
immutable function eventReason : event → AbortReason
immutable function eventKey : event → key
immutable function eventVersion : event → txn

immutable function selectHistory : historySeq → HistoryFilter → key → historySeq
immutable function historyRank : historySeq → HistoryFilter → key → Int → Int
immutable function chooseIndex : historySeq → event → Int
immutable relation containsEvent : historySeq → event → Bool
immutable relation activeOrFinalized : historySeq → txn → Bool
immutable relation aborted : historySeq → txn → Bool
immutable relation readKeys : historySeq → txn → key → Bool

immutable individual noTxnChoice : txn
immutable function chooseTxn : txnSet → txn
immutable function activeOwners : historySeq → lockMap → key → txnSet
immutable function abortLosers : lockMap → waitMap → txn → txnSet
immutable function abortSeq : txnSet → historySeq

immutable individual locksEmpty : lockMap
immutable relation locksHold : lockMap → txn → key → Bool
immutable function grantLock : lockMap → txn → key → lockMap
immutable function releaseLocks : lockMap → txn → lockMap
immutable function releaseCommitLocks : lockMap → txn → txnSet → lockMap
immutable individual waitsEmpty : waitMap
immutable relation hasWait : waitMap → txn → Bool
immutable function waitKey : waitMap → txn → key
immutable function setWait : waitMap → txn → key → waitMap
immutable function clearWait : waitMap → txn → waitMap
immutable function clearLoserWaits : waitMap → txnSet → waitMap
immutable relation reachesInWaitGraph : historySeq → lockMap → waitMap → txn → key → txn → txn → Bool
immutable relation reachesInSerializationGraph : historySeq → txn → txn → Bool

individual history : historySeq
individual locks : lockMap
individual waits : waitMap
relation inConflict : txn → Bool
relation outConflict : txn → Bool
relation holdingSIREADlocks : txn → key → Bool

#gen_state
prove_on_instantiation { historySeq := List event, txnSet := Finset txn, txnPath := List txn }

assumption [begin_fields] ∀ t : txn, eventKind (beginEvent t) = ebegin ∧ eventTxn (beginEvent t) = t
assumption [commit_fields] ∀ t : txn, eventKind (commitEvent t) = ecommit ∧ eventTxn (commitEvent t) = t
assumption [abort_fields] ∀ (t : txn) (r : AbortReason),
  eventKind (abortEvent t r) = eabort ∧ eventTxn (abortEvent t r) = t ∧ eventReason (abortEvent t r) = r
assumption [read_fields] ∀ (t : txn) (k : key) (v : txn),
  eventKind (readEvent t k v) = eread ∧ eventTxn (readEvent t k v) = t ∧
    eventKey (readEvent t k v) = k ∧ eventVersion (readEvent t k v) = v
assumption [write_fields] ∀ (t : txn) (k : key),
  eventKind (writeEvent t k) = ewrite ∧ eventTxn (writeEvent t k) = t ∧ eventKey (writeEvent t k) = k
assumption [event_rebuild] ∀ e : event,
  (eventKind e = ebegin → e = beginEvent (eventTxn e)) ∧
  (eventKind e = ecommit → e = commitEvent (eventTxn e)) ∧
  (eventKind e = eabort → e = abortEvent (eventTxn e) (eventReason e)) ∧
  (eventKind e = eread → e = readEvent (eventTxn e) (eventKey e) (eventVersion e)) ∧
  (eventKind e = ewrite → e = writeEvent (eventTxn e) (eventKey e))

assumption [seq_length_nonneg] ∀ (s : historySeq), 0 ≤ TSeq.len s
assumption [seq_empty_length] TSeq.len (TSeq.empty : historySeq) = 0
assumption [seq_extensional] ∀ (s t : historySeq), TSeq.len s = TSeq.len t →
  (∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i) → s = t
assumption [seq_append_length] ∀ (s : historySeq) x, TSeq.len (TSeq.append s x) = TSeq.len s + 1
assumption [seq_append_before] ∀ (s : historySeq) x (i : Int), 1 ≤ i → i ≤ TSeq.len s →
  TSeq.nth (TSeq.append s x) i = TSeq.nth s i
assumption [seq_append_last] ∀ (s : historySeq) x, TSeq.nth (TSeq.append s x) (TSeq.len s + 1) = x
assumption [seq_concat_length] ∀ (s t : historySeq), TSeq.len (TSeq.concat s t) = TSeq.len s + TSeq.len t
assumption [seq_concat_left] ∀ (s t : historySeq) (i : Int), 1 ≤ i → i ≤ TSeq.len s →
  TSeq.nth (TSeq.concat s t) i = TSeq.nth s i
assumption [seq_concat_right] ∀ (s t : historySeq) (i : Int), TSeq.len s < i → i ≤ TSeq.len s + TSeq.len t →
  TSeq.nth (TSeq.concat s t) i = TSeq.nth t (i - TSeq.len s)
-- SubSeq preserves integer bounds, including lo < 1; out-of-domain reads
-- use TSeq.nth's unspecified interpretation instead of clipping/truncation.
assumption [subseq_length] ∀ (s : historySeq) (lo hi : Int),
  TSeq.len (TSeq.subSeq s lo hi) = (if hi < lo then (0 : Int) else hi - lo + 1)
assumption [subseq_entry] ∀ (s : historySeq) (lo hi k : Int), 1 ≤ k → k ≤ hi - lo + 1 →
  1 ≤ lo + k - 1 → lo + k - 1 ≤ TSeq.len s →
  TSeq.nth (TSeq.subSeq s lo hi) k = TSeq.nth s (lo + k - 1)
assumption [subseq_entry_total] ∀ (s : historySeq) (lo hi k : Int), 1 ≤ k → k ≤ hi - lo + 1 →
  TSeq.nth (TSeq.subSeq s lo hi) k = TSeq.nth s (lo + k - 1)
-- CHOOSE ranges over a finite function's domain and returns one fixed
-- result for each sequence and event. No-match indices share one result.
assumption [choose_index] ∀ s e, (∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len s ∧ TSeq.nth s i = e) →
  1 ≤ chooseIndex s e ∧ chooseIndex s e ≤ TSeq.len s ∧ TSeq.nth s (chooseIndex s e) = e
assumption [choose_index_ext] ∀ s t e f,
  (∀ i : Int, (1 ≤ i ∧ i ≤ TSeq.len s ∧ TSeq.nth s i = e) ↔
    (1 ≤ i ∧ i ≤ TSeq.len t ∧ TSeq.nth t i = f)) → chooseIndex s e = chooseIndex t f

assumption [contains_event] ∀ h e, containsEvent h e ↔
  ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len h ∧ TSeq.nth h i = e

theory ghost function indexOf (h : historySeq) (e : event) : Int :=
  if containsEvent h e then chooseIndex h e else (-1 : Int)

theory ghost function startTime (h : historySeq) (t : txn) : Int :=
  chooseIndex h (beginEvent t)

assumption [active_or_finalized] ∀ h t, activeOrFinalized h t ↔
  ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len h ∧ eventTxn (TSeq.nth h i) = t

theory ghost relation committed (h : historySeq) (t : txn) :=
  containsEvent h (commitEvent t)

assumption [aborted_exact] ∀ h t, aborted h t ↔
  ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len h ∧ eventKind (TSeq.nth h i) = eabort ∧ eventTxn (TSeq.nth h i) = t

theory ghost relation finalized (h : historySeq) (t : txn) :=
  committed h t ∨ aborted h t

theory ghost relation active (h : historySeq) (t : txn) :=
  activeOrFinalized h t ∧ ¬ finalized h t

assumption [read_keys] ∀ h t k, readKeys h t k ↔
  ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len h ∧
    eventKind (TSeq.nth h i) = eread ∧ eventTxn (TSeq.nth h i) = t ∧ eventKey (TSeq.nth h i) = k

theory ghost relation writeKeys (h : historySeq) (t : txn) (k : key) :=
  containsEvent h (writeEvent t k)

theory ghost relation historyKeeps (h : historySeq) (mode : HistoryFilter) (k : key) (e : event) :=
  (mode = byCommit ∧ committed h (eventTxn e)) ∨
  (mode = byWrite ∧ eventKind e = ewrite ∧ eventKey e = k) ∨
  (mode = byCommittedWrite ∧ eventKind e = ewrite ∧ eventKey e = k ∧ committed h (eventTxn e))

assumption [history_rank_zero] ∀ h m k, historyRank h m k 0 = 0
assumption [history_rank_keep] ∀ h m k (i : Int), 1 ≤ i → i ≤ TSeq.len h →
  historyKeeps h m k (TSeq.nth h i) → historyRank h m k i = historyRank h m k (i - 1) + 1
assumption [history_rank_skip] ∀ h m k (i : Int), 1 ≤ i → i ≤ TSeq.len h →
  ¬ historyKeeps h m k (TSeq.nth h i) → historyRank h m k i = historyRank h m k (i - 1)
assumption [history_select_length] ∀ h m k, TSeq.len (selectHistory h m k) = historyRank h m k (TSeq.len h)
assumption [history_select_entry] ∀ h m k (i : Int), 1 ≤ i → i ≤ TSeq.len h → historyKeeps h m k (TSeq.nth h i) →
  TSeq.nth (selectHistory h m k) (historyRank h m k i) = TSeq.nth h i

assumption [txn_set_ext] ∀ s t : txnSet, (∀ x : txn, FinSet.mem x s ↔ FinSet.mem x t) → s = t
assumption [erase_txn] ∀ (s : txnSet) (x y : txn), FinSet.mem y (FinSet.remove x s) ↔ FinSet.mem y s ∧ y ≠ x
assumption [choose_txn] ∀ s : txnSet, (∃ x : txn, FinSet.mem x s) → FinSet.mem (chooseTxn s) s
assumption [choose_txn_empty] ∀ s : txnSet, (¬ ∃ x : txn, FinSet.mem x s) → chooseTxn s = noTxnChoice
assumption [active_owners] ∀ (h : historySeq) (l : lockMap) (k : key) (t : txn),
  FinSet.mem t (activeOwners h l k) ↔ active h t ∧ locksHold l t k
assumption [abort_losers] ∀ (l : lockMap) (w : waitMap) (t b : txn),
  FinSet.mem b (abortLosers l w t) ↔ hasWait w b ∧ locksHold l t (waitKey w b)

-- The recursive definition applies to any finite set of losers.
theory ghost relation FiniteTxnSet (s : txnSet) :=
  ∃ p : txnPath, ∀ t : txn,
    FinSet.mem t s ↔ ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len p ∧ TSeq.nth p i = t

assumption [abort_seq_empty] ∀ s, (∀ t : txn, ¬ FinSet.mem t s) → TSeq.len (abortSeq s) = 0
assumption [abort_seq_step] ∀ s, FiniteTxnSet s → (∃ t : txn, FinSet.mem t s) →
  abortSeq s = TSeq.concat
    (TSeq.append (TSeq.empty : historySeq) (abortEvent (chooseTxn s) AbortReason.firstCommitterWins))
    (abortSeq (FinSet.remove (chooseTxn s) s))
assumption [abort_seq_members] ∀ s t, FiniteTxnSet s →
  (containsEvent (abortSeq s) (abortEvent t AbortReason.firstCommitterWins) ↔ FinSet.mem t s)
assumption [abort_seq_entries] ∀ s (i : Int), FiniteTxnSet s → 1 ≤ i → i ≤ TSeq.len (abortSeq s) →
  ∃ t, FinSet.mem t s ∧ TSeq.nth (abortSeq s) i = abortEvent t AbortReason.firstCommitterWins
assumption [abort_seq_nodup] ∀ s (i j : Int), FiniteTxnSet s → 1 ≤ i → i ≤ TSeq.len (abortSeq s) →
  1 ≤ j → j ≤ TSeq.len (abortSeq s) → TSeq.nth (abortSeq s) i = TSeq.nth (abortSeq s) j → i = j

assumption [locks_ext] ∀ l m : lockMap, (∀ (t : txn) (k : key), locksHold l t k ↔ locksHold m t k) → l = m
assumption [locks_empty] ∀ (t : txn) (k : key), ¬ locksHold locksEmpty t k
assumption [grant_lock] ∀ (l : lockMap) (t u : txn) (k j : key),
  locksHold (grantLock l t k) u j ↔ locksHold l u j ∨ (u = t ∧ j = k)
assumption [release_locks] ∀ (l : lockMap) (t u : txn) (k : key),
  locksHold (releaseLocks l t) u k ↔ locksHold l u k ∧ u ≠ t
assumption [release_commit_locks] ∀ (l : lockMap) (t u : txn) (k : key) (s : txnSet),
  locksHold (releaseCommitLocks l t s) u k ↔ locksHold l u k ∧ u ≠ t ∧ ¬ FinSet.mem u s

assumption [waits_ext] ∀ w v : waitMap, (∀ t : txn, hasWait w t ↔ hasWait v t) →
  (∀ t : txn, hasWait w t → waitKey w t = waitKey v t) → w = v
assumption [waits_empty] ∀ t : txn, ¬ hasWait waitsEmpty t
assumption [wait_set_domain] ∀ (w : waitMap) (t u : txn) (k : key),
  hasWait (setWait w t k) u ↔ u = t ∨ hasWait w u
assumption [wait_set_here] ∀ (w : waitMap) (t : txn) (k : key), waitKey (setWait w t k) t = k
assumption [wait_set_other] ∀ (w : waitMap) (t u : txn) (k : key),
  u ≠ t → hasWait w u → waitKey (setWait w t k) u = waitKey w u
assumption [wait_clear_domain] ∀ (w : waitMap) (t u : txn), hasWait (clearWait w t) u ↔ hasWait w u ∧ u ≠ t
assumption [wait_clear_data] ∀ (w : waitMap) (t u : txn),
  hasWait w u → u ≠ t → waitKey (clearWait w t) u = waitKey w u
assumption [wait_clear_losers_domain] ∀ (w : waitMap) (s : txnSet) (t : txn),
  hasWait (clearLoserWaits w s) t ↔ hasWait w t ∧ ¬ FinSet.mem t s
assumption [wait_clear_losers_data] ∀ (w : waitMap) (s : txnSet) (t : txn),
  hasWait w t → ¬ FinSet.mem t s → waitKey (clearLoserWaits w s) t = waitKey w t

-- A nontrivial finite path is exactly a witness of transitive closure.
-- Appending any transaction supplies every finite path, including cycles.
assumption [path_length_nonneg] ∀ p : txnPath, 0 ≤ TSeq.len p
assumption [path_empty] TSeq.len (TSeq.empty : txnPath) = 0
assumption [path_append_length] ∀ (p : txnPath) (t : txn), TSeq.len (TSeq.append p t) = TSeq.len p + 1
assumption [path_append_before] ∀ (p : txnPath) (t : txn) (i : Int),
  1 ≤ i → i ≤ TSeq.len p → TSeq.nth (TSeq.append p t) i = TSeq.nth p i
assumption [path_append_last] ∀ (p : txnPath) (t : txn), TSeq.nth (TSeq.append p t) (TSeq.len p + 1) = t

ghost relation holdingXLocks (t : txn) (k : key) := locksHold locks t k

ghost relation startedAndCanDoPublicOperation (t : txn) :=
  active history t ∧ ¬ hasWait waits t

ghost relation writersCommittedToKeySinceTxnBegan (t : txn) (k : key) (w : txn) :=
  let since := TSeq.subSeq history (startTime history t) (TSeq.len history)
  committed since w ∧ writeKeys history w k

ghost relation VersionReadIs (t : txn) (k : key) (v : txn) :=
  (holdingXLocks t k ∧ v = t) ∨
  (¬ holdingXLocks t k ∧
    let before := TSeq.subSeq history 1 (startTime history t)
    let writes := selectHistory before byCommittedWrite k
    0 < TSeq.len writes ∧ eventTxn (TSeq.nth writes (TSeq.len writes)) = v)

ghost relation versionIdsOfKeyNewerThan (k : key) (ver x : txn) :=
  let writes := selectHistory history byWrite k
  let idx := chooseIndex writes (writeEvent ver k)
  let newer := TSeq.subSeq writes (idx + 1) (TSeq.len writes)
  activeOrFinalized newer x

ghost relation concurrentSIREADlockOwner (h : historySeq) (t : txn) (k : key) (o : txn) :=
  o ≠ t ∧ holdingSIREADlocks o k ∧
    (¬ committed h o ∨ indexOf h (commitEvent o) > indexOf h (beginEvent t))

-- Each blocked transaction has one fixed active owner chosen from its
-- complete candidate set. Retain this even in states with two lock owners.
theory ghost relation waitForEdge (h : historySeq) (l : lockMap) (w : waitMap)
    (t : txn) (k : key) (a b : txn) :=
  active h a ∧
    (if a = t then
      FinSet.mem b (activeOwners h l k) ∧ b = chooseTxn (activeOwners h l k)
    else
      hasWait w a ∧
      FinSet.mem b (activeOwners h l (waitKey w a)) ∧
        b = chooseTxn (activeOwners h l (waitKey w a)))

assumption [wait_graph_reachability] ∀ h l w t k a b,
  reachesInWaitGraph h l w t k a b ↔ hasPath (π := txnPath) (fun x y => waitForEdge h l w t k x y) a b

ghost relation waitReaches (t : txn) (k : key) (a b : txn) :=
  reachesInWaitGraph history locks waits t k a b

ghost relation wouldDeadlock (t : txn) (k : key) := waitReaches t k t t

ghost relation onWaitCycle (t : txn) (k : key) (x : txn) :=
  waitReaches t k t x ∧ waitReaches t k x t

theory ghost relation cahillMVSG (h : historySeq) (t1 t2 : txn) :=
  committed h t1 ∧ committed h t2 ∧ t1 ≠ t2 ∧
    ∃ x : key,
      let ch := selectHistory h byCommit x
      let iT1w := indexOf ch (writeEvent t1 x)
      let iT2w := indexOf ch (writeEvent t2 x)
      (iT1w ≠ -1 ∧ iT2w ≠ -1 ∧ iT1w < iT2w) ∨
      (let iT1c := indexOf ch (commitEvent t1)
       let iT2b := indexOf ch (beginEvent t2)
       iT1w ≠ -1 ∧ readKeys ch t2 x ∧ iT1c < iT2b) ∨
      (let iT1b := indexOf ch (beginEvent t1)
       let iT2c := indexOf ch (commitEvent t2)
       readKeys h t1 x ∧ iT2w ≠ -1 ∧ iT1b < iT2c)

assumption [serialization_graph_reachability] ∀ h a b,
  reachesInSerializationGraph h a b ↔ hasPath (π := txnPath) (fun x y => cahillMVSG h x y) a b

theory ghost relation cahillSerializable (h : historySeq) :=
  ∀ t : txn, ¬ reachesInSerializationGraph h t t

attribute [local smtSimp] hasPath cahillMVSG id_eq instIsSubReaderOfRefl.readFrom_id
attribute [local nextSimp, local smtSimp] indexOf startTime
attribute [ghostRelSimp] committed active finalized
  holdingXLocks waitForEdge waitReaches historyKeeps FiniteTxnSet

after_init {
  history := (TSeq.empty : historySeq)
  locks := locksEmpty
  waits := waitsEmpty
  inConflict T := false
  outConflict T := false
  holdingSIREADlocks T K := false
}

-- `internalAbort(txn, reason)`
procedure internalAbort (t : txn) (r : AbortReason) {
  history := TSeq.append history (abortEvent t r)
  locks := releaseLocks locks t
  waits := clearWait waits t
  inConflict t := false
  outConflict t := false
  holdingSIREADlocks t K := false
}

-- `snapshotIsolationWriteAction(txn, key)` (the other variables are set by
-- the callers).
procedure snapshotIsolationWriteAction (t : txn) (k : key) {
  history := TSeq.append history (writeEvent t k)
  locks := grantLock locks t k
  waits := clearWait waits t
}

-- `HelperWriteCanAcquireXLock(txn, key)`. `owners` is evaluated in the
-- pre-state, before `snapshotIsolationWriteAction` appends to `history`.
procedure helperWriteCanAcquireXLock (t : txn) (k : key) {
  let oldHistory := history
  let hasOwner : Bool :| hasOwner = true ↔ (∃ o : txn, concurrentSIREADlockOwner oldHistory t k o)
  if hasOwner then
    let mustAbort : Bool :| mustAbort = true ↔
      (∃ o : txn, concurrentSIREADlockOwner oldHistory t k o ∧ (committed history o ∨ inConflict o))
    if mustAbort then
      internalAbort t AbortReason.writeSSI
    else
      snapshotIsolationWriteAction t k
      outConflict T := if concurrentSIREADlockOwner oldHistory t k T then true else outConflict T
      inConflict t := true
  else
    snapshotIsolationWriteAction t k
}

-- `HelperWriteConflictsWithXLock(txn, key)`. The cycle test and the choice
-- of `to_abort` are evaluated in the pre-state.
procedure helperWriteConflictsWithXLock (t : txn) (k : key) {
  let hasCycle : Bool :| hasCycle = true ↔ wouldDeadlock t k
  if hasCycle then
    let toAbort :| onWaitCycle t k toAbort
    history := TSeq.append history (abortEvent toAbort AbortReason.deadlockPrevention)
    if toAbort = t then
      locks := releaseLocks locks t
    else
      locks := releaseLocks locks toAbort
      waits := setWait waits t k
      waits := clearWait waits toAbort
    inConflict toAbort := false
    outConflict toAbort := false
    holdingSIREADlocks toAbort K := false
  else
    waits := setWait waits t k
}

-- `Begin(txn)`
action Begin (t : txn) {
  require ¬ activeOrFinalized history t
  history := TSeq.append history (beginEvent t)
}

-- `Commit(txn)`: AbortOpSeq has a fixed recursive CHOOSE interpretation.
action Commit (t : txn) {
  require startedAndCanDoPublicOperation t
  if inConflict t ∧ outConflict t then
    internalAbort t AbortReason.commitSSI
  else
    let losers := abortLosers locks waits t
    let aborts := abortSeq losers
    locks := releaseCommitLocks locks t losers
    waits := clearLoserWaits waits losers
    inConflict T := if FinSet.mem T losers then false else inConflict T
    outConflict T := if FinSet.mem T losers then false else outConflict T
    holdingSIREADlocks T K := if FinSet.mem T losers then false else holdingSIREADlocks T K
    history := TSeq.concat (TSeq.append history (commitEvent t)) aborts
}

-- `ChooseToAbort(txn)`
action ChooseToAbort (t : txn) {
  require startedAndCanDoPublicOperation t
  internalAbort t AbortReason.voluntary
}

-- `Read(txn, key)`. `readVerSet` has at most one element; `ver` is
-- `CHOOSE ver \in readVerSet : TRUE`.
action Read (t : txn) (k : key) {
  require startedAndCanDoPublicOperation t
  require ¬ readKeys history t k
  let ver : txn :| VersionReadIs t k ver
  let mustAbort : Bool :| mustAbort = true ↔
    (∃ x : txn, versionIdsOfKeyNewerThan k ver x ∧ committed history x ∧ outConflict x)
  if mustAbort then
    internalAbort t AbortReason.readSSI
  else
    holdingSIREADlocks t k := true
    inConflict T := if versionIdsOfKeyNewerThan k ver T ∨ (T ≠ t ∧ holdingXLocks T k) then true else inConflict T
    let conflictsOut : Bool :| conflictsOut = true ↔
      ((∃ x : txn, versionIdsOfKeyNewerThan k ver x) ∨ (∃ o : txn, o ≠ t ∧ holdingXLocks o k))
    if conflictsOut then
      outConflict t := true
    history := TSeq.append history (readEvent t k ver)
}

-- `StartWriteMayBlock(txn, key)`
action StartWriteMayBlock (t : txn) (k : key) {
  require startedAndCanDoPublicOperation t
  require ¬ holdingXLocks t k
  let terminatedWriter : Bool :| terminatedWriter = true ↔
    (∃ w : txn, writersCommittedToKeySinceTxnBegan t k w)
  if terminatedWriter then
    locks := releaseLocks locks t
    inConflict t := false
    outConflict t := false
    holdingSIREADlocks t K := false
    history := TSeq.append history (abortEvent t AbortReason.firstCommitterWins)
  else
    let hasLock : Bool :| hasLock = true ↔ (∃ o : txn, holdingXLocks o k)
    if hasLock then
      helperWriteConflictsWithXLock t k
    else
      helperWriteCanAcquireXLock t k
}

-- `FinishBlockedWrite(txn)`; `key == waitingForXLock[txn]`.
action FinishBlockedWrite (t : txn) {
  require hasWait waits t
  let k := waitKey waits t
  require ¬ ∃ o, holdingXLocks o k
  helperWriteCanAcquireXLock t k
}

-- Preserve the explicit terminal stutter; WF is outside this safety port.

action LegitimateTermination {
  require ∀ t, finalized history t
}
termination false

-- `CahillSerializableCorrect == Spec => []CahillSerializable(history)`
safety [CahillSerializable]
  cahillSerializable history

-- lemma module CsSeq
section
theorem cs_listNth_exists_iff {α : Type} [Inhabited α] (l : List α) (P : α → Prop) :
    (∃ i : ℤ, 1 ≤ i ∧ i ≤ (l.length : ℤ) ∧ P (TLA.listNth l i)) ↔ ∃ e ∈ l, P e := by
  constructor
  · rintro ⟨i, h1, h2, hP⟩
    refine ⟨TLA.listNth l i, ?_, hP⟩
    rw [TLA.listNth_of_pos l h1]
    have hlt : (i - 1).toNat < l.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  · rintro ⟨e, he, hP⟩
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem he
    refine ⟨(n : ℤ) + 1, by omega, by omega, ?_⟩
    rw [TLA.listNth_of_pos l (by omega)]
    have : ((n : ℤ) + 1 - 1).toNat = n := by omega
    rw [this]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]
    exact hP

theorem cs_listNth_eq_getElem {α : Type} [Inhabited α] (l : List α) (n : Nat) (hn : n < l.length) :
    TLA.listNth l ((n : ℤ) + 1) = l[n] := by
  rw [TLA.listNth_of_pos l (by omega)]
  have : ((n : ℤ) + 1 - 1).toNat = n := by omega
  rw [this]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]

theorem cs_listNth_mem {α : Type} [Inhabited α] (l : List α) (i : ℤ) (h1 : 1 ≤ i)
    (h2 : i ≤ (l.length : ℤ)) : TLA.listNth l i ∈ l :=
  (cs_listNth_exists_iff l (fun e => e = TLA.listNth l i)).1 ⟨i, h1, h2, rfl⟩ |>.elim
    (fun _ ⟨he, hx⟩ => hx ▸ he)

theorem cs_listNth_append_left {α : Type} [Inhabited α] (l m : List α) (i : ℤ) (h1 : 1 ≤ i)
    (h2 : i ≤ (l.length : ℤ)) : TLA.listNth (l ++ m) i = TLA.listNth l i := by
  rw [TLA.listNth_of_pos _ h1, TLA.listNth_of_pos _ h1]
  have hlt : (i - 1).toNat < l.length := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

theorem cs_listNth_append_right {α : Type} [Inhabited α] (l m : List α) (i : ℤ)
    (h1 : (l.length : ℤ) < i) : TLA.listNth (l ++ m) i = TLA.listNth m (i - l.length) := by
  rw [TLA.listNth_of_pos _ (by omega), TLA.listNth_of_pos _ (by omega)]
  have hle : l.length ≤ (i - 1).toNat := by omega
  have : (i - ↑l.length - 1).toNat = (i - 1).toNat - l.length := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hle, this]

theorem cs_listNth_append_last {α : Type} [Inhabited α] (l : List α) (x : α) :
    TLA.listNth (l ++ [x]) ((l.length : ℤ) + 1) = x := by
  rw [cs_listNth_append_right l [x] _ (by omega)]
  have : (l.length : ℤ) + 1 - l.length = ((0 : Nat) : ℤ) + 1 := by omega
  rw [this, cs_listNth_eq_getElem [x] 0 (by simp)]
  rfl

theorem cs_inj_iff_nodup {α : Type} [Inhabited α] (l : List α) :
    (∀ i : ℤ, 1 ≤ i → i ≤ (l.length : ℤ) → ∀ j : ℤ, 1 ≤ j → j ≤ (l.length : ℤ) →
      TLA.listNth l i = TLA.listNth l j → i = j) ↔ l.Nodup := by
  rw [List.nodup_iff_injective_get]
  constructor
  · intro h a b hab
    have ha := cs_listNth_eq_getElem l a.1 a.2
    have hb := cs_listNth_eq_getElem l b.1 b.2
    have := h ((a.1 : ℤ) + 1) (by omega) (by have := a.2; omega) ((b.1 : ℤ) + 1) (by omega)
      (by have := b.2; omega) (by rw [ha, hb]; simpa using hab)
    exact Fin.ext (by omega)
  · intro h i hi1 hi2 j hj1 hj2 hij
    have ha := cs_listNth_eq_getElem l (i - 1).toNat (by omega)
    have hb := cs_listNth_eq_getElem l (j - 1).toNat (by omega)
    have ei : ((i - 1).toNat : ℤ) + 1 = i := by omega
    have ej : ((j - 1).toNat : ℤ) + 1 = j := by omega
    rw [ei] at ha; rw [ej] at hb
    have := @h ⟨(i - 1).toNat, by omega⟩ ⟨(j - 1).toNat, by omega⟩ (by
      show l[(i - 1).toNat] = l[(j - 1).toNat]
      rw [← ha, ← hb, hij])
    simp only [Fin.mk.injEq] at this
    omega

/-- Index of an element of a duplicate-free list. -/
theorem cs_listNth_idxOf {α : Type} [Inhabited α] [DecidableEq α] (l : List α) (e : α) (he : e ∈ l) :
    TLA.listNth l ((l.idxOf e : ℤ) + 1) = e := by
  rw [cs_listNth_eq_getElem l _ (List.idxOf_lt_length_iff.2 he)]
  exact List.getElem_idxOf (List.idxOf_lt_length_iff.2 he)

theorem cs_ci_spec {α : Type} [Inhabited α] (ci : List α → α → ℤ)
    (hci : ∀ (s : List α) (e : α) (x : ℤ), 1 ≤ x → x ≤ (s.length : ℤ) → TLA.listNth s x = e →
      1 ≤ ci s e ∧ ci s e ≤ (s.length : ℤ) ∧ TLA.listNth s (ci s e) = e)
    (l : List α) (e : α) (he : e ∈ l) :
    1 ≤ ci l e ∧ ci l e ≤ (l.length : ℤ) ∧ TLA.listNth l (ci l e) = e := by
  obtain ⟨x, hx1, hx2, hx⟩ := (cs_listNth_exists_iff l (· = e)).2 ⟨e, he, rfl⟩
  exact hci l e x hx1 hx2 hx

theorem cs_ci_unique {α : Type} [Inhabited α] (ci : List α → α → ℤ)
    (hci : ∀ (s : List α) (e : α) (x : ℤ), 1 ≤ x → x ≤ (s.length : ℤ) → TLA.listNth s x = e →
      1 ≤ ci s e ∧ ci s e ≤ (s.length : ℤ) ∧ TLA.listNth s (ci s e) = e)
    (l : List α) (hn : l.Nodup) (i : ℤ) (h1 : 1 ≤ i) (h2 : i ≤ (l.length : ℤ)) (e : α)
    (he : TLA.listNth l i = e) : ci l e = i := by
  obtain ⟨a1, a2, a3⟩ := hci l e i h1 h2 he
  exact (cs_inj_iff_nodup l).2 hn _ a1 a2 _ h1 h2 (a3.trans he.symm)

theorem cs_ci_idxOf {α : Type} [Inhabited α] [DecidableEq α] (ci : List α → α → ℤ)
    (hci : ∀ (s : List α) (e : α) (x : ℤ), 1 ≤ x → x ≤ (s.length : ℤ) → TLA.listNth s x = e →
      1 ≤ ci s e ∧ ci s e ≤ (s.length : ℤ) ∧ TLA.listNth s (ci s e) = e)
    (l : List α) (hn : l.Nodup) (e : α) (he : e ∈ l) : ci l e = (l.idxOf e : ℤ) + 1 := by
  have hlt := List.idxOf_lt_length_iff.2 he
  exact cs_ci_unique ci hci l hn _ (by omega) (by omega) e (cs_listNth_idxOf l e he)

theorem cs_ci_append_of_not_mem {α : Type} [Inhabited α] (ci : List α → α → ℤ)
    (hext : ∀ (s t : List α) (e f : α), (∀ (i : ℤ), 1 ≤ i →
      (i ≤ (s.length : ℤ) ∧ TLA.listNth s i = e ↔ i ≤ (t.length : ℤ) ∧ TLA.listNth t i = f)) →
      ci s e = ci t f)
    (h s : List α) (e : α) (he : e ∉ s) : ci (h ++ s) e = ci h e := by
  apply hext
  intro i hi
  by_cases hle : i ≤ (h.length : ℤ)
  · rw [cs_listNth_append_left h s i hi hle]
    simp only [List.length_append, Nat.cast_add]
    constructor
    · rintro ⟨-, hx⟩; exact ⟨hle, hx⟩
    · rintro ⟨-, hx⟩; exact ⟨by omega, hx⟩
  · rw [cs_listNth_append_right h s i (by omega)]
    simp only [List.length_append, Nat.cast_add]
    constructor
    · rintro ⟨h2, hx⟩
      exact absurd (hx ▸ cs_listNth_mem s (i - h.length) (by omega) (by omega)) he
    · rintro ⟨h2, -⟩; omega

theorem cs_ci_append_new {α : Type} [Inhabited α] (ci : List α → α → ℤ)
    (hci : ∀ (s : List α) (e : α) (x : ℤ), 1 ≤ x → x ≤ (s.length : ℤ) → TLA.listNth s x = e →
      1 ≤ ci s e ∧ ci s e ≤ (s.length : ℤ) ∧ TLA.listNth s (ci s e) = e)
    (h s : List α) (x : α) (hx : x ∉ h) (hs : x ∉ s) : ci (h ++ x :: s) x = (h.length : ℤ) + 1 := by
  have hpos : TLA.listNth (h ++ x :: s) ((h.length : ℤ) + 1) = x := by
    rw [cs_listNth_append_right h _ _ (by omega)]
    have : (h.length : ℤ) + 1 - h.length = ((0 : Nat) : ℤ) + 1 := by omega
    rw [this, cs_listNth_eq_getElem (x :: s) 0 (by simp)]
    rfl
  obtain ⟨a1, a2, a3⟩ := hci (h ++ x :: s) x ((h.length : ℤ) + 1) (by omega) (by simp) hpos
  simp only [List.length_append, List.length_cons, Nat.cast_add] at a2
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [cs_listNth_append_left h _ _ a1 (by omega)] at a3
    exact hx (a3 ▸ cs_listNth_mem h _ a1 (by omega))
  · rw [cs_listNth_append_right h _ _ (by omega)] at a3
    have hge : (2 : ℤ) ≤ ci (h ++ x :: s) x - h.length := by omega
    rw [TLA.listNth_of_pos _ (by omega)] at a3
    have hk : (ci (h ++ x :: s) x - ↑h.length - 1).toNat = (ci (h ++ x :: s) x - ↑h.length - 2).toNat + 1 := by omega
    rw [hk] at a3
    simp only [List.getD_cons_succ] at a3
    have hlt' : (ci (h ++ x :: s) x - ↑h.length - 2).toNat < s.length := by
      simp at a2; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some] at a3
    exact hs (a3 ▸ List.getElem_mem hlt')

theorem cs_contains_iff {α : Type} [Inhabited α] (c : List α → α → Bool)
    (hc : ∀ (h : List α) (e : α), c h e = true ↔ ∃ i, 1 ≤ i ∧ i ≤ (h.length : ℤ) ∧ TLA.listNth h i = e)
    (h : List α) (e : α) : c h e = true ↔ e ∈ h := by
  rw [hc, cs_listNth_exists_iff h (· = e)]; simp

theorem cs_aof_iff {α β : Type} [Inhabited α] (a : List α → β → Bool) (X : α → β)
    (ha : ∀ (h : List α) (t : β), a h t = true ↔ ∃ i, 1 ≤ i ∧ i ≤ (h.length : ℤ) ∧ X (TLA.listNth h i) = t)
    (h : List α) (t : β) : a h t = true ↔ ∃ e ∈ h, X e = t := by
  rw [ha, cs_listNth_exists_iff h (fun e => X e = t)]

theorem cs_aborted_iff {α β κ : Type} [Inhabited α] (a : List α → β → Bool) (K : α → κ) (k0 : κ)
    (X : α → β)
    (ha : ∀ (h : List α) (t : β), a h t = true ↔
      ∃ i, 1 ≤ i ∧ i ≤ (h.length : ℤ) ∧ K (TLA.listNth h i) = k0 ∧ X (TLA.listNth h i) = t)
    (h : List α) (t : β) : a h t = true ↔ ∃ e ∈ h, K e = k0 ∧ X e = t := by
  rw [ha, cs_listNth_exists_iff h (fun e => K e = k0 ∧ X e = t)]

theorem cs_readKeys_iff {α β κ γ : Type} [Inhabited α] (r : List α → β → γ → Bool) (K : α → κ)
    (k0 : κ) (X : α → β) (Y : α → γ)
    (hr : ∀ (h : List α) (t : β) (k : γ), r h t k = true ↔
      ∃ i, 1 ≤ i ∧ i ≤ (h.length : ℤ) ∧ K (TLA.listNth h i) = k0 ∧ X (TLA.listNth h i) = t ∧
        Y (TLA.listNth h i) = k)
    (h : List α) (t : β) (k : γ) : r h t k = true ↔ ∃ e ∈ h, K e = k0 ∧ X e = t ∧ Y e = k := by
  rw [hr, cs_listNth_exists_iff h (fun e => K e = k0 ∧ X e = t ∧ Y e = k)]

/-- Begin-first form over an appended suffix. -/
theorem cs_bf_append {α : Type} [Inhabited α] (B : α → α) (h s : List α)
    (hbf : ∀ i : ℤ, 1 ≤ i → i ≤ (h.length : ℤ) →
      ∃ j : ℤ, 1 ≤ j ∧ j ≤ i ∧ TLA.listNth h j = B (TLA.listNth h i))
    (hs : ∀ e ∈ s, B e ∈ h ∨ B e = e) :
    ∀ i : ℤ, 1 ≤ i → i ≤ ((h ++ s).length : ℤ) →
      ∃ j : ℤ, 1 ≤ j ∧ j ≤ i ∧ TLA.listNth (h ++ s) j = B (TLA.listNth (h ++ s) i) := by
  intro i hi1 hi2
  simp only [List.length_append, Nat.cast_add] at hi2
  by_cases hle : i ≤ (h.length : ℤ)
  · obtain ⟨j, hj1, hj2, hj⟩ := hbf i hi1 hle
    refine ⟨j, hj1, hj2, ?_⟩
    rw [cs_listNth_append_left h s j hj1 (by omega), cs_listNth_append_left h s i hi1 hle, hj]
  · rw [cs_listNth_append_right h s i (by omega)]
    have hmem := cs_listNth_mem s (i - h.length) (by omega) (by omega)
    rcases hs _ hmem with hB | hB
    · obtain ⟨j, hj1, hj2, hj⟩ := (cs_listNth_exists_iff h (· = B (TLA.listNth s (i - h.length)))).2
        ⟨_, hB, rfl⟩
      refine ⟨j, hj1, by omega, ?_⟩
      rw [cs_listNth_append_left h s j hj1 hj2, hj]
    · refine ⟨i, hi1, le_refl _, ?_⟩
      rw [cs_listNth_append_right h s i (by omega), hB]

/-- Terminal-last form over an appended suffix. -/
theorem cs_tl_append {α β : Type} [Inhabited α] (T : α → Prop) (X : α → β) (h s : List α)
    (hh : ∀ i : ℤ, 1 ≤ i → i ≤ (h.length : ℤ) → ∀ j : ℤ, 1 ≤ j → j ≤ (h.length : ℤ) →
      T (TLA.listNth h i) → X (TLA.listNth h j) = X (TLA.listNth h i) → j ≤ i)
    (hs : ∀ i : ℤ, 1 ≤ i → i ≤ (s.length : ℤ) → ∀ j : ℤ, 1 ≤ j → j ≤ (s.length : ℤ) →
      T (TLA.listNth s i) → X (TLA.listNth s j) = X (TLA.listNth s i) → j ≤ i)
    (hx : ∀ e ∈ s, ∀ f ∈ h, T f → X f ≠ X e) :
    ∀ i : ℤ, 1 ≤ i → i ≤ ((h ++ s).length : ℤ) → ∀ j : ℤ, 1 ≤ j → j ≤ ((h ++ s).length : ℤ) →
      T (TLA.listNth (h ++ s) i) → X (TLA.listNth (h ++ s) j) = X (TLA.listNth (h ++ s) i) →
      j ≤ i := by
  intro i hi1 hi2 j hj1 hj2 hT hX
  simp only [List.length_append, Nat.cast_add] at hi2 hj2
  by_cases hil : i ≤ (h.length : ℤ)
  · rw [cs_listNth_append_left h s i hi1 hil] at hT hX
    by_cases hjl : j ≤ (h.length : ℤ)
    · rw [cs_listNth_append_left h s j hj1 hjl] at hX
      exact hh i hi1 hil j hj1 hjl hT hX
    · rw [cs_listNth_append_right h s j (by omega)] at hX
      exact absurd hX.symm (hx _ (cs_listNth_mem s _ (by omega) (by omega)) _
        (cs_listNth_mem h i hi1 hil) hT)
  · rw [cs_listNth_append_right h s i (by omega)] at hT hX
    by_cases hjl : j ≤ (h.length : ℤ)
    · omega
    · rw [cs_listNth_append_right h s j (by omega)] at hX
      have := hs (i - h.length) (by omega) (by omega) (j - h.length) (by omega) (by omega) hT hX
      omega

theorem cs_tl_of_nodup_map {α β : Type} [Inhabited α] (T : α → Prop) (X : α → β) (s : List α)
    (hs : (s.map X).Nodup) :
    ∀ i : ℤ, 1 ≤ i → i ≤ (s.length : ℤ) → ∀ j : ℤ, 1 ≤ j → j ≤ (s.length : ℤ) →
      T (TLA.listNth s i) → X (TLA.listNth s j) = X (TLA.listNth s i) → j ≤ i := by
  intro i hi1 hi2 j hj1 hj2 _ hX
  have ha := cs_listNth_eq_getElem s (i - 1).toNat (by omega)
  have hb := cs_listNth_eq_getElem s (j - 1).toNat (by omega)
  have ei : ((i - 1).toNat : ℤ) + 1 = i := by omega
  have ej : ((j - 1).toNat : ℤ) + 1 = j := by omega
  rw [ei] at ha; rw [ej] at hb
  rw [ha, hb] at hX
  have h1 : (s.map X)[(j - 1).toNat]'(by simp; omega) = (s.map X)[(i - 1).toNat]'(by simp; omega) := by
    simp only [List.getElem_map]; exact hX
  have := (List.Nodup.getElem_inj_iff hs).1 h1
  omega
end

-- lemma module CsFrame
section
theorem cs_contains_append_eq {α : Type} [Inhabited α] (c : List α → α → Bool)
    (hc : ∀ (h : List α) (e : α), c h e = true ↔ ∃ i, 1 ≤ i ∧ i ≤ (h.length : ℤ) ∧ TLA.listNth h i = e)
    (h s : List α) (e : α) (he : e ∉ s) : c (h ++ s) e = c h e := by
  apply Bool.eq_iff_iff.2
  rw [cs_contains_iff c hc, cs_contains_iff c hc]
  simp [he]

theorem cs_contains_append_true {α : Type} [Inhabited α] (c : List α → α → Bool)
    (hc : ∀ (h : List α) (e : α), c h e = true ↔ ∃ i, 1 ≤ i ∧ i ≤ (h.length : ℤ) ∧ TLA.listNth h i = e)
    (h s : List α) (e : α) (he : c h e = true) : c (h ++ s) e = true := by
  rw [cs_contains_iff c hc] at he ⊢
  exact List.mem_append_left _ he

theorem cs_contains_append_false {α : Type} [Inhabited α] (c : List α → α → Bool)
    (hc : ∀ (h : List α) (e : α), c h e = true ↔ ∃ i, 1 ≤ i ∧ i ≤ (h.length : ℤ) ∧ TLA.listNth h i = e)
    (h s : List α) (e : α) (he : c (h ++ s) e = false) : c h e = false := by
  cases hh : c h e
  · rfl
  · rw [cs_contains_append_true c hc h s e hh] at he; exact absurd he (by simp)

theorem cs_aborted_append_eq {α β κ : Type} [Inhabited α] (a : List α → β → Bool) (K : α → κ) (k0 : κ)
    (X : α → β)
    (ha : ∀ (h : List α) (t : β), a h t = true ↔
      ∃ i, 1 ≤ i ∧ i ≤ (h.length : ℤ) ∧ K (TLA.listNth h i) = k0 ∧ X (TLA.listNth h i) = t)
    (h s : List α) (t : β) (hs : ∀ x ∈ s, K x = k0 → X x ≠ t) : a (h ++ s) t = a h t := by
  apply Bool.eq_iff_iff.2
  rw [cs_aborted_iff a K k0 X ha, cs_aborted_iff a K k0 X ha]
  constructor
  · rintro ⟨e, he, h1, h2⟩
    rcases List.mem_append.1 he with he | he
    · exact ⟨e, he, h1, h2⟩
    · exact absurd h2 (hs e he h1)
  · rintro ⟨e, he, h1, h2⟩
    exact ⟨e, List.mem_append_left _ he, h1, h2⟩

theorem cs_aborted_append_true {α β κ : Type} [Inhabited α] (a : List α → β → Bool) (K : α → κ) (k0 : κ)
    (X : α → β)
    (ha : ∀ (h : List α) (t : β), a h t = true ↔
      ∃ i, 1 ≤ i ∧ i ≤ (h.length : ℤ) ∧ K (TLA.listNth h i) = k0 ∧ X (TLA.listNth h i) = t)
    (h s : List α) (t : β) (hh : a h t = true) : a (h ++ s) t = true := by
  rw [cs_aborted_iff a K k0 X ha] at hh ⊢
  obtain ⟨e, he, h1, h2⟩ := hh
  exact ⟨e, List.mem_append_left _ he, h1, h2⟩

theorem cs_aborted_append_false {α β κ : Type} [Inhabited α] (a : List α → β → Bool) (K : α → κ) (k0 : κ)
    (X : α → β)
    (ha : ∀ (h : List α) (t : β), a h t = true ↔
      ∃ i, 1 ≤ i ∧ i ≤ (h.length : ℤ) ∧ K (TLA.listNth h i) = k0 ∧ X (TLA.listNth h i) = t)
    (h s : List α) (t : β) (hf : a (h ++ s) t = false) : a h t = false := by
  cases hh : a h t
  · rfl
  · rw [cs_aborted_append_true a K k0 X ha h s t hh] at hf; exact absurd hf (by simp)

theorem cs_readKeys_append_eq {α β κ γ : Type} [Inhabited α] (r : List α → β → γ → Bool) (K : α → κ)
    (k0 : κ) (X : α → β) (Y : α → γ)
    (hr : ∀ (h : List α) (t : β) (k : γ), r h t k = true ↔
      ∃ i, 1 ≤ i ∧ i ≤ (h.length : ℤ) ∧ K (TLA.listNth h i) = k0 ∧ X (TLA.listNth h i) = t ∧
        Y (TLA.listNth h i) = k)
    (h s : List α) (t : β) (k : γ) (hs : ∀ x ∈ s, K x = k0 → X x = t → Y x ≠ k) :
    r (h ++ s) t k = r h t k := by
  apply Bool.eq_iff_iff.2
  rw [cs_readKeys_iff r K k0 X Y hr, cs_readKeys_iff r K k0 X Y hr]
  constructor
  · rintro ⟨e, he, h1, h2, h3⟩
    rcases List.mem_append.1 he with he | he
    · exact ⟨e, he, h1, h2, h3⟩
    · exact absurd h3 (hs e he h1 h2)
  · rintro ⟨e, he, h1, h2, h3⟩
    exact ⟨e, List.mem_append_left _ he, h1, h2, h3⟩

theorem cs_aof_append_eq {α β : Type} [Inhabited α] (a : List α → β → Bool) (X : α → β)
    (ha : ∀ (h : List α) (t : β), a h t = true ↔ ∃ i, 1 ≤ i ∧ i ≤ (h.length : ℤ) ∧ X (TLA.listNth h i) = t)
    (h s : List α) (t : β) (hs : ∀ x ∈ s, X x ≠ t) : a (h ++ s) t = a h t := by
  apply Bool.eq_iff_iff.2
  rw [cs_aof_iff a X ha, cs_aof_iff a X ha]
  constructor
  · rintro ⟨e, he, h1⟩
    rcases List.mem_append.1 he with he | he
    · exact ⟨e, he, h1⟩
    · exact absurd h1 (hs e he)
  · rintro ⟨e, he, h1⟩
    exact ⟨e, List.mem_append_left _ he, h1⟩

theorem cs_aof_append_true {α β : Type} [Inhabited α] (a : List α → β → Bool) (X : α → β)
    (ha : ∀ (h : List α) (t : β), a h t = true ↔ ∃ i, 1 ≤ i ∧ i ≤ (h.length : ℤ) ∧ X (TLA.listNth h i) = t)
    (h s : List α) (t : β) (hh : a h t = true) : a (h ++ s) t = true := by
  rw [cs_aof_iff a X ha] at hh ⊢
  obtain ⟨e, he, h1⟩ := hh
  exact ⟨e, List.mem_append_left _ he, h1⟩

/-- Two events with different kinds differ. -/
theorem cs_ne_of_kind {α κ : Type} (K : α → κ) (a b : α) (k1 k2 : κ) (ha : K a = k1) (hb : K b = k2)
    (hk : k1 ≠ k2) : a ≠ b := by
  intro h; subst h; exact hk (ha.symm.trans hb)

theorem cs_ne_of_txn {α β : Type} (X : α → β) (a b : α) (t1 t2 : β) (ha : X a = t1) (hb : X b = t2)
    (ht : t1 ≠ t2) : a ≠ b := by
  intro h; subst h; exact ht (ha.symm.trans hb)

theorem cs_not_mem_single {α : Type} (a b : α) (h : a ≠ b) : a ∉ [b] := by simpa using h
end

-- lemma module CsMisc
section
/-- Deadlock freedom survives removing wait edges and lock holdings. -/
theorem cs_dl_sub {txn key lockMap waitMap : Type} (hasWait : waitMap → txn → Bool)
    (waitKey : waitMap → txn → key) (locksHold : lockMap → txn → key → Bool) (w w' : waitMap) (l l' : lockMap)
    (hdl : ∀ (S : txn → Bool) (x : txn), S x = true → ∃ t1, S t1 = true ∧
      ∀ u, S u = true → hasWait w t1 = true → locksHold l u (waitKey w t1) = false)
    (hw' : ∀ u, hasWait w' u = true → hasWait w u = true)
    (hk' : ∀ u, hasWait w' u = true → waitKey w' u = waitKey w u)
    (hl' : ∀ u j, locksHold l' u j = true → locksHold l u j = true) (S : txn → Bool) :
    ∀ (x : txn), S x = true → ∃ t1, S t1 = true ∧
      ∀ u, S u = true → hasWait w' t1 = true → locksHold l' u (waitKey w' t1) = false := by
  intro x hx
  obtain ⟨t1, ht1, hmin⟩ := hdl S x hx
  refine ⟨t1, ht1, fun u hu hw => ?_⟩
  rw [hk' t1 hw]
  cases h : locksHold l' u (waitKey w t1)
  · rfl
  · have := hl' _ _ h
    rw [hmin u hu (hw' t1 hw)] at this
    exact absurd this (by simp)

/-- Deadlock freedom survives granting locks to `t` once `t` waits for nothing. -/
theorem cs_dl_grant {txn key lockMap waitMap : Type} (hasWait : waitMap → txn → Bool)
    (waitKey : waitMap → txn → key) (locksHold : lockMap → txn → key → Bool) (w w' : waitMap) (l l' : lockMap)
    (t : txn)
    (hdl : ∀ (S : txn → Bool) (x : txn), S x = true → ∃ t1, S t1 = true ∧
      ∀ u, S u = true → hasWait w t1 = true → locksHold l u (waitKey w t1) = false)
    (hw' : ∀ u, hasWait w' u = true → hasWait w u = true)
    (hk' : ∀ u, hasWait w' u = true → waitKey w' u = waitKey w u)
    (hl' : ∀ u j, locksHold l' u j = true → locksHold l u j = true ∨ u = t)
    (ht : hasWait w' t = false) (S : txn → Bool) :
    ∀ (x : txn), S x = true → ∃ t1, S t1 = true ∧
      ∀ u, S u = true → hasWait w' t1 = true → locksHold l' u (waitKey w' t1) = false := by
  intro x hx
  by_cases hSt : S t = true
  · refine ⟨t, hSt, fun u _ hw => ?_⟩
    rw [ht] at hw; exact absurd hw (by simp)
  · obtain ⟨t1, ht1, hmin⟩ := hdl S x hx
    refine ⟨t1, ht1, fun u hu hw => ?_⟩
    rw [hk' t1 hw]
    cases h : locksHold l' u (waitKey w t1)
    · rfl
    · rcases hl' _ _ h with h1 | h1
      · rw [hmin u hu (hw' t1 hw)] at h1
        exact absurd h1 (by simp)
      · subst h1; exact absurd hu hSt

theorem cs_bf_mem {α : Type} [Inhabited α] (B : α → α) (h : List α)
    (hbf : ∀ i : ℤ, 1 ≤ i → i ≤ (h.length : ℤ) →
      ∃ j : ℤ, 1 ≤ j ∧ j ≤ i ∧ TLA.listNth h j = B (TLA.listNth h i))
    (e : α) (he : e ∈ h) : B e ∈ h := by
  obtain ⟨i, hi1, hi2, hie⟩ := (cs_listNth_exists_iff h (· = e)).2 ⟨e, he, rfl⟩
  obtain ⟨j, hj1, hj2, hj⟩ := hbf i hi1 hi2
  rw [← hie, ← hj]; exact cs_listNth_mem h j hj1 (by omega)

theorem cs_bf_append_single {α : Type} [Inhabited α] (B : α → α) (h : List α) (x : α)
    (hbf : ∀ i : ℤ, 1 ≤ i → i ≤ (h.length : ℤ) →
      ∃ j : ℤ, 1 ≤ j ∧ j ≤ i ∧ TLA.listNth h j = B (TLA.listNth h i))
    (hx : B x ∈ h ∨ B x = x) :
    ∀ i : ℤ, 1 ≤ i → i ≤ (h.length : ℤ) + 1 →
      ∃ j : ℤ, 1 ≤ j ∧ j ≤ i ∧ TLA.listNth (h ++ [x]) j = B (TLA.listNth (h ++ [x]) i) := by
  intro i hi1 hi2
  exact cs_bf_append B h [x] hbf (by intro e he; simp only [List.mem_singleton] at he; subst he; exact hx)
    i hi1 (by simpa using hi2)

theorem cs_tl_append_single {α β : Type} [Inhabited α] (T : α → Prop) (X : α → β) (h : List α) (x : α)
    (hh : ∀ i : ℤ, 1 ≤ i → i ≤ (h.length : ℤ) → ∀ j : ℤ, 1 ≤ j → j ≤ (h.length : ℤ) →
      T (TLA.listNth h i) → X (TLA.listNth h j) = X (TLA.listNth h i) → j ≤ i)
    (hx : ∀ f ∈ h, T f → X f ≠ X x) :
    ∀ i : ℤ, 1 ≤ i → i ≤ (h.length : ℤ) + 1 → ∀ j : ℤ, 1 ≤ j → j ≤ (h.length : ℤ) + 1 →
      T (TLA.listNth (h ++ [x]) i) → X (TLA.listNth (h ++ [x]) j) = X (TLA.listNth (h ++ [x]) i) →
      j ≤ i := by
  intro i hi1 hi2 j hj1 hj2
  exact cs_tl_append T X h [x] hh
    (cs_tl_of_nodup_map T X [x] (by simp))
    (by intro e he f hf hT; simp only [List.mem_singleton] at he; subst he; exact hx f hf hT)
    i hi1 (by simpa using hi2) j hj1 (by simpa using hj2)

theorem cs_inj_append_single {α : Type} [Inhabited α] (h : List α) (x : α)
    (hh : ∀ i : ℤ, 1 ≤ i → i ≤ (h.length : ℤ) → ∀ j : ℤ, 1 ≤ j → j ≤ (h.length : ℤ) →
      TLA.listNth h i = TLA.listNth h j → i = j)
    (hx : x ∉ h) :
    ∀ i : ℤ, 1 ≤ i → i ≤ (h.length : ℤ) + 1 → ∀ j : ℤ, 1 ≤ j → j ≤ (h.length : ℤ) + 1 →
      TLA.listNth (h ++ [x]) i = TLA.listNth (h ++ [x]) j → i = j := by
  have hn : (h ++ [x]).Nodup := by
    rw [List.nodup_append]
    refine ⟨(cs_inj_iff_nodup h).1 hh, List.nodup_singleton x, ?_⟩
    intro a ha b hb; simp only [List.mem_singleton] at hb; subst hb; intro hab; subst hab; exact hx ha
  intro i hi1 hi2 j hj1 hj2
  exact (cs_inj_iff_nodup (h ++ [x])).2 hn i hi1 (by simpa using hi2) j hj1 (by simpa using hj2)
end

-- lemma module CsHist
section
theorem cs_rank_eq {α : Type} [Inhabited α] (P : α → Prop) [DecidablePred P]
    (l : List α) (r : ℤ → ℤ) (h0 : r 0 = 0)
    (hk : ∀ i : ℤ, 1 ≤ i → i ≤ (l.length : ℤ) → P (TLA.listNth l i) → r i = r (i - 1) + 1)
    (hs : ∀ i : ℤ, 1 ≤ i → i ≤ (l.length : ℤ) → ¬ P (TLA.listNth l i) → r i = r (i - 1)) :
    ∀ n : Nat, n ≤ l.length → r n = (((l.take n).filter (fun e => decide (P e))).length : ℤ) := by
  intro n
  induction n with
  | zero => intro _; simp [h0]
  | succ n ih =>
    intro hn
    have hlt : n < l.length := by omega
    have e : TLA.listNth l ((n : ℤ) + 1) = l[n] := cs_listNth_eq_getElem l n hlt
    rw [List.take_add_one, List.getElem?_eq_getElem hlt]
    simp only [Option.toList_some, List.filter_append, List.length_append]
    by_cases hp : P l[n]
    · have := hk ((n : ℤ) + 1) (by omega) (by omega) (by rw [e]; exact hp)
      push_cast
      rw [this]
      simp only [add_sub_cancel_right, ih (by omega)]
      simp [hp]
    · have := hs ((n : ℤ) + 1) (by omega) (by omega) (by rw [e]; exact hp)
      push_cast
      rw [this]
      simp only [add_sub_cancel_right, ih (by omega)]
      simp [hp]

theorem cs_select_eq_filter {α : Type} [Inhabited α] (P : α → Prop) [DecidablePred P]
    (l sel : List α) (r : ℤ → ℤ) (h0 : r 0 = 0)
    (hk : ∀ i : ℤ, 1 ≤ i → i ≤ (l.length : ℤ) → P (TLA.listNth l i) → r i = r (i - 1) + 1)
    (hs : ∀ i : ℤ, 1 ≤ i → i ≤ (l.length : ℤ) → ¬ P (TLA.listNth l i) → r i = r (i - 1))
    (hlen : (sel.length : ℤ) = r (l.length))
    (hent : ∀ i : ℤ, 1 ≤ i → i ≤ (l.length : ℤ) → P (TLA.listNth l i) →
      TLA.listNth sel (r i) = TLA.listNth l i) :
    sel = l.filter (fun e => decide (P e)) := by
  have hr := cs_rank_eq P l r h0 hk hs
  have hsl : sel.length = (l.filter (fun e => decide (P e))).length := by
    have := hr l.length le_rfl
    rw [List.take_length] at this
    omega
  have key : ∀ n : Nat, n ≤ l.length →
      sel.take (((l.take n).filter (fun e => decide (P e))).length) =
        (l.take n).filter (fun e => decide (P e)) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have hlt : n < l.length := by omega
      have hsplit : (l.take (n + 1)).filter (fun e => decide (P e)) =
          (l.take n).filter (fun e => decide (P e)) ++ ([l[n]].filter (fun e => decide (P e))) := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlt]
        simp only [Option.toList_some, List.filter_append]
      have hle : ((l.take (n + 1)).filter (fun e => decide (P e))).length ≤
          (l.filter (fun e => decide (P e))).length :=
        List.Sublist.length_le ((List.take_sublist (n + 1) l).filter _)
      have hrn := hr (n + 1) hn
      rw [hsplit]
      by_cases hp : P l[n]
      · have hs1 : [l[n]].filter (fun e => decide (P e)) = [l[n]] := by simp [hp]
        rw [hs1, List.length_append, List.length_singleton]
        rw [hsplit, hs1, List.length_append, List.length_singleton] at hle hrn
        have hm : ((l.take n).filter (fun e => decide (P e))).length < sel.length := by rw [hsl]; omega
        rw [List.take_add_one, List.getElem?_eq_getElem hm, ih (by omega)]
        simp only [Option.toList_some, List.append_cancel_left_eq, List.cons.injEq, and_true]
        have he := hent ((n : ℤ) + 1) (by omega) (by omega)
          (by rw [cs_listNth_eq_getElem l n hlt]; exact hp)
        push_cast at hrn
        rw [cs_listNth_eq_getElem l n hlt, hrn, cs_listNth_eq_getElem sel _ hm] at he
        exact he
      · have hs1 : [l[n]].filter (fun e => decide (P e)) = [] := by simp [hp]
        rw [hs1, List.append_nil]
        exact ih (by omega)
  have := key l.length le_rfl
  rw [List.take_length, ← hsl, List.take_length] at this
  exact this

/-- `SubSeq(s, i + 1, Len(s))` on lists is a drop. -/
theorem cs_subSeq_drop {α : Type} [Inhabited α] (l : List α) (i : ℤ) (h0 : 0 ≤ i)
    (h1 : i ≤ (l.length : ℤ)) : TLA.listSubSeq l (i + 1) l.length = l.drop i.toNat := by
  unfold TLA.listSubSeq
  apply List.ext_getElem
  · simp; omega
  · intro n h1' h2'
    simp only [List.getElem_map, List.getElem_range, List.getElem_drop]
    simp at h1'
    have : i + 1 + (n : ℤ) = ((i.toNat + n : Nat) : ℤ) + 1 := by omega
    rw [this, cs_listNth_eq_getElem l _ (by omega)]

/-- `SubSeq(s, 1, n)` on lists is a take. -/
theorem cs_subSeq_take {α : Type} [Inhabited α] (l : List α) (n : ℤ) (h0 : 0 ≤ n)
    (h1 : n ≤ (l.length : ℤ)) : TLA.listSubSeq l 1 n = l.take n.toNat := by
  unfold TLA.listSubSeq
  apply List.ext_getElem
  · simp; omega
  · intro m h1' h2'
    simp only [List.getElem_map, List.getElem_range, List.getElem_take]
    simp at h1'
    have : 1 + (m : ℤ) = ((m : Nat) : ℤ) + 1 := by omega
    rw [this, cs_listNth_eq_getElem l _ (by omega)]

theorem cs_idxOf_filter_lt {α : Type} [DecidableEq α] (p : α → Bool) (l : List α) (hn : l.Nodup)
    (a b : α) (ha : a ∈ l) (hb : b ∈ l) (hpa : p a = true) (hpb : p b = true)
    (hab : l.idxOf a < l.idxOf b) : (l.filter p).idxOf a < (l.filter p).idxOf b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    have hnx : x ∉ xs := (List.nodup_cons.1 hn).1
    have hnxs : xs.Nodup := (List.nodup_cons.1 hn).2
    by_cases hxa : x = a
    · subst hxa
      have hbx : b ≠ x := by
        intro h; subst h; simp at hab
      simp only [List.filter_cons, hpa, if_true, List.idxOf_cons_self]
      rw [List.idxOf_cons_ne _ (Ne.symm hbx)]
      omega
    · by_cases hxb : x = b
      · subst hxb
        simp [List.idxOf_cons_self] at hab
      · have ha' : a ∈ xs := by rcases List.mem_cons.1 ha with h | h; exact absurd h.symm hxa; exact h
        have hb' : b ∈ xs := by rcases List.mem_cons.1 hb with h | h; exact absurd h.symm hxb; exact h
        rw [List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hxb] at hab
        have := ih hnxs ha' hb' (by omega)
        by_cases hpx : p x = true
        · simp only [List.filter_cons, hpx, if_true]
          rw [List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hxb]
          omega
        · simp only [List.filter_cons, hpx, Bool.false_eq_true, if_false]
          exact this

theorem cs_mem_drop_of_idxOf_lt {α : Type} [DecidableEq α] (m : List α) (a b : α) (hb : b ∈ m)
    (hab : m.idxOf a < m.idxOf b) : b ∈ m.drop (m.idxOf a + 1) := by
  have hlt := List.idxOf_lt_length_iff.2 hb
  rw [List.mem_iff_getElem]
  refine ⟨m.idxOf b - (m.idxOf a + 1), by simp; omega, ?_⟩
  rw [List.getElem_drop]
  have : m.idxOf a + 1 + (m.idxOf b - (m.idxOf a + 1)) = m.idxOf b := by omega
  simp only [this]
  exact List.getElem_idxOf hlt

theorem cs_idxOf_lt_of_mem_take {α : Type} [DecidableEq α] (l : List α) (n : Nat) (x : α)
    (hx : x ∈ l.take n) : l.idxOf x < n := by
  induction l generalizing n with
  | nil => simp at hx
  | cons y ys ih =>
    cases n with
    | zero => simp at hx
    | succ n =>
      by_cases hxy : y = x
      · subst hxy; simp
      · rw [List.idxOf_cons_ne _ hxy]
        simp only [List.take_succ_cons, List.mem_cons] at hx
        rcases hx with h | h
        · exact absurd h.symm hxy
        · have := ih n h; omega

theorem cs_tl_idx {α β : Type} [Inhabited α] [DecidableEq α] (T : α → Prop) (X : α → β) (h : List α)
    (hh : ∀ i : ℤ, 1 ≤ i → i ≤ (h.length : ℤ) → ∀ j : ℤ, 1 ≤ j → j ≤ (h.length : ℤ) →
      T (TLA.listNth h i) → X (TLA.listNth h j) = X (TLA.listNth h i) → j ≤ i)
    (c e : α) (hc : c ∈ h) (he : e ∈ h) (hT : T c) (hX : X e = X c) :
    h.idxOf e ≤ h.idxOf c := by
  have hci := cs_listNth_idxOf h c hc
  have hei := cs_listNth_idxOf h e he
  have hlc := List.idxOf_lt_length_iff.2 hc
  have hle := List.idxOf_lt_length_iff.2 he
  have := hh ((h.idxOf c : ℤ) + 1) (by omega) (by omega) ((h.idxOf e : ℤ) + 1) (by omega) (by omega)
    (by rw [hci]; exact hT) (by rw [hci, hei]; exact hX)
  omega

theorem cs_bf_idx {α : Type} [Inhabited α] [DecidableEq α] (B : α → α) (h : List α)
    (hbf : ∀ i : ℤ, 1 ≤ i → i ≤ (h.length : ℤ) →
      ∃ j : ℤ, 1 ≤ j ∧ j ≤ i ∧ TLA.listNth h j = B (TLA.listNth h i))
    (hn : h.Nodup) (e : α) (he : e ∈ h) : B e ∈ h ∧ h.idxOf (B e) ≤ h.idxOf e := by
  have hei := cs_listNth_idxOf h e he
  have hle := List.idxOf_lt_length_iff.2 he
  obtain ⟨j, hj1, hj2, hj⟩ := hbf ((h.idxOf e : ℤ) + 1) (by omega) (by omega)
  rw [hei] at hj
  have hmem : B e ∈ h := hj ▸ cs_listNth_mem h j hj1 (by omega)
  refine ⟨hmem, ?_⟩
  have hinj := (cs_inj_iff_nodup h).2 hn
  have hbi := cs_listNth_idxOf h (B e) hmem
  have hlb := List.idxOf_lt_length_iff.2 hmem
  have := hinj j hj1 (by omega) ((h.idxOf (B e) : ℤ) + 1) (by omega) (by omega) (by rw [hj, hbi])
  omega

theorem cs_idxOf_inj {α : Type} [DecidableEq α] (h : List α) (a b : α) (ha : a ∈ h)
    (hab : h.idxOf a = h.idxOf b) : a = b := by
  have hla := List.idxOf_lt_length_iff.2 ha
  have hlb : h.idxOf b < h.length := hab ▸ hla
  have hb : b ∈ h := List.idxOf_lt_length_iff.1 hlb
  have e1 := List.getElem_idxOf hla
  have e2 := List.getElem_idxOf hlb
  simp only [hab] at e1
  exact e1.symm.trans e2

theorem cs_commit_not_abort {α β κ : Type} [Inhabited α] [DecidableEq α] (K : α → κ) (X : α → β)
    (kc ka : κ) (hk : kc ≠ ka) (h : List α)
    (hh : ∀ i : ℤ, 1 ≤ i → i ≤ (h.length : ℤ) → ∀ j : ℤ, 1 ≤ j → j ≤ (h.length : ℤ) →
      K (TLA.listNth h i) = kc ∨ K (TLA.listNth h i) = ka →
      X (TLA.listNth h j) = X (TLA.listNth h i) → j ≤ i)
    (c : α) (hc : c ∈ h) (hkc : K c = kc) (e : α) (he : e ∈ h) (hke : K e = ka) (hX : X e = X c) :
    False := by
  have h1 := cs_tl_idx (fun x => K x = kc ∨ K x = ka) X h hh c e hc he (Or.inl hkc) hX
  have h2 := cs_tl_idx (fun x => K x = kc ∨ K x = ka) X h hh e c he hc (Or.inr hke) hX.symm
  have : e = c := cs_idxOf_inj h e c he (by omega)
  subst this; exact hk (hkc.symm.trans hke)

/-- `chooseIndex` on a duplicate-free list is `idxOf + 1`, here for comparisons. -/
theorem cs_ci_lt_iff {α : Type} [Inhabited α] [DecidableEq α] (ci : List α → α → ℤ)
    (hci : ∀ (s : List α) (e : α) (x : ℤ), 1 ≤ x → x ≤ (s.length : ℤ) → TLA.listNth s x = e →
      1 ≤ ci s e ∧ ci s e ≤ (s.length : ℤ) ∧ TLA.listNth s (ci s e) = e)
    (l : List α) (hn : l.Nodup) (a b : α) (ha : a ∈ l) (hb : b ∈ l) :
    ci l a < ci l b ↔ l.idxOf a < l.idxOf b := by
  rw [cs_ci_idxOf ci hci l hn a ha, cs_ci_idxOf ci hci l hn b hb]; omega

open Classical in
theorem cs_sel_eq {event txn key κ φ : Type} [Inhabited event]
    {containsEvent : List event → event → Bool} {commitEvent : txn → event} {eventTxn : event → txn}
    {eventKind : event → κ} {eventKey : event → key} {ewrite : κ} {byCommit byWrite byCommittedWrite : φ}
    {selectHistory : List event → φ → key → List event} {historyRank : List event → φ → key → ℤ → ℤ}
    (h_history_rank_zero : ∀ (h : List event) (m : φ) (k : key), historyRank h m k 0 = 0)
    (h_history_rank_keep : ∀ (h : List event) (m : φ) (k : key) (i : ℤ), 1 ≤ i → i ≤ (h.length : ℤ) →
      m = byCommit ∧ containsEvent h (commitEvent (eventTxn (TLA.listNth h i))) = true ∨
        m = byWrite ∧ eventKind (TLA.listNth h i) = ewrite ∧ eventKey (TLA.listNth h i) = k ∨
        m = byCommittedWrite ∧ eventKind (TLA.listNth h i) = ewrite ∧ eventKey (TLA.listNth h i) = k ∧
          containsEvent h (commitEvent (eventTxn (TLA.listNth h i))) = true →
      historyRank h m k i = historyRank h m k (i - 1) + 1)
    (h_history_rank_skip : ∀ (h : List event) (m : φ) (k : key) (i : ℤ), 1 ≤ i → i ≤ (h.length : ℤ) →
      (m = byCommit → containsEvent h (commitEvent (eventTxn (TLA.listNth h i))) = false) →
      (m = byWrite → eventKind (TLA.listNth h i) = ewrite → ¬eventKey (TLA.listNth h i) = k) →
      (m = byCommittedWrite → eventKind (TLA.listNth h i) = ewrite → eventKey (TLA.listNth h i) = k →
        containsEvent h (commitEvent (eventTxn (TLA.listNth h i))) = false) →
      historyRank h m k i = historyRank h m k (i - 1))
    (h_history_select_length : ∀ (h : List event) (m : φ) (k : key),
      ((selectHistory h m k).length : ℤ) = historyRank h m k (h.length : ℤ))
    (h_history_select_entry : ∀ (h : List event) (m : φ) (k : key) (i : ℤ), 1 ≤ i → i ≤ (h.length : ℤ) →
      m = byCommit ∧ containsEvent h (commitEvent (eventTxn (TLA.listNth h i))) = true ∨
        m = byWrite ∧ eventKind (TLA.listNth h i) = ewrite ∧ eventKey (TLA.listNth h i) = k ∨
        m = byCommittedWrite ∧ eventKind (TLA.listNth h i) = ewrite ∧ eventKey (TLA.listNth h i) = k ∧
          containsEvent h (commitEvent (eventTxn (TLA.listNth h i))) = true →
      TLA.listNth (selectHistory h m k) (historyRank h m k i) = TLA.listNth h i)
    (h : List event) (m : φ) (k : key) :
    selectHistory h m k = h.filter (fun e => decide (
      m = byCommit ∧ containsEvent h (commitEvent (eventTxn e)) = true ∨
        m = byWrite ∧ eventKind e = ewrite ∧ eventKey e = k ∨
        m = byCommittedWrite ∧ eventKind e = ewrite ∧ eventKey e = k ∧
          containsEvent h (commitEvent (eventTxn e)) = true)) := by
  apply cs_select_eq_filter (fun e => m = byCommit ∧ containsEvent h (commitEvent (eventTxn e)) = true ∨
        m = byWrite ∧ eventKind e = ewrite ∧ eventKey e = k ∨
        m = byCommittedWrite ∧ eventKind e = ewrite ∧ eventKey e = k ∧
          containsEvent h (commitEvent (eventTxn e)) = true) h _ (historyRank h m k) (h_history_rank_zero h m k)
  · intro i h1 h2 hp; exact h_history_rank_keep h m k i h1 h2 hp
  · intro i h1 h2 hp
    apply h_history_rank_skip h m k i h1 h2
    · intro hm
      cases hc : containsEvent h (commitEvent (eventTxn (TLA.listNth h i)))
      · rfl
      · exact absurd (Or.inl ⟨hm, hc⟩) hp
    · intro hm hk hkey; exact hp (Or.inr (Or.inl ⟨hm, hk, hkey⟩))
    · intro hm hk hkey
      cases hc : containsEvent h (commitEvent (eventTxn (TLA.listNth h i)))
      · rfl
      · exact absurd (Or.inr (Or.inr ⟨hm, hk, hkey, hc⟩)) hp
  · exact h_history_select_length h m k
  · intro i h1 h2 hp; exact h_history_select_entry h m k i h1 h2 hp

open Classical in
theorem cs_read_newer {txn key event κ φ : Type} [Inhabited event] [DecidableEq event]
    {containsEvent : List event → event → Bool} {chooseIndex : List event → event → ℤ}
    {activeOrFinalized : List event → txn → Bool} {aborted : List event → txn → Bool}
    {selectHistory : List event → φ → key → List event} {historyRank : List event → φ → key → ℤ → ℤ}
    {eventKind : event → κ} {eventTxn : event → txn} {eventKey : event → key}
    {writeEvent : txn → key → event} {commitEvent : txn → event} {beginEvent : txn → event}
    {ebegin ecommit eabort ewrite : κ} {byCommit byWrite byCommittedWrite : φ}
    (dk1 : ebegin ≠ ecommit) (dk2 : ewrite ≠ ecommit) (dk4 : ecommit ≠ eabort)
    (df1 : byWrite ≠ byCommit) (df2 : byWrite ≠ byCommittedWrite) (df3 : byCommittedWrite ≠ byCommit)
    (h_contains_event : ∀ (h : List event) (e : event),
      containsEvent h e = true ↔ ∃ i, 1 ≤ i ∧ i ≤ (h.length : ℤ) ∧ TLA.listNth h i = e)
    (h_choose_index : ∀ (s : List event) (e : event) (x : ℤ), 1 ≤ x → x ≤ (s.length : ℤ) →
      TLA.listNth s x = e → 1 ≤ chooseIndex s e ∧ chooseIndex s e ≤ (s.length : ℤ) ∧
        TLA.listNth s (chooseIndex s e) = e)
    (h_active_or_finalized : ∀ (h : List event) (t : txn),
      activeOrFinalized h t = true ↔ ∃ i, 1 ≤ i ∧ i ≤ (h.length : ℤ) ∧ eventTxn (TLA.listNth h i) = t)
    (h_aborted_exact : ∀ (h : List event) (t : txn), aborted h t = true ↔
      ∃ i, 1 ≤ i ∧ i ≤ (h.length : ℤ) ∧ eventKind (TLA.listNth h i) = eabort ∧ eventTxn (TLA.listNth h i) = t)
    (h_history_rank_zero : ∀ (h : List event) (m : φ) (k : key), historyRank h m k 0 = 0)
    (h_history_rank_keep : ∀ (h : List event) (m : φ) (k : key) (i : ℤ), 1 ≤ i → i ≤ (h.length : ℤ) →
      m = byCommit ∧ containsEvent h (commitEvent (eventTxn (TLA.listNth h i))) = true ∨
        m = byWrite ∧ eventKind (TLA.listNth h i) = ewrite ∧ eventKey (TLA.listNth h i) = k ∨
        m = byCommittedWrite ∧ eventKind (TLA.listNth h i) = ewrite ∧ eventKey (TLA.listNth h i) = k ∧
          containsEvent h (commitEvent (eventTxn (TLA.listNth h i))) = true →
      historyRank h m k i = historyRank h m k (i - 1) + 1)
    (h_history_rank_skip : ∀ (h : List event) (m : φ) (k : key) (i : ℤ), 1 ≤ i → i ≤ (h.length : ℤ) →
      (m = byCommit → containsEvent h (commitEvent (eventTxn (TLA.listNth h i))) = false) →
      (m = byWrite → eventKind (TLA.listNth h i) = ewrite → ¬eventKey (TLA.listNth h i) = k) →
      (m = byCommittedWrite → eventKind (TLA.listNth h i) = ewrite → eventKey (TLA.listNth h i) = k →
        containsEvent h (commitEvent (eventTxn (TLA.listNth h i))) = false) →
      historyRank h m k i = historyRank h m k (i - 1))
    (h_history_select_length : ∀ (h : List event) (m : φ) (k : key),
      ((selectHistory h m k).length : ℤ) = historyRank h m k (h.length : ℤ))
    (h_history_select_entry : ∀ (h : List event) (m : φ) (k : key) (i : ℤ), 1 ≤ i → i ≤ (h.length : ℤ) →
      m = byCommit ∧ containsEvent h (commitEvent (eventTxn (TLA.listNth h i))) = true ∨
        m = byWrite ∧ eventKind (TLA.listNth h i) = ewrite ∧ eventKey (TLA.listNth h i) = k ∨
        m = byCommittedWrite ∧ eventKind (TLA.listNth h i) = ewrite ∧ eventKey (TLA.listNth h i) = k ∧
          containsEvent h (commitEvent (eventTxn (TLA.listNth h i))) = true →
      TLA.listNth (selectHistory h m k) (historyRank h m k i) = TLA.listNth h i)
    (h_write_fields : ∀ (t : txn) (k : key), eventKind (writeEvent t k) = ewrite ∧
      eventTxn (writeEvent t k) = t ∧ eventKey (writeEvent t k) = k)
    (h_commit_fields : ∀ (t : txn), eventKind (commitEvent t) = ecommit ∧ eventTxn (commitEvent t) = t)
    (h_begin_fields : ∀ (t : txn), eventKind (beginEvent t) = ebegin ∧ eventTxn (beginEvent t) = t)
    (h_write_rebuild : ∀ e, eventKind e = ewrite → e = writeEvent (eventTxn e) (eventKey e))
    (h : List event)
    (hInj : ∀ i : ℤ, 1 ≤ i → i ≤ (h.length : ℤ) → ∀ j : ℤ, 1 ≤ j → j ≤ (h.length : ℤ) →
      TLA.listNth h i = TLA.listNth h j → i = j)
    (hBF : ∀ i : ℤ, 1 ≤ i → i ≤ (h.length : ℤ) →
      ∃ j : ℤ, 1 ≤ j ∧ j ≤ i ∧ TLA.listNth h j = beginEvent (eventTxn (TLA.listNth h i)))
    (hTL : ∀ i : ℤ, 1 ≤ i → i ≤ (h.length : ℤ) → ∀ j : ℤ, 1 ≤ j → j ≤ (h.length : ℤ) →
      eventKind (TLA.listNth h i) = ecommit ∨ eventKind (TLA.listNth h i) = eabort →
      eventTxn (TLA.listNth h j) = eventTxn (TLA.listNth h i) → j ≤ i)
    (hF0 : ∀ (a b : txn) (k : key), ¬a = b → aborted h a = false → aborted h b = false →
      containsEvent h (writeEvent a k) = true → containsEvent h (writeEvent b k) = true →
      containsEvent h (commitEvent a) = true ∧ chooseIndex h (commitEvent a) < chooseIndex h (beginEvent b) ∨
        containsEvent h (commitEvent b) = true ∧ chooseIndex h (commitEvent b) < chooseIndex h (beginEvent a))
    (t w ver : txn) (k : key)
    (hbt : containsEvent h (beginEvent t) = true)
    (hver : 0 < (selectHistory (TLA.listSubSeq h 1 (chooseIndex h (beginEvent t))) byCommittedWrite k).length ∧
      eventTxn (TLA.listNth (selectHistory (TLA.listSubSeq h 1 (chooseIndex h (beginEvent t))) byCommittedWrite k)
        ((selectHistory (TLA.listSubSeq h 1 (chooseIndex h (beginEvent t))) byCommittedWrite k).length : ℤ)) = ver)
    (hwc : containsEvent h (commitEvent w) = true)
    (hww : containsEvent h (writeEvent w k) = true)
    (hwa : aborted h w = false)
    (hlt : chooseIndex h (beginEvent t) < chooseIndex h (commitEvent w)) :
    activeOrFinalized (TLA.listSubSeq (selectHistory h byWrite k)
      (chooseIndex (selectHistory h byWrite k) (writeEvent ver k) + 1)
      ((selectHistory h byWrite k).length : ℤ)) w = true := by
  have hC := cs_contains_iff containsEvent h_contains_event
  have hn : h.Nodup := (cs_inj_iff_nodup h).1 hInj
  have hbm : beginEvent t ∈ h := (hC h _).1 hbt
  have hcw : commitEvent w ∈ h := (hC h _).1 hwc
  have hwm : writeEvent w k ∈ h := (hC h _).1 hww
  have hbtl := List.idxOf_lt_length_iff.2 hbm
  have ebt : chooseIndex h (beginEvent t) = (h.idxOf (beginEvent t) : ℤ) + 1 :=
    cs_ci_idxOf chooseIndex h_choose_index h hn _ hbm
  -- the prefix up to t's begin
  have hsub : TLA.listSubSeq h 1 (chooseIndex h (beginEvent t)) = h.take (h.idxOf (beginEvent t) + 1) := by
    rw [cs_subSeq_take h _ (by omega) (by omega), ebt]
    congr 1
  rw [hsub] at hver
  set L5 := h.take (h.idxOf (beginEvent t) + 1) with hL5
  have hW5 := cs_sel_eq h_history_rank_zero h_history_rank_keep h_history_rank_skip h_history_select_length
    h_history_select_entry L5 byCommittedWrite k
  set W5 := selectHistory L5 byCommittedWrite k with hW5def
  obtain ⟨hpos, hv⟩ := hver
  have he5 : TLA.listNth W5 (W5.length : ℤ) ∈ W5 := cs_listNth_mem W5 _ (by omega) le_rfl
  set e5 := TLA.listNth W5 (W5.length : ℤ) with he5def
  rw [hW5, List.mem_filter] at he5
  obtain ⟨he5L, hkeep⟩ := he5
  simp only [decide_eq_true_eq] at hkeep
  rcases hkeep with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, hk5, hkey5, hc5⟩
  · exact absurd h1 df3
  · exact absurd h1 (Ne.symm df2)
  have e5eq : e5 = writeEvent ver k := by
    rw [h_write_rebuild e5 hk5, hv, hkey5]
  have hvm : writeEvent ver k ∈ h := by rw [← e5eq]; exact List.mem_of_mem_take he5L
  rw [hv] at hc5
  have hcvL : commitEvent ver ∈ L5 := (hC L5 _).1 hc5
  have hcv : commitEvent ver ∈ h := List.mem_of_mem_take hcvL
  have hcv_lt : h.idxOf (commitEvent ver) < h.idxOf (beginEvent t) := by
    have h1 := cs_idxOf_lt_of_mem_take h _ _ hcvL
    have h2 : h.idxOf (commitEvent ver) ≠ h.idxOf (beginEvent t) := by
      intro heq
      have := cs_idxOf_inj h _ _ hcv heq
      have := congrArg eventKind this
      rw [(h_commit_fields ver).1, (h_begin_fields t).1] at this
      exact dk1 this.symm
    omega
  have hbt_lt : h.idxOf (beginEvent t) < h.idxOf (commitEvent w) := by
    rw [← cs_ci_lt_iff chooseIndex h_choose_index h hn _ _ hbm hcw]; exact hlt
  have hvw : ver ≠ w := by
    intro hvw; subst hvw; omega
  have hva : aborted h ver = false := by
    cases hab : aborted h ver
    · rfl
    · obtain ⟨e, he, hk, hx⟩ := (cs_aborted_iff aborted eventKind eabort eventTxn h_aborted_exact h ver).1 hab
      exact (cs_commit_not_abort eventKind eventTxn ecommit eabort dk4 h hTL (commitEvent ver) hcv
        (h_commit_fields ver).1 e he hk (by rw [hx, (h_commit_fields ver).2])).elim
  have hBv := cs_bf_idx (fun e => beginEvent (eventTxn e)) h hBF hn _ hcv
  simp only [(h_commit_fields ver).2] at hBv
  have hBw := cs_bf_idx (fun e => beginEvent (eventTxn e)) h hBF hn _ hwm
  simp only [(h_write_fields w k).2.1] at hBw
  have hTv := cs_tl_idx (fun x => eventKind x = ecommit ∨ eventKind x = eabort) eventTxn h hTL
    (commitEvent ver) (writeEvent ver k) hcv hvm (Or.inl (h_commit_fields ver).1)
    (by rw [(h_write_fields ver k).2.1, (h_commit_fields ver).2])
  have hwv_ne : h.idxOf (writeEvent ver k) ≠ h.idxOf (commitEvent ver) := by
    intro heq
    have := congrArg eventKind (cs_idxOf_inj h _ _ hvm heq)
    rw [(h_write_fields ver k).1, (h_commit_fields ver).1] at this
    exact dk2 this
  rcases hF0 ver w k hvw hva hwa ((hC h _).2 hvm) hww with ⟨-, hlt1⟩ | ⟨-, hlt2⟩
  · rw [cs_ci_lt_iff chooseIndex h_choose_index h hn _ _ hcv hBw.1] at hlt1
    -- write ver k < commit ver < begin w ≤ write w k
    have hord : h.idxOf (writeEvent ver k) < h.idxOf (writeEvent w k) := by omega
    have hWk := cs_sel_eq h_history_rank_zero h_history_rank_keep h_history_rank_skip h_history_select_length
      h_history_select_entry h byWrite k
    set Wk := selectHistory h byWrite k with hWkdef
    have hkeepW : ∀ u, decide (byWrite = byCommit ∧ containsEvent h (commitEvent (eventTxn (writeEvent u k))) = true ∨
        byWrite = byWrite ∧ eventKind (writeEvent u k) = ewrite ∧ eventKey (writeEvent u k) = k ∨
        byWrite = byCommittedWrite ∧ eventKind (writeEvent u k) = ewrite ∧ eventKey (writeEvent u k) = k ∧
          containsEvent h (commitEvent (eventTxn (writeEvent u k))) = true) = true := by
      intro u
      exact decide_eq_true (Or.inr (Or.inl ⟨rfl, (h_write_fields u k).1, (h_write_fields u k).2.2⟩))
    have hvW : writeEvent ver k ∈ Wk := by rw [hWk, List.mem_filter]; exact ⟨hvm, hkeepW ver⟩
    have hwW : writeEvent w k ∈ Wk := by rw [hWk, List.mem_filter]; exact ⟨hwm, hkeepW w⟩
    have hWn : Wk.Nodup := by rw [hWk]; exact hn.filter _
    have hordW : Wk.idxOf (writeEvent ver k) < Wk.idxOf (writeEvent w k) := by
      rw [hWk]
      exact cs_idxOf_filter_lt _ h hn _ _ hvm hwm (hkeepW ver) (hkeepW w) hord
    have eci : chooseIndex Wk (writeEvent ver k) = (Wk.idxOf (writeEvent ver k) : ℤ) + 1 :=
      cs_ci_idxOf chooseIndex h_choose_index Wk hWn _ hvW
    have hlv := List.idxOf_lt_length_iff.2 hvW
    rw [eci, cs_subSeq_drop Wk _ (by omega) (by omega)]
    have : ((Wk.idxOf (writeEvent ver k) : ℤ) + 1).toNat = Wk.idxOf (writeEvent ver k) + 1 := by omega
    rw [this]
    exact (cs_aof_iff activeOrFinalized eventTxn h_active_or_finalized _ w).2
      ⟨_, cs_mem_drop_of_idxOf_lt Wk _ _ hwW hordW, (h_write_fields w k).2.1⟩
  · -- commit w < begin ver ≤ commit ver < begin t < commit w: impossible
    rw [cs_ci_lt_iff chooseIndex h_choose_index h hn _ _ hcw hBv.1] at hlt2
    omega
end

-- lemma module CsSince
section
/-- An element of `h` missing from `SubSeq(h, chooseIndex(h, b), Len(h))` comes before `b`. -/
theorem cs_since_lt {α : Type} [Inhabited α] [DecidableEq α] (ci : List α → α → ℤ)
    (hci : ∀ (s : List α) (e : α) (x : ℤ), 1 ≤ x → x ≤ (s.length : ℤ) → TLA.listNth s x = e →
      1 ≤ ci s e ∧ ci s e ≤ (s.length : ℤ) ∧ TLA.listNth s (ci s e) = e)
    (h : List α) (hn : h.Nodup) (b e : α) (hb : b ∈ h) (he : e ∈ h)
    (hnot : e ∉ TLA.listSubSeq h (ci h b) h.length) : ci h e < ci h b := by
  have eb := cs_ci_idxOf ci hci h hn b hb
  have ee := cs_ci_idxOf ci hci h hn e he
  have hlb := List.idxOf_lt_length_iff.2 hb
  have hle := List.idxOf_lt_length_iff.2 he
  rw [eb, cs_subSeq_drop h _ (by omega) (by omega)] at hnot
  have h1 : ((h.idxOf b : ℤ)).toNat = h.idxOf b := by omega
  rw [h1] at hnot
  rw [eb, ee]
  by_contra hge
  apply hnot
  rw [List.mem_iff_getElem]
  refine ⟨h.idxOf e - h.idxOf b, by simp; omega, ?_⟩
  rw [List.getElem_drop]
  have h2 : h.idxOf b + (h.idxOf e - h.idxOf b) = h.idxOf e := by omega
  simp only [h2]
  exact List.getElem_idxOf hle
end

-- lemma module CsCommit
section
theorem cs_fts {τ : Type} [Inhabited τ] (s : Finset τ) :
    ∀ t : τ, t ∈ s ↔ ∃ i : ℤ, 1 ≤ i ∧ i ≤ (s.toList.length : ℤ) ∧ TLA.listNth s.toList i = t := by
  intro t
  rw [cs_listNth_exists_iff s.toList (· = t)]
  simp

theorem cs_abortSeq_mem {τ event : Type} [Inhabited τ] [Inhabited event]
    (abortSeq : Finset τ → List event) (abortEv : τ → event) (c : List event → event → Bool)
    (hc : ∀ (h : List event) (e : event), c h e = true ↔
      ∃ i, 1 ≤ i ∧ i ≤ (h.length : ℤ) ∧ TLA.listNth h i = e)
    (hmem : ∀ (s : Finset τ) (t : τ) (x : List τ),
      (∀ (t : τ), t ∈ s ↔ ∃ i, 1 ≤ i ∧ i ≤ (x.length : ℤ) ∧ TLA.listNth x i = t) →
      (c (abortSeq s) (abortEv t) = true ↔ t ∈ s))
    (hent : ∀ (s : Finset τ) (i : ℤ) (x : List τ),
      (∀ (t : τ), t ∈ s ↔ ∃ i, 1 ≤ i ∧ i ≤ (x.length : ℤ) ∧ TLA.listNth x i = t) →
      1 ≤ i → i ≤ ((abortSeq s).length : ℤ) → ∃ t ∈ s, TLA.listNth (abortSeq s) i = abortEv t)
    (s : Finset τ) (e : event) : e ∈ abortSeq s ↔ ∃ b ∈ s, e = abortEv b := by
  constructor
  · intro he
    obtain ⟨i, hi1, hi2, hie⟩ := (cs_listNth_exists_iff (abortSeq s) (· = e)).2 ⟨e, he, rfl⟩
    obtain ⟨b, hb, hbe⟩ := hent s i s.toList (cs_fts s) hi1 hi2
    exact ⟨b, hb, hie.symm.trans hbe⟩
  · rintro ⟨b, hb, rfl⟩
    exact (cs_contains_iff c hc _ _).1 ((hmem s b s.toList (cs_fts s)).2 hb)

theorem cs_abortSeq_nodup {τ event : Type} [Inhabited τ] [Inhabited event]
    (abortSeq : Finset τ → List event)
    (hnd : ∀ (s : Finset τ) (i j : ℤ) (x : List τ),
      (∀ (t : τ), t ∈ s ↔ ∃ i, 1 ≤ i ∧ i ≤ (x.length : ℤ) ∧ TLA.listNth x i = t) →
      1 ≤ i → i ≤ ((abortSeq s).length : ℤ) → 1 ≤ j → j ≤ ((abortSeq s).length : ℤ) →
      TLA.listNth (abortSeq s) i = TLA.listNth (abortSeq s) j → i = j)
    (s : Finset τ) : (abortSeq s).Nodup :=
  (cs_inj_iff_nodup (abortSeq s)).1 (fun i h1 h2 j h3 h4 he => hnd s i j s.toList (cs_fts s) h1 h2 h3 h4 he)
end

-- lemma module CsSer
section
theorem cs_filter_order {α : Type} [DecidableEq α] (p : α → Bool) (l : List α) (hn : l.Nodup)
    (a b : α) (ha : a ∈ l.filter p) (hb : b ∈ l.filter p) :
    (l.filter p).idxOf a < (l.filter p).idxOf b ↔ l.idxOf a < l.idxOf b := by
  have ha' := List.mem_filter.1 ha
  have hb' := List.mem_filter.1 hb
  constructor
  · intro hlt
    by_contra hge
    rcases lt_or_eq_of_le (Nat.le_of_not_lt hge) with hlt' | heq
    · have := cs_idxOf_filter_lt p l hn b a hb'.1 ha'.1 hb'.2 ha'.2 hlt'
      omega
    · have := cs_idxOf_inj l b a hb'.1 heq
      subst this; omega
  · intro hlt
    exact cs_idxOf_filter_lt p l hn a b ha'.1 hb'.1 ha'.2 hb'.2 hlt

theorem cs_path_mono {τ : Type} [Inhabited τ] (E : τ → τ → Prop) (ψ : τ → ℤ)
    (hE : ∀ a b, E a b → ψ a < ψ b) (p : List τ) (hp2 : 2 ≤ (p.length : ℤ))
    (hpe : ∀ i : ℤ, 1 ≤ i → i < (p.length : ℤ) → E (TLA.listNth p i) (TLA.listNth p (i + 1))) :
    ψ (TLA.listNth p 1) < ψ (TLA.listNth p (p.length : ℤ)) := by
  have hmono : ∀ m : ℕ, (m : ℤ) + 2 ≤ (p.length : ℤ) →
      ψ (TLA.listNth p 1) < ψ (TLA.listNth p ((m : ℤ) + 2)) := by
    intro m
    induction m with
    | zero =>
      intro h2
      have := hE _ _ (hpe 1 le_rfl (by omega))
      have e : ((0 : ℕ) : ℤ) + 2 = 1 + 1 := by omega
      rw [e]; exact this
    | succ m ih =>
      intro h2
      have h1 := ih (by push_cast at h2; omega)
      have h3 := hE _ _ (hpe ((m : ℤ) + 2) (by omega) (by push_cast at h2; omega))
      have e : ((m + 1 : ℕ) : ℤ) + 2 = (m : ℤ) + 2 + 1 := by push_cast; omega
      rw [e]; exact lt_trans h1 h3
  have hlen : ((p.length - 2 : ℕ) : ℤ) + 2 = (p.length : ℤ) := by omega
  have := hmono (p.length - 2) (by omega)
  rw [hlen] at this
  exact this

theorem cs_serializable {txn key event κ φ : Type} [Inhabited event] [Inhabited txn] [DecidableEq event]
    {containsEvent : List event → event → Bool} {chooseIndex : List event → event → ℤ}
    {aborted : List event → txn → Bool} {readKeys : List event → txn → key → Bool}
    {selectHistory : List event → φ → key → List event} {historyRank : List event → φ → key → ℤ → ℤ}
    {eventKind : event → κ} {eventTxn : event → txn} {eventKey : event → key}
    {writeEvent : txn → key → event} {commitEvent : txn → event} {beginEvent : txn → event}
    {ebegin ecommit eabort ewrite : κ} {byCommit byWrite byCommittedWrite : φ}
    (dk1 : ebegin ≠ ecommit) (dk2 : ewrite ≠ ecommit) (dk4 : ecommit ≠ eabort)
    (df1 : byWrite ≠ byCommit) (df3 : byCommittedWrite ≠ byCommit)
    (h_contains_event : ∀ (h : List event) (e : event),
      containsEvent h e = true ↔ ∃ i, 1 ≤ i ∧ i ≤ (h.length : ℤ) ∧ TLA.listNth h i = e)
    (h_choose_index : ∀ (s : List event) (e : event) (x : ℤ), 1 ≤ x → x ≤ (s.length : ℤ) →
      TLA.listNth s x = e → 1 ≤ chooseIndex s e ∧ chooseIndex s e ≤ (s.length : ℤ) ∧
        TLA.listNth s (chooseIndex s e) = e)
    (h_aborted_exact : ∀ (h : List event) (t : txn), aborted h t = true ↔
      ∃ i, 1 ≤ i ∧ i ≤ (h.length : ℤ) ∧ eventKind (TLA.listNth h i) = eabort ∧ eventTxn (TLA.listNth h i) = t)
    (h_history_rank_zero : ∀ (h : List event) (m : φ) (k : key), historyRank h m k 0 = 0)
    (h_history_rank_keep : ∀ (h : List event) (m : φ) (k : key) (i : ℤ), 1 ≤ i → i ≤ (h.length : ℤ) →
      m = byCommit ∧ containsEvent h (commitEvent (eventTxn (TLA.listNth h i))) = true ∨
        m = byWrite ∧ eventKind (TLA.listNth h i) = ewrite ∧ eventKey (TLA.listNth h i) = k ∨
        m = byCommittedWrite ∧ eventKind (TLA.listNth h i) = ewrite ∧ eventKey (TLA.listNth h i) = k ∧
          containsEvent h (commitEvent (eventTxn (TLA.listNth h i))) = true →
      historyRank h m k i = historyRank h m k (i - 1) + 1)
    (h_history_rank_skip : ∀ (h : List event) (m : φ) (k : key) (i : ℤ), 1 ≤ i → i ≤ (h.length : ℤ) →
      (m = byCommit → containsEvent h (commitEvent (eventTxn (TLA.listNth h i))) = false) →
      (m = byWrite → eventKind (TLA.listNth h i) = ewrite → ¬eventKey (TLA.listNth h i) = k) →
      (m = byCommittedWrite → eventKind (TLA.listNth h i) = ewrite → eventKey (TLA.listNth h i) = k →
        containsEvent h (commitEvent (eventTxn (TLA.listNth h i))) = false) →
      historyRank h m k i = historyRank h m k (i - 1))
    (h_history_select_length : ∀ (h : List event) (m : φ) (k : key),
      ((selectHistory h m k).length : ℤ) = historyRank h m k (h.length : ℤ))
    (h_history_select_entry : ∀ (h : List event) (m : φ) (k : key) (i : ℤ), 1 ≤ i → i ≤ (h.length : ℤ) →
      m = byCommit ∧ containsEvent h (commitEvent (eventTxn (TLA.listNth h i))) = true ∨
        m = byWrite ∧ eventKind (TLA.listNth h i) = ewrite ∧ eventKey (TLA.listNth h i) = k ∨
        m = byCommittedWrite ∧ eventKind (TLA.listNth h i) = ewrite ∧ eventKey (TLA.listNth h i) = k ∧
          containsEvent h (commitEvent (eventTxn (TLA.listNth h i))) = true →
      TLA.listNth (selectHistory h m k) (historyRank h m k i) = TLA.listNth h i)
    (h_write_fields : ∀ (t : txn) (k : key), eventKind (writeEvent t k) = ewrite ∧
      eventTxn (writeEvent t k) = t ∧ eventKey (writeEvent t k) = k)
    (h_commit_fields : ∀ (t : txn), eventKind (commitEvent t) = ecommit ∧ eventTxn (commitEvent t) = t)
    (h_begin_fields : ∀ (t : txn), eventKind (beginEvent t) = ebegin ∧ eventTxn (beginEvent t) = t)
    (h : List event) (inConflict outConflict : txn → Bool)
    (hInj : ∀ i : ℤ, 1 ≤ i → i ≤ (h.length : ℤ) → ∀ j : ℤ, 1 ≤ j → j ≤ (h.length : ℤ) →
      TLA.listNth h i = TLA.listNth h j → i = j)
    (hBF : ∀ i : ℤ, 1 ≤ i → i ≤ (h.length : ℤ) →
      ∃ j : ℤ, 1 ≤ j ∧ j ≤ i ∧ TLA.listNth h j = beginEvent (eventTxn (TLA.listNth h i)))
    (hTL : ∀ i : ℤ, 1 ≤ i → i ≤ (h.length : ℤ) → ∀ j : ℤ, 1 ≤ j → j ≤ (h.length : ℤ) →
      eventKind (TLA.listNth h i) = ecommit ∨ eventKind (TLA.listNth h i) = eabort →
      eventTxn (TLA.listNth h j) = eventTxn (TLA.listNth h i) → j ≤ i)
    (hF0 : ∀ (a b : txn) (k : key), ¬a = b → aborted h a = false → aborted h b = false →
      containsEvent h (writeEvent a k) = true → containsEvent h (writeEvent b k) = true →
      containsEvent h (commitEvent a) = true ∧ chooseIndex h (commitEvent a) < chooseIndex h (beginEvent b) ∨
        containsEvent h (commitEvent b) = true ∧ chooseIndex h (commitEvent b) < chooseIndex h (beginEvent a))
    (hF1o : ∀ (r w : txn) (k : key), ¬r = w → aborted h r = false → aborted h w = false →
      readKeys h r k = true → containsEvent h (writeEvent w k) = true →
      (containsEvent h (commitEvent r) = true → chooseIndex h (beginEvent w) < chooseIndex h (commitEvent r)) →
      (containsEvent h (commitEvent w) = true → chooseIndex h (beginEvent r) < chooseIndex h (commitEvent w)) →
      outConflict r = true)
    (hF1i : ∀ (r w : txn) (k : key), ¬r = w → aborted h r = false → aborted h w = false →
      readKeys h r k = true → containsEvent h (writeEvent w k) = true →
      (containsEvent h (commitEvent r) = true → chooseIndex h (beginEvent w) < chooseIndex h (commitEvent r)) →
      (containsEvent h (commitEvent w) = true → chooseIndex h (beginEvent r) < chooseIndex h (commitEvent w)) →
      inConflict w = true)
    (hF2 : ∀ (t : txn), containsEvent h (commitEvent t) = true → inConflict t = true → outConflict t = false)
    (t : txn)
    (hp : ∃ p : List txn, 2 ≤ (p.length : ℤ) ∧ TLA.listNth p 1 = t ∧ TLA.listNth p (p.length : ℤ) = t ∧
      ∀ (i : ℤ), 1 ≤ i → i < (p.length : ℤ) →
        containsEvent h (commitEvent (TLA.listNth p i)) = true ∧
        containsEvent h (commitEvent (TLA.listNth p (i + 1))) = true ∧
        ¬TLA.listNth p i = TLA.listNth p (i + 1) ∧
        ∃ x,
          ((containsEvent (selectHistory h byCommit x) (writeEvent (TLA.listNth p i) x) = true ∧
              ¬chooseIndex (selectHistory h byCommit x) (writeEvent (TLA.listNth p i) x) = -1) ∧
            (containsEvent (selectHistory h byCommit x) (writeEvent (TLA.listNth p (i + 1)) x) = true ∧
              ¬chooseIndex (selectHistory h byCommit x) (writeEvent (TLA.listNth p (i + 1)) x) = -1) ∧
            (if containsEvent (selectHistory h byCommit x) (writeEvent (TLA.listNth p i) x) = true then
                chooseIndex (selectHistory h byCommit x) (writeEvent (TLA.listNth p i) x) else -1) <
              (if containsEvent (selectHistory h byCommit x) (writeEvent (TLA.listNth p (i + 1)) x) = true then
                chooseIndex (selectHistory h byCommit x) (writeEvent (TLA.listNth p (i + 1)) x) else -1)) ∨
          ((containsEvent (selectHistory h byCommit x) (writeEvent (TLA.listNth p i) x) = true ∧
              ¬chooseIndex (selectHistory h byCommit x) (writeEvent (TLA.listNth p i) x) = -1) ∧
            readKeys (selectHistory h byCommit x) (TLA.listNth p (i + 1)) x = true ∧
            (if containsEvent (selectHistory h byCommit x) (commitEvent (TLA.listNth p i)) = true then
                chooseIndex (selectHistory h byCommit x) (commitEvent (TLA.listNth p i)) else -1) <
              (if containsEvent (selectHistory h byCommit x) (beginEvent (TLA.listNth p (i + 1))) = true then
                chooseIndex (selectHistory h byCommit x) (beginEvent (TLA.listNth p (i + 1))) else -1)) ∨
          (readKeys h (TLA.listNth p i) x = true ∧
            (containsEvent (selectHistory h byCommit x) (writeEvent (TLA.listNth p (i + 1)) x) = true ∧
              ¬chooseIndex (selectHistory h byCommit x) (writeEvent (TLA.listNth p (i + 1)) x) = -1) ∧
            (if containsEvent (selectHistory h byCommit x) (beginEvent (TLA.listNth p i)) = true then
                chooseIndex (selectHistory h byCommit x) (beginEvent (TLA.listNth p i)) else -1) <
              (if containsEvent (selectHistory h byCommit x) (commitEvent (TLA.listNth p (i + 1))) = true then
                chooseIndex (selectHistory h byCommit x) (commitEvent (TLA.listNth p (i + 1))) else -1))) :
    False := by
  obtain ⟨p, hp2, hp1, hpl, hpe⟩ := hp
  have hC := cs_contains_iff containsEvent h_contains_event
  have hn : h.Nodup := (cs_inj_iff_nodup h).1 hInj
  have hcm : ∀ u, containsEvent h (commitEvent u) = true → commitEvent u ∈ h := fun u hu => (hC h _).1 hu
  have hbeg : ∀ u, containsEvent h (commitEvent u) = true →
      beginEvent u ∈ h ∧ h.idxOf (beginEvent u) < h.idxOf (commitEvent u) := by
    intro u hu
    have hb := cs_bf_idx (fun e => beginEvent (eventTxn e)) h hBF hn _ (hcm u hu)
    simp only [(h_commit_fields u).2] at hb
    refine ⟨hb.1, lt_of_le_of_ne hb.2 ?_⟩
    intro heq
    have := congrArg eventKind (cs_idxOf_inj h _ _ hb.1 heq)
    rw [(h_begin_fields u).1, (h_commit_fields u).1] at this
    exact dk1 this
  have hnab : ∀ u, containsEvent h (commitEvent u) = true → aborted h u = false := by
    intro u hu
    cases hab : aborted h u
    · rfl
    · obtain ⟨e, he, hk, hx⟩ := (cs_aborted_iff aborted eventKind eabort eventTxn h_aborted_exact h u).1 hab
      exact (cs_commit_not_abort eventKind eventTxn ecommit eabort dk4 h hTL (commitEvent u) (hcm u hu)
        (h_commit_fields u).1 e he hk (by rw [hx, (h_commit_fields u).2])).elim
  have hwc : ∀ u x, containsEvent h (commitEvent u) = true → writeEvent u x ∈ h →
      h.idxOf (writeEvent u x) < h.idxOf (commitEvent u) := by
    intro u x hu hw
    have := cs_tl_idx (fun e => eventKind e = ecommit ∨ eventKind e = eabort) eventTxn h hTL (commitEvent u)
      (writeEvent u x) (hcm u hu) hw (Or.inl (h_commit_fields u).1)
      (by rw [(h_write_fields u x).2.1, (h_commit_fields u).2])
    refine lt_of_le_of_ne this ?_
    intro heq
    have := congrArg eventKind (cs_idxOf_inj h _ _ hw heq)
    rw [(h_write_fields u x).1, (h_commit_fields u).1] at this
    exact dk2 this
  have hbw : ∀ u x, writeEvent u x ∈ h → h.idxOf (beginEvent u) ≤ h.idxOf (writeEvent u x) := by
    intro u x hw
    have hb := cs_bf_idx (fun e => beginEvent (eventTxn e)) h hBF hn _ hw
    simp only [(h_write_fields u x).2.1] at hb
    exact hb.2
  have hch := fun x => cs_sel_eq h_history_rank_zero h_history_rank_keep h_history_rank_skip
    h_history_select_length h_history_select_entry h byCommit x
  have memCh : ∀ x e, e ∈ selectHistory h byCommit x ↔
      e ∈ h ∧ containsEvent h (commitEvent (eventTxn e)) = true := by
    intro x e
    rw [hch x, List.mem_filter]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨he, h1 | ⟨h1, -⟩ | ⟨h1, -⟩⟩
      · exact ⟨he, h1.2⟩
      · exact absurd h1.symm df1
      · exact absurd h1.symm df3
    · rintro ⟨he, hc⟩; exact ⟨he, Or.inl ⟨by trivial, hc⟩⟩
  have hchn : ∀ x, (selectHistory h byCommit x).Nodup := fun x => by rw [hch x]; exact hn.filter _
  have chOrder : ∀ x e f, e ∈ selectHistory h byCommit x → f ∈ selectHistory h byCommit x →
      (chooseIndex (selectHistory h byCommit x) e < chooseIndex (selectHistory h byCommit x) f ↔
        h.idxOf e < h.idxOf f) := by
    intro x e f he hf
    rw [cs_ci_lt_iff chooseIndex h_choose_index _ (hchn x) e f he hf]
    rw [hch x] at he hf ⊢
    exact cs_filter_order _ h hn e f he hf
  have inCh : ∀ x e, e ∈ selectHistory h byCommit x →
      containsEvent (selectHistory h byCommit x) e = true := fun x e he => (hC _ _).2 he
  have cmCh : ∀ x u, containsEvent h (commitEvent u) = true → commitEvent u ∈ selectHistory h byCommit x :=
    fun x u hu => (memCh x _).2 ⟨hcm u hu, by rw [(h_commit_fields u).2]; exact hu⟩
  have bgCh : ∀ x u, containsEvent h (commitEvent u) = true → beginEvent u ∈ selectHistory h byCommit x :=
    fun x u hu => (memCh x _).2 ⟨(hbeg u hu).1, by rw [(h_begin_fields u).2]; exact hu⟩
  let ψ : txn → ℤ := fun u => if inConflict u = true then (h.idxOf (commitEvent u) : ℤ) else (h.idxOf (beginEvent u) : ℤ)
  have hψc : ∀ u, containsEvent h (commitEvent u) = true → ψ u ≤ (h.idxOf (commitEvent u) : ℤ) := by
    intro u hu
    have := (hbeg u hu).2
    simp only [ψ]; split_ifs <;> omega
  have hψb : ∀ u, containsEvent h (commitEvent u) = true → (h.idxOf (beginEvent u) : ℤ) ≤ ψ u := by
    intro u hu
    have := (hbeg u hu).2
    simp only [ψ]; split_ifs <;> omega
  have edge : ∀ a b, containsEvent h (commitEvent a) = true → containsEvent h (commitEvent b) = true → ¬a = b →
      (∃ x,
          ((containsEvent (selectHistory h byCommit x) (writeEvent a x) = true ∧
              ¬chooseIndex (selectHistory h byCommit x) (writeEvent a x) = -1) ∧
            (containsEvent (selectHistory h byCommit x) (writeEvent b x) = true ∧
              ¬chooseIndex (selectHistory h byCommit x) (writeEvent b x) = -1) ∧
            (if containsEvent (selectHistory h byCommit x) (writeEvent a x) = true then
                chooseIndex (selectHistory h byCommit x) (writeEvent a x) else -1) <
              (if containsEvent (selectHistory h byCommit x) (writeEvent b x) = true then
                chooseIndex (selectHistory h byCommit x) (writeEvent b x) else -1)) ∨
          ((containsEvent (selectHistory h byCommit x) (writeEvent a x) = true ∧
              ¬chooseIndex (selectHistory h byCommit x) (writeEvent a x) = -1) ∧
            readKeys (selectHistory h byCommit x) b x = true ∧
            (if containsEvent (selectHistory h byCommit x) (commitEvent a) = true then
                chooseIndex (selectHistory h byCommit x) (commitEvent a) else -1) <
              (if containsEvent (selectHistory h byCommit x) (beginEvent b) = true then
                chooseIndex (selectHistory h byCommit x) (beginEvent b) else -1)) ∨
          (readKeys h a x = true ∧
            (containsEvent (selectHistory h byCommit x) (writeEvent b x) = true ∧
              ¬chooseIndex (selectHistory h byCommit x) (writeEvent b x) = -1) ∧
            (if containsEvent (selectHistory h byCommit x) (beginEvent a) = true then
                chooseIndex (selectHistory h byCommit x) (beginEvent a) else -1) <
              (if containsEvent (selectHistory h byCommit x) (commitEvent b) = true then
                chooseIndex (selectHistory h byCommit x) (commitEvent b) else -1))) →
      ψ a < ψ b := by
    intro a b ha hb hne ⟨x, hx⟩
    have hca := hψc a ha
    have hbb := hψb b hb
    rcases hx with ⟨⟨hwa, -⟩, ⟨hwb, -⟩, hlt⟩ | ⟨⟨hwa, -⟩, -, hlt⟩ | ⟨hrk, ⟨hwb, -⟩, hlt⟩
    · -- ww
      rw [if_pos hwa, if_pos hwb] at hlt
      have hwa' := (hC _ _).1 hwa
      have hwb' := (hC _ _).1 hwb
      rw [chOrder x _ _ hwa' hwb'] at hlt
      have hwah := ((memCh x _).1 hwa').1
      have hwbh := ((memCh x _).1 hwb').1
      rcases hF0 a b x hne (hnab a ha) (hnab b hb) ((hC h _).2 hwah) ((hC h _).2 hwbh) with ⟨-, h1⟩ | ⟨-, h2⟩
      · rw [cs_ci_lt_iff chooseIndex h_choose_index h hn _ _ (hcm a ha) (hbeg b hb).1] at h1
        omega
      · rw [cs_ci_lt_iff chooseIndex h_choose_index h hn _ _ (hcm b hb) (hbeg a ha).1] at h2
        have := hwc b x hb hwbh
        have := hbw a x hwah
        omega
    · -- wr
      rw [if_pos (inCh x _ (cmCh x a ha)), if_pos (inCh x _ (bgCh x b hb)),
        chOrder x _ _ (cmCh x a ha) (bgCh x b hb)] at hlt
      omega
    · -- rw
      rw [if_pos (inCh x _ (bgCh x a ha)), if_pos (inCh x _ (cmCh x b hb)),
        chOrder x _ _ (bgCh x a ha) (cmCh x b hb)] at hlt
      have hwb' := (hC _ _).1 hwb
      have hwbh := ((memCh x _).1 hwb').1
      by_cases hab : h.idxOf (commitEvent a) < h.idxOf (beginEvent b)
      · omega
      · have hne' : h.idxOf (commitEvent a) ≠ h.idxOf (beginEvent b) := by
          intro heq
          have := congrArg eventKind (cs_idxOf_inj h _ _ (hcm a ha) heq)
          rw [(h_commit_fields a).1, (h_begin_fields b).1] at this
          exact dk1 this.symm
        have hba : h.idxOf (beginEvent b) < h.idxOf (commitEvent a) := by omega
        have c1 : containsEvent h (commitEvent a) = true → chooseIndex h (beginEvent b) < chooseIndex h (commitEvent a) :=
          fun _ => (cs_ci_lt_iff chooseIndex h_choose_index h hn _ _ (hbeg b hb).1 (hcm a ha)).2 hba
        have c2 : containsEvent h (commitEvent b) = true → chooseIndex h (beginEvent a) < chooseIndex h (commitEvent b) :=
          fun _ => (cs_ci_lt_iff chooseIndex h_choose_index h hn _ _ (hbeg a ha).1 (hcm b hb)).2 hlt
        have hout := hF1o a b x hne (hnab a ha) (hnab b hb) hrk ((hC h _).2 hwbh) c1 c2
        have hin := hF1i a b x hne (hnab a ha) (hnab b hb) hrk ((hC h _).2 hwbh) c1 c2
        have hina : inConflict a = false := by
          cases hh : inConflict a
          · rfl
          · rw [hF2 a ha hh] at hout; exact absurd hout (by simp)
        simp only [ψ, hina, hin]
        simp
        omega
  have := cs_path_mono (fun a b => containsEvent h (commitEvent a) = true ∧ containsEvent h (commitEvent b) = true ∧
      ¬a = b ∧ ∃ x,
          ((containsEvent (selectHistory h byCommit x) (writeEvent a x) = true ∧
              ¬chooseIndex (selectHistory h byCommit x) (writeEvent a x) = -1) ∧
            (containsEvent (selectHistory h byCommit x) (writeEvent b x) = true ∧
              ¬chooseIndex (selectHistory h byCommit x) (writeEvent b x) = -1) ∧
            (if containsEvent (selectHistory h byCommit x) (writeEvent a x) = true then
                chooseIndex (selectHistory h byCommit x) (writeEvent a x) else -1) <
              (if containsEvent (selectHistory h byCommit x) (writeEvent b x) = true then
                chooseIndex (selectHistory h byCommit x) (writeEvent b x) else -1)) ∨
          ((containsEvent (selectHistory h byCommit x) (writeEvent a x) = true ∧
              ¬chooseIndex (selectHistory h byCommit x) (writeEvent a x) = -1) ∧
            readKeys (selectHistory h byCommit x) b x = true ∧
            (if containsEvent (selectHistory h byCommit x) (commitEvent a) = true then
                chooseIndex (selectHistory h byCommit x) (commitEvent a) else -1) <
              (if containsEvent (selectHistory h byCommit x) (beginEvent b) = true then
                chooseIndex (selectHistory h byCommit x) (beginEvent b) else -1)) ∨
          (readKeys h a x = true ∧
            (containsEvent (selectHistory h byCommit x) (writeEvent b x) = true ∧
              ¬chooseIndex (selectHistory h byCommit x) (writeEvent b x) = -1) ∧
            (if containsEvent (selectHistory h byCommit x) (beginEvent a) = true then
                chooseIndex (selectHistory h byCommit x) (beginEvent a) else -1) <
              (if containsEvent (selectHistory h byCommit x) (commitEvent b) = true then
                chooseIndex (selectHistory h byCommit x) (commitEvent b) else -1)))
    ψ (fun a b ⟨ha, hb, hne, hx⟩ => edge a b ha hb hne hx) p hp2 hpe
  rw [hp1, hpl] at this
  exact lt_irrefl _ this
end

-- lemma module CsWait
section
theorem cs_path_two {τ : Type} [Inhabited τ] (E : τ → τ → Prop) (a b : τ) (h : E a b) :
    ∃ p : List τ, 2 ≤ (p.length : ℤ) ∧ TLA.listNth p 1 = a ∧ TLA.listNth p (p.length : ℤ) = b ∧
      ∀ i : ℤ, 1 ≤ i → i < (p.length : ℤ) → E (TLA.listNth p i) (TLA.listNth p (i + 1)) := by
  have e1 : TLA.listNth [a, b] 1 = a := rfl
  have e2 : TLA.listNth [a, b] (1 + 1) = b := rfl
  refine ⟨[a, b], by simp, e1, e2, ?_⟩
  intro i h1 h2
  have : i = 1 := by simp at h2; omega
  subst this
  rw [e1, e2]; exact h

theorem cs_path_snoc {τ : Type} [Inhabited τ] (E : τ → τ → Prop) (a b c : τ)
    (hp : ∃ p : List τ, 2 ≤ (p.length : ℤ) ∧ TLA.listNth p 1 = a ∧ TLA.listNth p (p.length : ℤ) = b ∧
      ∀ i : ℤ, 1 ≤ i → i < (p.length : ℤ) → E (TLA.listNth p i) (TLA.listNth p (i + 1)))
    (he : E b c) :
    ∃ p : List τ, 2 ≤ (p.length : ℤ) ∧ TLA.listNth p 1 = a ∧ TLA.listNth p (p.length : ℤ) = c ∧
      ∀ i : ℤ, 1 ≤ i → i < (p.length : ℤ) → E (TLA.listNth p i) (TLA.listNth p (i + 1)) := by
  obtain ⟨p, h2, h1, hl, he'⟩ := hp
  refine ⟨p ++ [c], by simp; omega, ?_, ?_, ?_⟩
  · rw [cs_listNth_append_left p [c] 1 le_rfl (by omega)]; exact h1
  · simp only [List.length_append, List.length_singleton]
    push_cast
    exact cs_listNth_append_last p c
  · intro i hi1 hi2
    simp only [List.length_append, List.length_singleton] at hi2
    push_cast at hi2
    by_cases hil : i < (p.length : ℤ)
    · rw [cs_listNth_append_left p [c] i hi1 (by omega), cs_listNth_append_left p [c] (i + 1) (by omega) (by omega)]
      exact he' i hi1 hil
    · have : i = (p.length : ℤ) := by omega
      subst this
      rw [cs_listNth_append_left p [c] _ hi1 le_rfl, hl, cs_listNth_append_last p c]
      exact he

theorem cs_first_exit {τ : Type} [Inhabited τ] (S : τ → Bool) (p : List τ) (h2 : 2 ≤ (p.length : ℤ))
    (h1 : S (TLA.listNth p 1) = true) (hl : S (TLA.listNth p (p.length : ℤ)) = false) :
    ∃ i : ℤ, 1 ≤ i ∧ i < (p.length : ℤ) ∧ S (TLA.listNth p i) = true ∧ S (TLA.listNth p (i + 1)) = false := by
  by_contra H
  have step : ∀ i : ℤ, 1 ≤ i → i < (p.length : ℤ) → S (TLA.listNth p i) = true →
      S (TLA.listNth p (i + 1)) = true := by
    intro i hi1 hi2 hs
    cases h : S (TLA.listNth p (i + 1))
    · exact absurd ⟨i, hi1, hi2, hs, h⟩ H
    · rfl
  have all : ∀ n : ℕ, (n : ℤ) + 1 ≤ (p.length : ℤ) → S (TLA.listNth p ((n : ℤ) + 1)) = true := by
    intro n
    induction n with
    | zero => intro _; simpa using h1
    | succ n ih =>
      intro hn
      have := step ((n : ℤ) + 1) (by omega) (by push_cast at hn; omega) (ih (by push_cast at hn; omega))
      have e : ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 1 + 1 := by push_cast; omega
      rw [e]; exact this
  have := all (p.length - 1) (by omega)
  have e : ((p.length - 1 : ℕ) : ℤ) + 1 = (p.length : ℤ) := by omega
  rw [e, hl] at this
  exact absurd this (by simp)

/- New wait edge `t → holder of k` with no cycle through `t`: deadlock freedom survives. -/
open Classical in
theorem cs_dl_wait {txn key : Type} [Inhabited txn]
    (holds : txn → key → Bool) (hw : txn → Bool) (wk : txn → key) (hw' : txn → Bool) (wk' : txn → key)
    (A : txn → Prop) (O : key → Finset txn) (ch : Finset txn → txn) (reach : txn → txn → Bool)
    (t : txn) (k : key)
    (hreach : ∀ a b, reach a b = true ↔ ∃ p : List txn, 2 ≤ (p.length : ℤ) ∧ TLA.listNth p 1 = a ∧
      TLA.listNth p (p.length : ℤ) = b ∧
      ∀ i : ℤ, 1 ≤ i → i < (p.length : ℤ) → A (TLA.listNth p i) ∧
        if TLA.listNth p i = t then TLA.listNth p (i + 1) ∈ O k ∧ TLA.listNth p (i + 1) = ch (O k)
        else hw (TLA.listNth p i) = true ∧ TLA.listNth p (i + 1) ∈ O (wk (TLA.listNth p i)) ∧
          TLA.listNth p (i + 1) = ch (O (wk (TLA.listNth p i))))
    (hdl : ∀ (S : txn → Bool) (x : txn), S x = true → ∃ t1, S t1 = true ∧
      ∀ u, S u = true → hw t1 = true → holds u (wk t1) = false)
    (huniq : ∀ u v j, holds u j = true → holds v j = true → u = v)
    (hact : ∀ u j, holds u j = true → A u)
    (hlw : ∀ u, hw u = true → A u)
    (hO : ∀ j u, u ∈ O j ↔ A u ∧ holds u j = true)
    (hch : ∀ s : Finset txn, ∀ x ∈ s, ch s ∈ s)
    (hAt : A t)
    (hw'1 : ∀ a, hw' a = true → a = t ∨ hw a = true)
    (hwk't : wk' t = k)
    (hwk'o : ∀ a, a ≠ t → hw a = true → wk' a = wk a)
    (hnc : reach t t = false)
    (S : txn → Bool) :
    ∀ x, S x = true → ∃ t1, S t1 = true ∧ ∀ u, S u = true → hw' t1 = true → holds u (wk' t1) = false := by
  have edge : ∀ a y, A a → (a = t → holds y k = true) → (a ≠ t → hw a = true ∧ holds y (wk a) = true) →
      (A a ∧ if a = t then y ∈ O k ∧ y = ch (O k) else hw a = true ∧ y ∈ O (wk a) ∧ y = ch (O (wk a))) := by
    intro a y ha h1 h2
    refine ⟨ha, ?_⟩
    split_ifs with hat
    · have hy := h1 hat
      have hyO : y ∈ O k := (hO k y).2 ⟨hact y k hy, hy⟩
      exact ⟨hyO, huniq _ _ k hy ((hO k _).1 (hch (O k) y hyO)).2⟩
    · obtain ⟨hwa, hy⟩ := h2 hat
      have hyO : y ∈ O (wk a) := (hO _ y).2 ⟨hact y _ hy, hy⟩
      exact ⟨hwa, hyO, huniq _ _ _ hy ((hO _ _).1 (hch _ y hyO)).2⟩
  intro x hx
  by_cases hB : S t = true ∧ ∃ o, S o = true ∧ holds o k = true
  · obtain ⟨hSt, o, hSo, hok⟩ := hB
    have hS3o : (S o && reach t o) = true := by
      rw [Bool.and_eq_true]
      exact ⟨hSo, (hreach t o).2 (cs_path_two (fun a y => A a ∧ if a = t then y ∈ O k ∧ y = ch (O k)
        else hw a = true ∧ y ∈ O (wk a) ∧ y = ch (O (wk a))) t o
        (edge t o hAt (fun _ => hok) (fun h => absurd rfl h)))⟩
    obtain ⟨t3, ht3, hmin⟩ := hdl (fun u => S u && reach t u) o hS3o
    rw [Bool.and_eq_true] at ht3
    obtain ⟨hSt3, hr3⟩ := ht3
    have ht3t : t3 ≠ t := by intro h; rw [h] at hr3; rw [hr3] at hnc; exact absurd hnc (by simp)
    refine ⟨t3, hSt3, fun u hu hw1 => ?_⟩
    have hw3 : hw t3 = true := (hw'1 t3 hw1).resolve_left ht3t
    rw [hwk'o t3 ht3t hw3]
    cases hh : holds u (wk t3)
    · rfl
    · exfalso
      have hr : reach t u = true := (hreach t u).2 (cs_path_snoc (fun a y => A a ∧ if a = t then y ∈ O k ∧ y = ch (O k)
        else hw a = true ∧ y ∈ O (wk a) ∧ y = ch (O (wk a))) t t3 u ((hreach t t3).1 hr3)
        (edge t3 u (hlw t3 hw3) (fun h => absurd h ht3t) (fun _ => ⟨hw3, hh⟩)))
      have := hmin u (by rw [Bool.and_eq_true]; exact ⟨hu, hr⟩) hw3
      rw [hh] at this; exact absurd this (by simp)
  · obtain ⟨t1, ht1, hmin⟩ := hdl S x hx
    refine ⟨t1, ht1, fun u hu hw1 => ?_⟩
    by_cases ht1t : t1 = t
    · rw [ht1t, hwk't]
      rw [ht1t] at ht1
      cases hh : holds u k
      · rfl
      · exact absurd ⟨ht1, u, hu, hh⟩ hB
    · have hw3 : hw t1 = true := (hw'1 t1 hw1).resolve_left ht1t
      rw [hwk'o t1 ht1t hw3]
      exact hmin u hu hw3

/- Deadlock prevention aborting `ta ≠ t` on the cycle through `t`: deadlock freedom survives. -/
open Classical in
theorem cs_dl_abort_other {txn key : Type} [Inhabited txn]
    (holds holds' : txn → key → Bool) (hw hw' : txn → Bool) (wk wk' : txn → key)
    (A : txn → Prop) (O : key → Finset txn) (ch : Finset txn → txn)
    (t ta : txn) (k : key)
    (hpath : ∃ p : List txn, 2 ≤ (p.length : ℤ) ∧ TLA.listNth p 1 = t ∧ TLA.listNth p (p.length : ℤ) = ta ∧
      ∀ i : ℤ, 1 ≤ i → i < (p.length : ℤ) → A (TLA.listNth p i) ∧
        if TLA.listNth p i = t then TLA.listNth p (i + 1) ∈ O k ∧ TLA.listNth p (i + 1) = ch (O k)
        else hw (TLA.listNth p i) = true ∧ TLA.listNth p (i + 1) ∈ O (wk (TLA.listNth p i)) ∧
          TLA.listNth p (i + 1) = ch (O (wk (TLA.listNth p i))))
    (hdl : ∀ (S : txn → Bool) (x : txn), S x = true → ∃ t1, S t1 = true ∧
      ∀ u, S u = true → hw t1 = true → holds u (wk t1) = false)
    (huniq : ∀ u v j, holds u j = true → holds v j = true → u = v)
    (hO : ∀ j u, u ∈ O j ↔ A u ∧ holds u j = true)
    (hw'1 : ∀ a, hw' a = true → (a = t ∨ hw a = true) ∧ a ≠ ta)
    (hwk't : wk' t = k)
    (hwk'o : ∀ a, a ≠ t → a ≠ ta → hw a = true → wk' a = wk a)
    (hl' : ∀ u j, holds' u j = true → holds u j = true)
    (S : txn → Bool) :
    ∀ x, S x = true → ∃ t1, S t1 = true ∧ ∀ u, S u = true → hw' t1 = true → holds' u (wk' t1) = false := by
  intro x hx
  by_cases hSa : S ta = true
  · refine ⟨ta, hSa, fun u _ hw1 => ?_⟩
    exact absurd rfl (hw'1 ta hw1).2
  · by_cases hSt : S t = true
    · obtain ⟨p, hp2, hp1, hpl, hpe⟩ := hpath
      obtain ⟨i, hi1, hi2, hsi, hsi1⟩ := cs_first_exit S p hp2 (by rw [hp1]; exact hSt)
        (by rw [hpl]; simpa using hSa)
      refine ⟨TLA.listNth p i, hsi, fun u hu hw1 => ?_⟩
      cases hh : holds' u (wk' (TLA.listNth p i))
      · rfl
      · exfalso
        have hh1 := hl' _ _ hh
        obtain ⟨-, hedge⟩ := hpe i hi1 hi2
        split_ifs at hedge with hpt
        · rw [hpt, hwk't] at hh1
          have := huniq u _ k hh1 ((hO k _).1 hedge.1).2
          rw [this] at hu; rw [hu] at hsi1; exact absurd hsi1 (by simp)
        · obtain ⟨hw2, hne⟩ := hw'1 _ hw1
          rw [hwk'o _ hpt hne hedge.1] at hh1
          have := huniq u _ _ hh1 ((hO _ _).1 hedge.2.1).2
          rw [this] at hu; rw [hu] at hsi1; exact absurd hsi1 (by simp)
    · obtain ⟨t1, ht1, hmin⟩ := hdl S x hx
      refine ⟨t1, ht1, fun u hu hw1 => ?_⟩
      have ht1t : t1 ≠ t := fun h => by rw [h] at ht1; exact hSt ht1
      obtain ⟨hw2, hne⟩ := hw'1 _ hw1
      have hw3 : hw t1 = true := hw2.resolve_left ht1t
      rw [hwk'o _ ht1t hne hw3]
      cases hh : holds' u (wk t1)
      · rfl
      · have := hl' _ _ hh
        rw [hmin u hu hw3] at this; exact absurd this (by simp)
end

invariant [CsInj]
  ∀ i : Int, 1 ≤ i → i ≤ TSeq.len history → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len history →
    TSeq.nth history i = TSeq.nth history j → i = j

invariant [CsBegFirst]
  ∀ i : Int, 1 ≤ i → i ≤ TSeq.len history →
    ∃ j : Int, 1 ≤ j ∧ j ≤ i ∧ TSeq.nth history j = beginEvent (eventTxn (TSeq.nth history i))

invariant [CsTermLast]
  ∀ i : Int, 1 ≤ i → i ≤ TSeq.len history → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len history →
    (eventKind (TSeq.nth history i) = ecommit ∨ eventKind (TSeq.nth history i) = eabort) →
    eventTxn (TSeq.nth history j) = eventTxn (TSeq.nth history i) → j ≤ i

-- CsLX, split: each clause below is one conjunct of the source clause (↔ as two implications).
invariant [CsLX_active]
  ∀ (t : txn) (k : key), holdingXLocks t k → active history t

invariant [CsLX_write]
  ∀ (t : txn) (k : key), holdingXLocks t k → writeKeys history t k

invariant [CsLX_hold]
  ∀ (t : txn) (k : key), active history t → writeKeys history t k → holdingXLocks t k

invariant [CsLW]
  ∀ t : txn, hasWait waits t → active history t

-- CsLS, split: each clause below is one conjunct of the source clause (↔ as two implications).
invariant [CsLS_live]
  ∀ (t : txn) (k : key), holdingSIREADlocks t k → ¬ aborted history t

invariant [CsLS_read]
  ∀ (t : txn) (k : key), holdingSIREADlocks t k → readKeys history t k

invariant [CsLS_hold]
  ∀ (t : txn) (k : key), ¬ aborted history t → readKeys history t k → holdingSIREADlocks t k

invariant [CsLF]
  ∀ (t c : txn), committed history c → hasWait waits t → writeKeys history c (waitKey waits t) →
    chooseIndex history (commitEvent c) < chooseIndex history (beginEvent t)

invariant [CsF0]
  ∀ (a b : txn) (k : key), a ≠ b → ¬ aborted history a → ¬ aborted history b →
    writeKeys history a k → writeKeys history b k →
    (committed history a ∧ chooseIndex history (commitEvent a) < chooseIndex history (beginEvent b)) ∨
    (committed history b ∧ chooseIndex history (commitEvent b) < chooseIndex history (beginEvent a))

-- CsF1, split: each clause below is one conjunct of the source clause.
invariant [CsF1_out]
  ∀ (r w : txn) (k : key), r ≠ w → ¬ aborted history r → ¬ aborted history w →
    readKeys history r k → writeKeys history w k →
    (committed history r → chooseIndex history (beginEvent w) < chooseIndex history (commitEvent r)) →
    (committed history w → chooseIndex history (beginEvent r) < chooseIndex history (commitEvent w)) →
    outConflict r

invariant [CsF1_in]
  ∀ (r w : txn) (k : key), r ≠ w → ¬ aborted history r → ¬ aborted history w →
    readKeys history r k → writeKeys history w k →
    (committed history r → chooseIndex history (beginEvent w) < chooseIndex history (commitEvent r)) →
    (committed history w → chooseIndex history (beginEvent r) < chooseIndex history (commitEvent w)) →
    inConflict w

invariant [CsF2]
  ∀ t : txn, committed history t → ¬ (inConflict t ∧ outConflict t)

invariant [CsDL]
  ∀ S : txn → Bool, (∃ t : txn, S t = true) →
    ∃ t : txn, S t = true ∧ ∀ u : txn, S u = true → ¬ (hasWait waits t ∧ holdingXLocks u (waitKey waits t))

-- The model's safety property, derived in one state: the potential
-- psi(T) = (if inConflict T then commit index else begin index) strictly
-- increases along every MVSG edge (ww/wr edges: commit(T1) < begin(T2) via CsF0;
-- rw edges: concurrent ones give outConflict T1 and inConflict T2 via CsF1, and
-- CsF2 excludes inConflict T1), so no path returns to its start.
derive [CahillSerializable] from [CsInj, CsBegFirst, CsTermLast, CsF0, CsF1_out, CsF1_in, CsF2]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem Begin_CsBegFirst (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Begin.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsBegFirst ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsBegFirst] (assumptions := [begin_fields])
  intro _
  have hs : ∀ e ∈ [th.beginEvent t], th.beginEvent (th.eventTxn e) ∈ st.history ∨ th.beginEvent (th.eventTxn e) = e := by
    intro e he
    simp only [List.mem_singleton] at he
    rw [he, (h_begin_fields t).2]
    exact Or.inr rfl
  intro i hi1 hi2
  exact cs_bf_append (fun e => th.beginEvent (th.eventTxn e)) st.history [th.beginEvent t] h_CsBegFirst hs i hi1 (by simpa using hi2)

@[veil]
theorem Begin_CsF1_out (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Begin.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsF1_out ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsF1_out] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index_ext, begin_fields, commit_fields, write_fields, read_fields])
  intro hnaf r w k hne har haw hrk hwk hc1 hc2
  have kb := h_begin_fields t
  have hbt : ∀ e ∈ st.history, th.eventTxn e ≠ t := by
    intro e he heq
    have := (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).2 ⟨e, he, heq⟩
    simp [this] at hnaf
  have nb_r : ebegin ≠ eread := by grind
  have nb_w : ebegin ≠ ewrite := by grind
  have nb_c : ebegin ≠ ecommit := by grind
  have nb_a : ebegin ≠ eabort := by grind
  have eRK : ∀ u j, th.readKeys (st.history ++ [th.beginEvent t]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp at hx; subst hx; rw [kb.1] at h1; exact absurd h1 nb_r)
  have eAb : ∀ u, th.aborted (st.history ++ [th.beginEvent t]) u = th.aborted st.history u := fun u =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx h1; simp at hx; subst hx; rw [kb.1] at h1; exact absurd h1 nb_a)
  have eW : ∀ u j, th.containsEvent (st.history ++ [th.beginEvent t]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kb.1 (Ne.symm nb_w)))
  have eC : ∀ u, th.containsEvent (st.history ++ [th.beginEvent t]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kb.1 (Ne.symm nb_c)))
  have eCIc : ∀ u, th.chooseIndex (st.history ++ [th.beginEvent t]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kb.1 (Ne.symm nb_c)))
  have eCIb : ∀ u, u ≠ t → th.chooseIndex (st.history ++ [th.beginEvent t]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u hu =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_txn th.eventTxn _ _ _ _ (h_begin_fields u).2 kb.2 hu))
  simp only [eAb, eRK, eW, eC, eCIc] at har haw hrk hwk hc1 hc2
  have hwt : w ≠ t := by
    intro hw
    have hwm := (cs_contains_iff th.containsEvent h_contains_event _ _).1 hwk
    exact hbt _ hwm (by rw [(h_write_fields w k).2.1, hw])
  have hrt : r ≠ t := by
    intro hr
    obtain ⟨e, he, h1, h2, h3⟩ := (cs_readKeys_iff th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ _).1 hrk
    exact hbt _ he (by rw [h2, hr])
  simp only [eCIb w hwt, eCIb r hrt] at hc1 hc2
  exact h_CsF1_out r w k hne har haw hrk hwk hc1 hc2

@[veil]
theorem Begin_CsF1_in (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Begin.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsF1_in ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsF1_in] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index_ext, begin_fields, commit_fields, write_fields, read_fields])
  intro hnaf r w k hne har haw hrk hwk hc1 hc2
  have kb := h_begin_fields t
  have hbt : ∀ e ∈ st.history, th.eventTxn e ≠ t := by
    intro e he heq
    have := (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).2 ⟨e, he, heq⟩
    simp [this] at hnaf
  have nb_r : ebegin ≠ eread := by grind
  have nb_w : ebegin ≠ ewrite := by grind
  have nb_c : ebegin ≠ ecommit := by grind
  have nb_a : ebegin ≠ eabort := by grind
  have eRK : ∀ u j, th.readKeys (st.history ++ [th.beginEvent t]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp at hx; subst hx; rw [kb.1] at h1; exact absurd h1 nb_r)
  have eAb : ∀ u, th.aborted (st.history ++ [th.beginEvent t]) u = th.aborted st.history u := fun u =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx h1; simp at hx; subst hx; rw [kb.1] at h1; exact absurd h1 nb_a)
  have eW : ∀ u j, th.containsEvent (st.history ++ [th.beginEvent t]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kb.1 (Ne.symm nb_w)))
  have eC : ∀ u, th.containsEvent (st.history ++ [th.beginEvent t]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kb.1 (Ne.symm nb_c)))
  have eCIc : ∀ u, th.chooseIndex (st.history ++ [th.beginEvent t]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kb.1 (Ne.symm nb_c)))
  have eCIb : ∀ u, u ≠ t → th.chooseIndex (st.history ++ [th.beginEvent t]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u hu =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_txn th.eventTxn _ _ _ _ (h_begin_fields u).2 kb.2 hu))
  simp only [eAb, eRK, eW, eC, eCIc] at har haw hrk hwk hc1 hc2
  have hwt : w ≠ t := by
    intro hw
    have hwm := (cs_contains_iff th.containsEvent h_contains_event _ _).1 hwk
    exact hbt _ hwm (by rw [(h_write_fields w k).2.1, hw])
  have hrt : r ≠ t := by
    intro hr
    obtain ⟨e, he, h1, h2, h3⟩ := (cs_readKeys_iff th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ _).1 hrk
    exact hbt _ he (by rw [h2, hr])
  simp only [eCIb w hwt, eCIb r hrt] at hc1 hc2
  exact h_CsF1_in r w k hne har haw hrk hwk hc1 hc2

@[veil]
theorem ChooseToAbort_CsDL (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ChooseToAbort.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
          event_inhabited (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsDL ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsDL] (assumptions := [release_locks, wait_clear_domain, wait_clear_data])
  intro _ _ _ _ x0 hx0
  obtain ⟨t1, ht1, hmin⟩ := h_CsDL _ x0 hx0
  refine ⟨t1, ht1, fun u hu hw => ?_⟩
  have hw' := (h_wait_clear_domain _ _ _).1 hw
  rw [h_wait_clear_data _ _ _ hw'.1 hw'.2]
  have h0 := hmin u hu hw'.1
  cases h : th.locksHold (th.releaseLocks st.locks t) u (th.waitKey st.waits t1)
  · rfl
  · have := ((h_release_locks _ _ _ _).1 h).1
    rw [h0] at this; exact absurd this (by simp)

@[veil]
theorem ChooseToAbort_CsF1_out (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ChooseToAbort.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
          event_inhabited (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsF1_out ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsF1_out] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index_ext, abort_fields, begin_fields, commit_fields, write_fields])
  intro haf hnc hna hnw
  have ka := h_abort_fields t AbortReason.voluntary
  have na_r : eabort ≠ eread := by grind
  have na_w : eabort ≠ ewrite := by grind
  have na_c : eabort ≠ ecommit := by grind
  have na_b : eabort ≠ ebegin := by grind
  have eRK : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.voluntary]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp at hx; subst hx; rw [ka.1] at h1; exact absurd h1 na_r)
  have eW : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.voluntary]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 ka.1 (Ne.symm na_w)))
  have eC : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.voluntary]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 ka.1 (Ne.symm na_c)))
  have eCIc : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.voluntary]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 ka.1 (Ne.symm na_c)))
  have eCIb : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.voluntary]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 ka.1 (Ne.symm na_b)))
  have fAb : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.voluntary]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb : th.aborted (st.history ++ [th.abortEvent t AbortReason.voluntary]) t = true :=
    (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ka.1, ka.2.1⟩
  have nAbt : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.voluntary]) u = false → t ≠ u := by
    intro u hu htu; subst htu; rw [tAb] at hu; exact absurd hu (by simp)
  intro r w k hne har haw hrk hwk hc1 hc2
  have hrt := nAbt r har
  simp only [eRK, eW, eC, eCIc, eCIb] at hrk hwk hc1 hc2
  exact ⟨hrt, h_CsF1_out r w k hne (fAb r har) (fAb w haw) hrk hwk hc1 hc2⟩

@[veil]
theorem ChooseToAbort_CsBegFirst (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ChooseToAbort.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
          event_inhabited (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsBegFirst ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsBegFirst] (assumptions := [active_or_finalized, abort_fields])
  intro haf hnc hna hnw
  have ka := h_abort_fields t AbortReason.voluntary
  obtain ⟨e, he, het⟩ := (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).1 haf
  obtain ⟨i, hi1, hi2, hie⟩ := (cs_listNth_exists_iff st.history (· = e)).2 ⟨e, he, rfl⟩
  obtain ⟨j, hj1, hj2, hj⟩ := h_CsBegFirst i hi1 hi2
  have hbm : th.beginEvent t ∈ st.history := by
    rw [← het, ← hie, ← hj]; exact cs_listNth_mem st.history j hj1 (by omega)
  have hs : ∀ x ∈ [th.abortEvent t AbortReason.voluntary], th.beginEvent (th.eventTxn x) ∈ st.history ∨ th.beginEvent (th.eventTxn x) = x := by
    intro x hx
    simp only [List.mem_singleton] at hx
    rw [hx, ka.2.1]
    exact Or.inl hbm
  intro i hi1 hi2
  exact cs_bf_append (fun e => th.beginEvent (th.eventTxn e)) st.history _ h_CsBegFirst hs i hi1 (by simpa using hi2)

@[veil]
theorem ChooseToAbort_CsF0 (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@ChooseToAbort.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
          event_inhabited (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsF0 ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsF0] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index_ext, abort_fields, begin_fields, commit_fields, write_fields])
  intro haf hnc hna hnw
  have ka := h_abort_fields t AbortReason.voluntary
  have na_r : eabort ≠ eread := by grind
  have na_w : eabort ≠ ewrite := by grind
  have na_c : eabort ≠ ecommit := by grind
  have na_b : eabort ≠ ebegin := by grind
  have eRK : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.voluntary]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp at hx; subst hx; rw [ka.1] at h1; exact absurd h1 na_r)
  have eW : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.voluntary]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 ka.1 (Ne.symm na_w)))
  have eC : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.voluntary]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 ka.1 (Ne.symm na_c)))
  have eCIc : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.voluntary]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 ka.1 (Ne.symm na_c)))
  have eCIb : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.voluntary]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 ka.1 (Ne.symm na_b)))
  have fAb : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.voluntary]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb : th.aborted (st.history ++ [th.abortEvent t AbortReason.voluntary]) t = true :=
    (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ka.1, ka.2.1⟩
  have nAbt : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.voluntary]) u = false → t ≠ u := by
    intro u hu htu; subst htu; rw [tAb] at hu; exact absurd hu (by simp)
  intro a b k hne haa hab hwa hwb
  simp only [eW, eC, eCIc, eCIb] at hwa hwb ⊢
  exact h_CsF0 a b k hne (fAb a haa) (fAb b hab) hwa hwb

@[veil]
theorem FinishBlockedWrite_CsBegFirst (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ]
    [FinishBlockedWrite_dec_0 :
      veil_delta%
        @CahillSSI.FinishBlockedWrite._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep]
    [helperWriteCanAcquireXLock_dec_0 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [helperWriteCanAcquireXLock_dec_1 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_1 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@FinishBlockedWrite.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
          event_inhabited (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub FinishBlockedWrite_dec_0
          helperWriteCanAcquireXLock_dec_0 helperWriteCanAcquireXLock_dec_1 t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsBegFirst ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsBegFirst, CsLW] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields])
  intro hw hnl
  obtain ⟨haf, hnc, hna⟩ := h_CsLW t hw
  have kX_W : th.eventKind (th.writeEvent t (th.waitKey st.waits t)) = ewrite := (h_write_fields t (th.waitKey st.waits t)).1
  have tX_W := (h_write_fields t (th.waitKey st.waits t)).2.1
  have n_W_ebegin : ewrite ≠ ebegin := by grind
  have n_W_ecommit : ewrite ≠ ecommit := by grind
  have n_W_eabort : ewrite ≠ eabort := by grind
  have n_W_eread : ewrite ≠ eread := by grind
  have eRK_W : ∀ u j, th.readKeys (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_W] at h1; exact absurd h1 n_W_eread)
  have eAb_W : ∀ u, th.aborted (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) u = th.aborted st.history u := fun u =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_W] at h1; exact absurd h1 n_W_eabort)
  have fAb_W : ∀ u, th.aborted (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_W : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_W : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_W : ∀ e, th.containsEvent (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_W : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eC_W : ∀ u, th.containsEvent (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_W (Ne.symm n_W_ecommit)))
  have eCIc_W : ∀ u, th.chooseIndex (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_W (Ne.symm n_W_ecommit)))
  have eB_W : ∀ u, th.containsEvent (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_W (Ne.symm n_W_ebegin)))
  have eCIb_W : ∀ u, th.chooseIndex (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_W (Ne.symm n_W_ebegin)))
  have hWr_W : ∀ u j, th.containsEvent (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) (th.writeEvent u j) = true → th.containsEvent st.history (th.writeEvent u j) = true ∨ th.writeEvent u j = th.writeEvent t (th.waitKey st.waits t) := by
    intro u j hu
    have := (cs_contains_iff th.containsEvent h_contains_event _ _).1 hu
    rcases List.mem_append.1 this with h | h
    · exact Or.inl ((cs_contains_iff th.containsEvent h_contains_event _ _).2 h)
    · exact Or.inr (List.mem_singleton.1 h)
  have kX_A : th.eventKind (th.abortEvent t AbortReason.writeSSI) = eabort := (h_abort_fields t AbortReason.writeSSI).1
  have tX_A := (h_abort_fields t AbortReason.writeSSI).2.1
  have n_A_ebegin : eabort ≠ ebegin := by grind
  have n_A_ecommit : eabort ≠ ecommit := by grind
  have n_A_eread : eabort ≠ eread := by grind
  have n_A_ewrite : eabort ≠ ewrite := by grind
  have eRK_A : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_A] at h1; exact absurd h1 n_A_eread)
  have fAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_A : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_A : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_A : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_A : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_A : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_A (Ne.symm n_A_ewrite)))
  have eC_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
  have eCIc_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
  have eB_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
  have eCIb_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
  have nAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.writeSSI) ≠ u := by
    intro u hu htu
    have : th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_A, htu⟩
    rw [hu] at this; exact absurd this (by simp)
  have hbm : th.beginEvent t ∈ st.history := by
    obtain ⟨e, he, het⟩ := (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).1 haf
    have := cs_bf_mem (fun e => th.beginEvent (th.eventTxn e)) st.history h_CsBegFirst e he
    simpa [het] using this
  have hbt : th.containsEvent st.history (th.beginEvent t) = true :=
    (cs_contains_iff th.containsEvent h_contains_event _ _).2 hbm
  refine ⟨fun hno => ?g1, fun x0 hx0 hh0 hc0 => ⟨fun hnm => ?g2, fun x1 hx1 hh1 hc1 hci1 => ?g3⟩⟩
  case g1 =>
    exact cs_bf_append_single (fun e => th.beginEvent (th.eventTxn e)) st.history _ h_CsBegFirst (Or.inl (by rw [tX_W]; exact hbm))
  case g2 =>
    exact cs_bf_append_single (fun e => th.beginEvent (th.eventTxn e)) st.history _ h_CsBegFirst (Or.inl (by rw [tX_W]; exact hbm))
  case g3 =>
    exact cs_bf_append_single (fun e => th.beginEvent (th.eventTxn e)) st.history _ h_CsBegFirst (Or.inl (by rw [tX_A]; exact hbm))

@[veil]
theorem FinishBlockedWrite_CsLF (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ]
    [FinishBlockedWrite_dec_0 :
      veil_delta%
        @CahillSSI.FinishBlockedWrite._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep]
    [helperWriteCanAcquireXLock_dec_0 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [helperWriteCanAcquireXLock_dec_1 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_1 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@FinishBlockedWrite.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
          event_inhabited (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub FinishBlockedWrite_dec_0
          helperWriteCanAcquireXLock_dec_0 helperWriteCanAcquireXLock_dec_1 t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsLF ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsLF, CsLW] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, wait_clear_domain, wait_clear_data, grant_lock, release_locks])
  intro hw hnl
  obtain ⟨haf, hnc, hna⟩ := h_CsLW t hw
  have kX_W : th.eventKind (th.writeEvent t (th.waitKey st.waits t)) = ewrite := (h_write_fields t (th.waitKey st.waits t)).1
  have tX_W := (h_write_fields t (th.waitKey st.waits t)).2.1
  have n_W_ebegin : ewrite ≠ ebegin := by grind
  have n_W_ecommit : ewrite ≠ ecommit := by grind
  have n_W_eabort : ewrite ≠ eabort := by grind
  have n_W_eread : ewrite ≠ eread := by grind
  have eRK_W : ∀ u j, th.readKeys (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_W] at h1; exact absurd h1 n_W_eread)
  have eAb_W : ∀ u, th.aborted (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) u = th.aborted st.history u := fun u =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_W] at h1; exact absurd h1 n_W_eabort)
  have fAb_W : ∀ u, th.aborted (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_W : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_W : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_W : ∀ e, th.containsEvent (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_W : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eC_W : ∀ u, th.containsEvent (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_W (Ne.symm n_W_ecommit)))
  have eCIc_W : ∀ u, th.chooseIndex (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_W (Ne.symm n_W_ecommit)))
  have eB_W : ∀ u, th.containsEvent (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_W (Ne.symm n_W_ebegin)))
  have eCIb_W : ∀ u, th.chooseIndex (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_W (Ne.symm n_W_ebegin)))
  have hWr_W : ∀ u j, th.containsEvent (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) (th.writeEvent u j) = true → th.containsEvent st.history (th.writeEvent u j) = true ∨ th.writeEvent u j = th.writeEvent t (th.waitKey st.waits t) := by
    intro u j hu
    have := (cs_contains_iff th.containsEvent h_contains_event _ _).1 hu
    rcases List.mem_append.1 this with h | h
    · exact Or.inl ((cs_contains_iff th.containsEvent h_contains_event _ _).2 h)
    · exact Or.inr (List.mem_singleton.1 h)
  have kX_A : th.eventKind (th.abortEvent t AbortReason.writeSSI) = eabort := (h_abort_fields t AbortReason.writeSSI).1
  have tX_A := (h_abort_fields t AbortReason.writeSSI).2.1
  have n_A_ebegin : eabort ≠ ebegin := by grind
  have n_A_ecommit : eabort ≠ ecommit := by grind
  have n_A_eread : eabort ≠ eread := by grind
  have n_A_ewrite : eabort ≠ ewrite := by grind
  have eRK_A : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_A] at h1; exact absurd h1 n_A_eread)
  have fAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_A : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_A : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_A : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_A : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_A : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_A (Ne.symm n_A_ewrite)))
  have eC_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
  have eCIc_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
  have eB_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
  have eCIb_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
  have nAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.writeSSI) ≠ u := by
    intro u hu htu
    have : th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_A, htu⟩
    rw [hu] at this; exact absurd this (by simp)
  refine ⟨fun hno => ?g1, fun x0 hx0 hh0 hc0 => ⟨fun hnm => ?g2, fun x1 hx1 hh1 hc1 hci1 => ?g3⟩⟩
  case g1 =>
    intro u c hc hwu hwc
    have hwu' := (h_wait_clear_domain _ _ _).1 hwu
    rw [h_wait_clear_data _ _ _ hwu'.1 hwu'.2] at hwc
    rw [eC_W] at hc
    rw [eCIc_W, eCIb_W]
    rcases hWr_W _ _ hwc with hwc' | hwc'
    · exact h_CsLF u c hc hwu'.1 hwc'
    · have : c = t := by
        have := congrArg th.eventTxn hwc'; rwa [(h_write_fields _ _).2.1, tX_W] at this
      subst this; rw [hnc] at hc; exact absurd hc (by simp)
  case g2 =>
    intro u c hc hwu hwc
    have hwu' := (h_wait_clear_domain _ _ _).1 hwu
    rw [h_wait_clear_data _ _ _ hwu'.1 hwu'.2] at hwc
    rw [eC_W] at hc
    rw [eCIc_W, eCIb_W]
    rcases hWr_W _ _ hwc with hwc' | hwc'
    · exact h_CsLF u c hc hwu'.1 hwc'
    · have : c = t := by
        have := congrArg th.eventTxn hwc'; rwa [(h_write_fields _ _).2.1, tX_W] at this
      subst this; rw [hnc] at hc; exact absurd hc (by simp)
  case g3 =>
    intro u c hc hwu hwc
    have hwu' := (h_wait_clear_domain _ _ _).1 hwu
    rw [h_wait_clear_data _ _ _ hwu'.1 hwu'.2] at hwc
    rw [eC_A] at hc; rw [eW_A] at hwc
    rw [eCIc_A, eCIb_A]
    exact h_CsLF u c hc hwu'.1 hwc

@[veil]
theorem FinishBlockedWrite_CsF0 (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ]
    [FinishBlockedWrite_dec_0 :
      veil_delta%
        @CahillSSI.FinishBlockedWrite._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep]
    [helperWriteCanAcquireXLock_dec_0 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [helperWriteCanAcquireXLock_dec_1 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_1 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@FinishBlockedWrite.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
          event_inhabited (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub FinishBlockedWrite_dec_0
          helperWriteCanAcquireXLock_dec_0 helperWriteCanAcquireXLock_dec_1 t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsF0 ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsF0, CsLF, CsLX_hold, CsLW] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields])
  intro hw hnl
  obtain ⟨haf, hnc, hna⟩ := h_CsLW t hw
  have kX_W : th.eventKind (th.writeEvent t (th.waitKey st.waits t)) = ewrite := (h_write_fields t (th.waitKey st.waits t)).1
  have tX_W := (h_write_fields t (th.waitKey st.waits t)).2.1
  have n_W_ebegin : ewrite ≠ ebegin := by grind
  have n_W_ecommit : ewrite ≠ ecommit := by grind
  have n_W_eabort : ewrite ≠ eabort := by grind
  have n_W_eread : ewrite ≠ eread := by grind
  have eRK_W : ∀ u j, th.readKeys (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_W] at h1; exact absurd h1 n_W_eread)
  have eAb_W : ∀ u, th.aborted (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) u = th.aborted st.history u := fun u =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_W] at h1; exact absurd h1 n_W_eabort)
  have fAb_W : ∀ u, th.aborted (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_W : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_W : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_W : ∀ e, th.containsEvent (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_W : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eC_W : ∀ u, th.containsEvent (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_W (Ne.symm n_W_ecommit)))
  have eCIc_W : ∀ u, th.chooseIndex (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_W (Ne.symm n_W_ecommit)))
  have eB_W : ∀ u, th.containsEvent (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_W (Ne.symm n_W_ebegin)))
  have eCIb_W : ∀ u, th.chooseIndex (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_W (Ne.symm n_W_ebegin)))
  have hWr_W : ∀ u j, th.containsEvent (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) (th.writeEvent u j) = true → th.containsEvent st.history (th.writeEvent u j) = true ∨ th.writeEvent u j = th.writeEvent t (th.waitKey st.waits t) := by
    intro u j hu
    have := (cs_contains_iff th.containsEvent h_contains_event _ _).1 hu
    rcases List.mem_append.1 this with h | h
    · exact Or.inl ((cs_contains_iff th.containsEvent h_contains_event _ _).2 h)
    · exact Or.inr (List.mem_singleton.1 h)
  have kX_A : th.eventKind (th.abortEvent t AbortReason.writeSSI) = eabort := (h_abort_fields t AbortReason.writeSSI).1
  have tX_A := (h_abort_fields t AbortReason.writeSSI).2.1
  have n_A_ebegin : eabort ≠ ebegin := by grind
  have n_A_ecommit : eabort ≠ ecommit := by grind
  have n_A_eread : eabort ≠ eread := by grind
  have n_A_ewrite : eabort ≠ ewrite := by grind
  have eRK_A : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_A] at h1; exact absurd h1 n_A_eread)
  have fAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_A : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_A : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_A : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_A : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_A : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_A (Ne.symm n_A_ewrite)))
  have eC_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
  have eCIc_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
  have eB_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
  have eCIb_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
  have nAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.writeSSI) ≠ u := by
    intro u hu htu
    have : th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_A, htu⟩
    rw [hu] at this; exact absurd this (by simp)
  have cb : ∀ b, th.aborted st.history b = false → th.containsEvent st.history (th.writeEvent b (th.waitKey st.waits t)) = true →
      th.containsEvent st.history (th.commitEvent b) = true ∧ th.chooseIndex st.history (th.commitEvent b) < th.chooseIndex st.history (th.beginEvent t) := by
    intro b hab hwb
    have hcb : th.containsEvent st.history (th.commitEvent b) = true := by
      by_contra hcb
      have hafb : th.activeOrFinalized st.history b = true :=
        (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).2
          ⟨_, (cs_contains_iff th.containsEvent h_contains_event _ _).1 hwb, (h_write_fields _ _).2.1⟩
      have := h_CsLX_hold b _ hafb (by simpa using hcb) hab hwb
      rw [hnl b] at this; exact absurd this (by simp)
    exact ⟨hcb, h_CsLF t b hcb hw hwb⟩
  refine ⟨fun hno => ?g1, fun x0 hx0 hh0 hc0 => ⟨fun hnm => ?g2, fun x1 hx1 hh1 hc1 hci1 => ?g3⟩⟩
  case g1 =>
    intro a b k hne haa hab hwa hwb
    simp only [eAb_W, eC_W, eCIc_W, eCIb_W] at haa hab ⊢
    rcases hWr_W a k hwa with hwa' | hwa' <;> rcases hWr_W b k hwb with hwb' | hwb'
    · exact h_CsF0 a b k hne haa hab hwa' hwb'
    · have e1 : b = t := by have := congrArg th.eventTxn hwb'; rwa [(h_write_fields _ _).2.1, tX_W] at this
      have e2 : k = th.waitKey st.waits t := by have := congrArg th.eventKey hwb'; rwa [(h_write_fields _ _).2.2, (h_write_fields _ _).2.2] at this
      subst e2; subst e1
      exact Or.inl (cb a haa hwa')
    · have e1 : a = t := by have := congrArg th.eventTxn hwa'; rwa [(h_write_fields _ _).2.1, tX_W] at this
      have e2 : k = th.waitKey st.waits t := by have := congrArg th.eventKey hwa'; rwa [(h_write_fields _ _).2.2, (h_write_fields _ _).2.2] at this
      subst e2; subst e1
      exact Or.inr (cb b hab hwb')
    · have e1 : a = t := by have := congrArg th.eventTxn hwa'; rwa [(h_write_fields _ _).2.1, tX_W] at this
      have e3 : b = t := by have := congrArg th.eventTxn hwb'; rwa [(h_write_fields _ _).2.1, tX_W] at this
      exact absurd (e1.trans e3.symm) hne
  case g2 =>
    intro a b k hne haa hab hwa hwb
    simp only [eAb_W, eC_W, eCIc_W, eCIb_W] at haa hab ⊢
    rcases hWr_W a k hwa with hwa' | hwa' <;> rcases hWr_W b k hwb with hwb' | hwb'
    · exact h_CsF0 a b k hne haa hab hwa' hwb'
    · have e1 : b = t := by have := congrArg th.eventTxn hwb'; rwa [(h_write_fields _ _).2.1, tX_W] at this
      have e2 : k = th.waitKey st.waits t := by have := congrArg th.eventKey hwb'; rwa [(h_write_fields _ _).2.2, (h_write_fields _ _).2.2] at this
      subst e2; subst e1
      exact Or.inl (cb a haa hwa')
    · have e1 : a = t := by have := congrArg th.eventTxn hwa'; rwa [(h_write_fields _ _).2.1, tX_W] at this
      have e2 : k = th.waitKey st.waits t := by have := congrArg th.eventKey hwa'; rwa [(h_write_fields _ _).2.2, (h_write_fields _ _).2.2] at this
      subst e2; subst e1
      exact Or.inr (cb b hab hwb')
    · have e1 : a = t := by have := congrArg th.eventTxn hwa'; rwa [(h_write_fields _ _).2.1, tX_W] at this
      have e3 : b = t := by have := congrArg th.eventTxn hwb'; rwa [(h_write_fields _ _).2.1, tX_W] at this
      exact absurd (e1.trans e3.symm) hne
  case g3 =>
    intro a b k hne haa hab hwa hwb
    simp only [eW_A, eC_A, eCIc_A, eCIb_A] at hwa hwb ⊢
    exact h_CsF0 a b k hne (fAb_A a haa) (fAb_A b hab) hwa hwb

@[veil]
theorem FinishBlockedWrite_CsF1_out (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ]
    [FinishBlockedWrite_dec_0 :
      veil_delta%
        @CahillSSI.FinishBlockedWrite._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep]
    [helperWriteCanAcquireXLock_dec_0 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [helperWriteCanAcquireXLock_dec_1 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_1 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@FinishBlockedWrite.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
          event_inhabited (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub FinishBlockedWrite_dec_0
          helperWriteCanAcquireXLock_dec_0 helperWriteCanAcquireXLock_dec_1 t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsF1_out ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsF1_out, CsLS_hold, CsLW, CsBegFirst] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields])
  intro hw hnl
  obtain ⟨haf, hnc, hna⟩ := h_CsLW t hw
  have kX_W : th.eventKind (th.writeEvent t (th.waitKey st.waits t)) = ewrite := (h_write_fields t (th.waitKey st.waits t)).1
  have tX_W := (h_write_fields t (th.waitKey st.waits t)).2.1
  have n_W_ebegin : ewrite ≠ ebegin := by grind
  have n_W_ecommit : ewrite ≠ ecommit := by grind
  have n_W_eabort : ewrite ≠ eabort := by grind
  have n_W_eread : ewrite ≠ eread := by grind
  have eRK_W : ∀ u j, th.readKeys (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_W] at h1; exact absurd h1 n_W_eread)
  have eAb_W : ∀ u, th.aborted (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) u = th.aborted st.history u := fun u =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_W] at h1; exact absurd h1 n_W_eabort)
  have fAb_W : ∀ u, th.aborted (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_W : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_W : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_W : ∀ e, th.containsEvent (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_W : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eC_W : ∀ u, th.containsEvent (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_W (Ne.symm n_W_ecommit)))
  have eCIc_W : ∀ u, th.chooseIndex (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_W (Ne.symm n_W_ecommit)))
  have eB_W : ∀ u, th.containsEvent (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_W (Ne.symm n_W_ebegin)))
  have eCIb_W : ∀ u, th.chooseIndex (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_W (Ne.symm n_W_ebegin)))
  have hWr_W : ∀ u j, th.containsEvent (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) (th.writeEvent u j) = true → th.containsEvent st.history (th.writeEvent u j) = true ∨ th.writeEvent u j = th.writeEvent t (th.waitKey st.waits t) := by
    intro u j hu
    have := (cs_contains_iff th.containsEvent h_contains_event _ _).1 hu
    rcases List.mem_append.1 this with h | h
    · exact Or.inl ((cs_contains_iff th.containsEvent h_contains_event _ _).2 h)
    · exact Or.inr (List.mem_singleton.1 h)
  have kX_A : th.eventKind (th.abortEvent t AbortReason.writeSSI) = eabort := (h_abort_fields t AbortReason.writeSSI).1
  have tX_A := (h_abort_fields t AbortReason.writeSSI).2.1
  have n_A_ebegin : eabort ≠ ebegin := by grind
  have n_A_ecommit : eabort ≠ ecommit := by grind
  have n_A_eread : eabort ≠ eread := by grind
  have n_A_ewrite : eabort ≠ ewrite := by grind
  have eRK_A : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_A] at h1; exact absurd h1 n_A_eread)
  have fAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_A : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_A : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_A : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_A : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_A : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_A (Ne.symm n_A_ewrite)))
  have eC_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
  have eCIc_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
  have eB_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
  have eCIb_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
  have nAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.writeSSI) ≠ u := by
    intro u hu htu
    have : th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_A, htu⟩
    rw [hu] at this; exact absurd this (by simp)
  have hbm : th.beginEvent t ∈ st.history := by
    obtain ⟨e, he, het⟩ := (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).1 haf
    have := cs_bf_mem (fun e => th.beginEvent (th.eventTxn e)) st.history h_CsBegFirst e he
    simpa [het] using this
  have hbt : th.containsEvent st.history (th.beginEvent t) = true :=
    (cs_contains_iff th.containsEvent h_contains_event _ _).2 hbm
  refine ⟨fun hno => ?g1, fun x0 hx0 hh0 hc0 => ⟨fun hnm => ?g2, fun x1 hx1 hh1 hc1 hci1 => ?g3⟩⟩
  case g1 =>
    intro r w k hne har haw hrk hwk hc1 hc2
    simp only [eAb_W, eRK_W, eC_W, eCIc_W, eCIb_W] at har haw hrk hc1 hc2
    rcases hWr_W w k hwk with hwk' | hwk'
    · exact h_CsF1_out r w k hne har haw hrk hwk' hc1 hc2
    · have e1 : w = t := by have := congrArg th.eventTxn hwk'; rwa [(h_write_fields _ _).2.1, tX_W] at this
      have e2 : k = th.waitKey st.waits t := by have := congrArg th.eventKey hwk'; rwa [(h_write_fields _ _).2.2, (h_write_fields _ _).2.2] at this
      subst e2; subst e1
      have hrh := h_CsLS_hold r _ har hrk
      obtain ⟨hcr, hle⟩ := hno r hne hrh
      have := hc1 hcr
      rw [if_pos hcr, if_pos hbt] at hle; omega
  case g2 =>
    intro r w k hne har haw hrk hwk hc1 hc2 hnco
    simp only [eAb_W, eRK_W, eC_W, eCIc_W, eCIb_W] at har haw hrk hc1 hc2
    rcases hWr_W w k hwk with hwk' | hwk'
    · exact h_CsF1_out r w k hne har haw hrk hwk' hc1 hc2
    · have e1 : w = t := by have := congrArg th.eventTxn hwk'; rwa [(h_write_fields _ _).2.1, tX_W] at this
      have e2 : k = th.waitKey st.waits t := by have := congrArg th.eventKey hwk'; rwa [(h_write_fields _ _).2.2, (h_write_fields _ _).2.2] at this
      subst e2; subst e1
      have hrh := h_CsLS_hold r _ har hrk
      obtain ⟨hcr, hle⟩ := hnco hne hrh
      have := hc1 hcr
      rw [if_pos hcr, if_pos hbt] at hle; omega
  case g3 =>
    intro r w k hne har haw hrk hwk hc1 hc2
    have hrt := nAb_A r har
    rw [tX_A] at hrt
    simp only [eRK_A, eW_A, eC_A, eCIc_A, eCIb_A] at hrk hwk hc1 hc2
    exact ⟨hrt, h_CsF1_out r w k hne (fAb_A r har) (fAb_A w haw) hrk hwk hc1 hc2⟩

@[veil]
theorem FinishBlockedWrite_CsDL (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ]
    [FinishBlockedWrite_dec_0 :
      veil_delta%
        @CahillSSI.FinishBlockedWrite._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep]
    [helperWriteCanAcquireXLock_dec_0 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [helperWriteCanAcquireXLock_dec_1 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_1 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@FinishBlockedWrite.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
          event_inhabited (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub FinishBlockedWrite_dec_0
          helperWriteCanAcquireXLock_dec_0 helperWriteCanAcquireXLock_dec_1 t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsDL ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsDL] (assumptions := [wait_clear_domain, wait_clear_data, grant_lock, release_locks])
  intro hw hnl
  refine ⟨fun hno => ?g1, fun x0 hx0 hh0 hc0 => ⟨fun hnm => ?g2, fun x1 hx1 hh1 hc1 hci1 => ?g3⟩⟩
  case g1 =>
    exact cs_dl_grant th.hasWait th.waitKey th.locksHold st.waits _ st.locks _ t h_CsDL
      (fun u hu => ((h_wait_clear_domain _ _ _).1 hu).1)
      (fun u hu => h_wait_clear_data _ _ _ ((h_wait_clear_domain _ _ _).1 hu).1 ((h_wait_clear_domain _ _ _).1 hu).2)
      (fun u j hu => by
        rcases (h_grant_lock _ _ _ _ _).1 hu with h1 | h1
        · exact Or.inl h1
        · exact Or.inr h1.1)
      (by cases h : th.hasWait (th.clearWait st.waits t) t
          · rfl
          · exact absurd rfl ((h_wait_clear_domain _ _ _).1 h).2) _
  case g2 =>
    exact cs_dl_grant th.hasWait th.waitKey th.locksHold st.waits _ st.locks _ t h_CsDL
      (fun u hu => ((h_wait_clear_domain _ _ _).1 hu).1)
      (fun u hu => h_wait_clear_data _ _ _ ((h_wait_clear_domain _ _ _).1 hu).1 ((h_wait_clear_domain _ _ _).1 hu).2)
      (fun u j hu => by
        rcases (h_grant_lock _ _ _ _ _).1 hu with h1 | h1
        · exact Or.inl h1
        · exact Or.inr h1.1)
      (by cases h : th.hasWait (th.clearWait st.waits t) t
          · rfl
          · exact absurd rfl ((h_wait_clear_domain _ _ _).1 h).2) _
  case g3 =>
    exact cs_dl_sub th.hasWait th.waitKey th.locksHold st.waits _ st.locks _ h_CsDL
      (fun u hu => ((h_wait_clear_domain _ _ _).1 hu).1)
      (fun u hu => h_wait_clear_data _ _ _ ((h_wait_clear_domain _ _ _).1 hu).1 ((h_wait_clear_domain _ _ _).1 hu).2)
      (fun u j hu => ((h_release_locks _ _ _ _).1 hu).1) _

@[veil]
theorem FinishBlockedWrite_CsF1_in (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ]
    [FinishBlockedWrite_dec_0 :
      veil_delta%
        @CahillSSI.FinishBlockedWrite._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep]
    [helperWriteCanAcquireXLock_dec_0 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [helperWriteCanAcquireXLock_dec_1 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_1 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@FinishBlockedWrite.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
          event_inhabited (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub FinishBlockedWrite_dec_0
          helperWriteCanAcquireXLock_dec_0 helperWriteCanAcquireXLock_dec_1 t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsF1_in ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsF1_in, CsLS_hold, CsLW, CsBegFirst] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields])
  intro hw hnl
  obtain ⟨haf, hnc, hna⟩ := h_CsLW t hw
  have kX_W : th.eventKind (th.writeEvent t (th.waitKey st.waits t)) = ewrite := (h_write_fields t (th.waitKey st.waits t)).1
  have tX_W := (h_write_fields t (th.waitKey st.waits t)).2.1
  have n_W_ebegin : ewrite ≠ ebegin := by grind
  have n_W_ecommit : ewrite ≠ ecommit := by grind
  have n_W_eabort : ewrite ≠ eabort := by grind
  have n_W_eread : ewrite ≠ eread := by grind
  have eRK_W : ∀ u j, th.readKeys (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_W] at h1; exact absurd h1 n_W_eread)
  have eAb_W : ∀ u, th.aborted (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) u = th.aborted st.history u := fun u =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_W] at h1; exact absurd h1 n_W_eabort)
  have fAb_W : ∀ u, th.aborted (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_W : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_W : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_W : ∀ e, th.containsEvent (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_W : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eC_W : ∀ u, th.containsEvent (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_W (Ne.symm n_W_ecommit)))
  have eCIc_W : ∀ u, th.chooseIndex (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_W (Ne.symm n_W_ecommit)))
  have eB_W : ∀ u, th.containsEvent (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_W (Ne.symm n_W_ebegin)))
  have eCIb_W : ∀ u, th.chooseIndex (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_W (Ne.symm n_W_ebegin)))
  have hWr_W : ∀ u j, th.containsEvent (st.history ++ [th.writeEvent t (th.waitKey st.waits t)]) (th.writeEvent u j) = true → th.containsEvent st.history (th.writeEvent u j) = true ∨ th.writeEvent u j = th.writeEvent t (th.waitKey st.waits t) := by
    intro u j hu
    have := (cs_contains_iff th.containsEvent h_contains_event _ _).1 hu
    rcases List.mem_append.1 this with h | h
    · exact Or.inl ((cs_contains_iff th.containsEvent h_contains_event _ _).2 h)
    · exact Or.inr (List.mem_singleton.1 h)
  have kX_A : th.eventKind (th.abortEvent t AbortReason.writeSSI) = eabort := (h_abort_fields t AbortReason.writeSSI).1
  have tX_A := (h_abort_fields t AbortReason.writeSSI).2.1
  have n_A_ebegin : eabort ≠ ebegin := by grind
  have n_A_ecommit : eabort ≠ ecommit := by grind
  have n_A_eread : eabort ≠ eread := by grind
  have n_A_ewrite : eabort ≠ ewrite := by grind
  have eRK_A : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_A] at h1; exact absurd h1 n_A_eread)
  have fAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_A : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_A : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_A : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_A : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_A : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_A (Ne.symm n_A_ewrite)))
  have eC_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
  have eCIc_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
  have eB_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
  have eCIb_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
  have nAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.writeSSI) ≠ u := by
    intro u hu htu
    have : th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_A, htu⟩
    rw [hu] at this; exact absurd this (by simp)
  have hbm : th.beginEvent t ∈ st.history := by
    obtain ⟨e, he, het⟩ := (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).1 haf
    have := cs_bf_mem (fun e => th.beginEvent (th.eventTxn e)) st.history h_CsBegFirst e he
    simpa [het] using this
  have hbt : th.containsEvent st.history (th.beginEvent t) = true :=
    (cs_contains_iff th.containsEvent h_contains_event _ _).2 hbm
  refine ⟨fun hno => ?g1, fun x0 hx0 hh0 hc0 => ⟨fun hnm => ?g2, fun x1 hx1 hh1 hc1 hci1 => ?g3⟩⟩
  case g1 =>
    intro r w k hne har haw hrk hwk hc1 hc2
    simp only [eAb_W, eRK_W, eC_W, eCIc_W, eCIb_W] at har haw hrk hc1 hc2
    rcases hWr_W w k hwk with hwk' | hwk'
    · exact h_CsF1_in r w k hne har haw hrk hwk' hc1 hc2
    · have e1 : w = t := by have := congrArg th.eventTxn hwk'; rwa [(h_write_fields _ _).2.1, tX_W] at this
      have e2 : k = th.waitKey st.waits t := by have := congrArg th.eventKey hwk'; rwa [(h_write_fields _ _).2.2, (h_write_fields _ _).2.2] at this
      subst e2; subst e1
      have hrh := h_CsLS_hold r _ har hrk
      obtain ⟨hcr, hle⟩ := hno r hne hrh
      have := hc1 hcr
      rw [if_pos hcr, if_pos hbt] at hle; omega
  case g2 =>
    intro r w k hne har haw hrk hwk hc1 hc2 hwt
    simp only [eAb_W, eRK_W, eC_W, eCIc_W, eCIb_W] at har haw hrk hc1 hc2
    rcases hWr_W w k hwk with hwk' | hwk'
    · exact h_CsF1_in r w k hne har haw hrk hwk' hc1 hc2
    · have e1 : w = t := by have := congrArg th.eventTxn hwk'; rwa [(h_write_fields _ _).2.1, tX_W] at this
      exact absurd e1.symm hwt
  case g3 =>
    intro r w k hne har haw hrk hwk hc1 hc2
    have hwt := nAb_A w haw
    rw [tX_A] at hwt
    simp only [eRK_A, eW_A, eC_A, eCIc_A, eCIb_A] at hrk hwk hc1 hc2
    exact ⟨hwt, h_CsF1_in r w k hne (fAb_A r har) (fAb_A w haw) hrk hwk hc1 hc2⟩

@[veil]
theorem Read_CsLF (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ]
    [Read_dec_0 :
      veil_delta%
        @CahillSSI.Read._veil_dec_type_0 key txn event (List event) (Finset txn) lockMap waitMap (List txn)
          HistoryFilter EventKind χ (@_root_.CahillSSI.proof_inst.histories event event_inhabited) χ_rep
          HistoryFilter_Enum]
    [Read_dec_1 :
      veil_delta%
        @CahillSSI.Read._veil_dec_type_1 txn key event (List event) (Finset txn) lockMap waitMap (List txn)
          HistoryFilter EventKind χ (@_root_.CahillSSI.proof_inst.histories event event_inhabited) χ_rep
          HistoryFilter_Enum] :
    ∀ (t : txn) (k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Read.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub Read_dec_0 Read_dec_1 t k)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsLF ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsLF] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, wait_clear_domain, wait_clear_data, release_locks])
  intro haf hnc hna hnw hnrk ver hverIs
  have kX_R : th.eventKind (th.readEvent t k ver) = eread := (h_read_fields t k ver).1
  have tX_R := (h_read_fields t k ver).2.1
  have n_R_ebegin : eread ≠ ebegin := by grind
  have n_R_ecommit : eread ≠ ecommit := by grind
  have n_R_eabort : eread ≠ eabort := by grind
  have n_R_ewrite : eread ≠ ewrite := by grind
  have eAb_R : ∀ u, th.aborted (st.history ++ [th.readEvent t k ver]) u = th.aborted st.history u := fun u =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_R] at h1; exact absurd h1 n_R_eabort)
  have fAb_R : ∀ u, th.aborted (st.history ++ [th.readEvent t k ver]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_R : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.readEvent t k ver]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_R : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.readEvent t k ver]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_R : ∀ e, th.containsEvent (st.history ++ [th.readEvent t k ver]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_R : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.readEvent t k ver]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_R : ∀ u j, th.containsEvent (st.history ++ [th.readEvent t k ver]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_R (Ne.symm n_R_ewrite)))
  have eC_R : ∀ u, th.containsEvent (st.history ++ [th.readEvent t k ver]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_R (Ne.symm n_R_ecommit)))
  have eCIc_R : ∀ u, th.chooseIndex (st.history ++ [th.readEvent t k ver]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_R (Ne.symm n_R_ecommit)))
  have eB_R : ∀ u, th.containsEvent (st.history ++ [th.readEvent t k ver]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_R (Ne.symm n_R_ebegin)))
  have eCIb_R : ∀ u, th.chooseIndex (st.history ++ [th.readEvent t k ver]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_R (Ne.symm n_R_ebegin)))
  have kX_A : th.eventKind (th.abortEvent t AbortReason.readSSI) = eabort := (h_abort_fields t AbortReason.readSSI).1
  have tX_A := (h_abort_fields t AbortReason.readSSI).2.1
  have n_A_ebegin : eabort ≠ ebegin := by grind
  have n_A_ecommit : eabort ≠ ecommit := by grind
  have n_A_eread : eabort ≠ eread := by grind
  have n_A_ewrite : eabort ≠ ewrite := by grind
  have eRK_A : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.readSSI]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_A] at h1; exact absurd h1 n_A_eread)
  have fAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_A : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_A : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_A : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_A : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_A : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_A (Ne.symm n_A_ewrite)))
  have eC_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
  have eCIc_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
  have eB_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
  have eCIb_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
  have nAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.readSSI) ≠ u := by
    intro u hu htu
    have : th.aborted (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_A, htu⟩
    rw [hu] at this; exact absurd this (by simp)
  refine ⟨fun hnma => ⟨fun hno hnh => ?g1, fun hco => ?g2⟩, fun x hx1 hx2 hx3 => ?g3⟩
  case g1 =>
    intro u c hc hwu hwc
    rw [eC_R] at hc; rw [eW_R] at hwc; rw [eCIc_R, eCIb_R]
    exact h_CsLF u c hc hwu hwc
  case g2 =>
    intro u c hc hwu hwc
    rw [eC_R] at hc; rw [eW_R] at hwc; rw [eCIc_R, eCIb_R]
    exact h_CsLF u c hc hwu hwc
  case g3 =>
    intro u c hc hwu hwc
    have hwu' := (h_wait_clear_domain _ _ _).1 hwu
    rw [h_wait_clear_data _ _ _ hwu'.1 hwu'.2] at hwc
    rw [eC_A] at hc; rw [eW_A] at hwc; rw [eCIc_A, eCIb_A]
    exact h_CsLF u c hc hwu'.1 hwc

@[veil]
theorem Read_CsTermLast (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ]
    [Read_dec_0 :
      veil_delta%
        @CahillSSI.Read._veil_dec_type_0 key txn event (List event) (Finset txn) lockMap waitMap (List txn)
          HistoryFilter EventKind χ (@_root_.CahillSSI.proof_inst.histories event event_inhabited) χ_rep
          HistoryFilter_Enum]
    [Read_dec_1 :
      veil_delta%
        @CahillSSI.Read._veil_dec_type_1 txn key event (List event) (Finset txn) lockMap waitMap (List txn)
          HistoryFilter EventKind χ (@_root_.CahillSSI.proof_inst.histories event event_inhabited) χ_rep
          HistoryFilter_Enum] :
    ∀ (t : txn) (k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Read.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub Read_dec_0 Read_dec_1 t k)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsTermLast ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsTermLast] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, event_rebuild])
  intro haf hnc hna hnw hnrk ver hverIs
  have kX_R : th.eventKind (th.readEvent t k ver) = eread := (h_read_fields t k ver).1
  have tX_R := (h_read_fields t k ver).2.1
  have n_R_ebegin : eread ≠ ebegin := by grind
  have n_R_ecommit : eread ≠ ecommit := by grind
  have n_R_eabort : eread ≠ eabort := by grind
  have n_R_ewrite : eread ≠ ewrite := by grind
  have eAb_R : ∀ u, th.aborted (st.history ++ [th.readEvent t k ver]) u = th.aborted st.history u := fun u =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_R] at h1; exact absurd h1 n_R_eabort)
  have fAb_R : ∀ u, th.aborted (st.history ++ [th.readEvent t k ver]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_R : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.readEvent t k ver]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_R : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.readEvent t k ver]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_R : ∀ e, th.containsEvent (st.history ++ [th.readEvent t k ver]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_R : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.readEvent t k ver]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_R : ∀ u j, th.containsEvent (st.history ++ [th.readEvent t k ver]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_R (Ne.symm n_R_ewrite)))
  have eC_R : ∀ u, th.containsEvent (st.history ++ [th.readEvent t k ver]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_R (Ne.symm n_R_ecommit)))
  have eCIc_R : ∀ u, th.chooseIndex (st.history ++ [th.readEvent t k ver]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_R (Ne.symm n_R_ecommit)))
  have eB_R : ∀ u, th.containsEvent (st.history ++ [th.readEvent t k ver]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_R (Ne.symm n_R_ebegin)))
  have eCIb_R : ∀ u, th.chooseIndex (st.history ++ [th.readEvent t k ver]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_R (Ne.symm n_R_ebegin)))
  have kX_A : th.eventKind (th.abortEvent t AbortReason.readSSI) = eabort := (h_abort_fields t AbortReason.readSSI).1
  have tX_A := (h_abort_fields t AbortReason.readSSI).2.1
  have n_A_ebegin : eabort ≠ ebegin := by grind
  have n_A_ecommit : eabort ≠ ecommit := by grind
  have n_A_eread : eabort ≠ eread := by grind
  have n_A_ewrite : eabort ≠ ewrite := by grind
  have eRK_A : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.readSSI]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_A] at h1; exact absurd h1 n_A_eread)
  have fAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_A : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_A : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_A : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_A : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_A : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_A (Ne.symm n_A_ewrite)))
  have eC_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
  have eCIc_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
  have eB_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
  have eCIb_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
  have nAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.readSSI) ≠ u := by
    intro u hu htu
    have : th.aborted (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_A, htu⟩
    rw [hu] at this; exact absurd this (by simp)
  have hnt : ∀ f ∈ st.history, (th.eventKind f = ecommit ∨ th.eventKind f = eabort) → th.eventTxn f ≠ t := by
    intro f hf hk hft
    rcases hk with hk | hk
    · have hfe := (h_event_rebuild f).2.1 hk
      rw [hft] at hfe
      have : th.containsEvent st.history (th.commitEvent t) = true :=
        (cs_contains_iff th.containsEvent h_contains_event _ _).2 (by rw [← hfe]; exact hf)
      rw [hnc] at this; exact absurd this (by simp)
    · have : th.aborted st.history t = true :=
        (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2 ⟨f, hf, hk, hft⟩
      rw [hna] at this; exact absurd this (by simp)
  refine ⟨fun hnma => ⟨fun hno hnh => ?g1, fun hco => ?g2⟩, fun x hx1 hx2 hx3 => ?g3⟩
  case g1 =>
    exact cs_tl_append_single (fun e => th.eventKind e = ecommit ∨ th.eventKind e = eabort) th.eventTxn st.history _ h_CsTermLast (fun f hf hT => by rw [tX_R]; exact hnt f hf hT)
  case g2 =>
    exact cs_tl_append_single (fun e => th.eventKind e = ecommit ∨ th.eventKind e = eabort) th.eventTxn st.history _ h_CsTermLast (fun f hf hT => by rw [tX_R]; exact hnt f hf hT)
  case g3 =>
    exact cs_tl_append_single (fun e => th.eventKind e = ecommit ∨ th.eventKind e = eabort) th.eventTxn st.history _ h_CsTermLast (fun f hf hT => by rw [tX_A]; exact hnt f hf hT)

@[veil]
theorem Read_CsF0 (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ]
    [Read_dec_0 :
      veil_delta%
        @CahillSSI.Read._veil_dec_type_0 key txn event (List event) (Finset txn) lockMap waitMap (List txn)
          HistoryFilter EventKind χ (@_root_.CahillSSI.proof_inst.histories event event_inhabited) χ_rep
          HistoryFilter_Enum]
    [Read_dec_1 :
      veil_delta%
        @CahillSSI.Read._veil_dec_type_1 txn key event (List event) (Finset txn) lockMap waitMap (List txn)
          HistoryFilter EventKind χ (@_root_.CahillSSI.proof_inst.histories event event_inhabited) χ_rep
          HistoryFilter_Enum] :
    ∀ (t : txn) (k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Read.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub Read_dec_0 Read_dec_1 t k)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsF0 ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsF0] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields])
  intro haf hnc hna hnw hnrk ver hverIs
  have kX_R : th.eventKind (th.readEvent t k ver) = eread := (h_read_fields t k ver).1
  have tX_R := (h_read_fields t k ver).2.1
  have n_R_ebegin : eread ≠ ebegin := by grind
  have n_R_ecommit : eread ≠ ecommit := by grind
  have n_R_eabort : eread ≠ eabort := by grind
  have n_R_ewrite : eread ≠ ewrite := by grind
  have eAb_R : ∀ u, th.aborted (st.history ++ [th.readEvent t k ver]) u = th.aborted st.history u := fun u =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_R] at h1; exact absurd h1 n_R_eabort)
  have fAb_R : ∀ u, th.aborted (st.history ++ [th.readEvent t k ver]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_R : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.readEvent t k ver]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_R : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.readEvent t k ver]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_R : ∀ e, th.containsEvent (st.history ++ [th.readEvent t k ver]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_R : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.readEvent t k ver]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_R : ∀ u j, th.containsEvent (st.history ++ [th.readEvent t k ver]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_R (Ne.symm n_R_ewrite)))
  have eC_R : ∀ u, th.containsEvent (st.history ++ [th.readEvent t k ver]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_R (Ne.symm n_R_ecommit)))
  have eCIc_R : ∀ u, th.chooseIndex (st.history ++ [th.readEvent t k ver]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_R (Ne.symm n_R_ecommit)))
  have eB_R : ∀ u, th.containsEvent (st.history ++ [th.readEvent t k ver]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_R (Ne.symm n_R_ebegin)))
  have eCIb_R : ∀ u, th.chooseIndex (st.history ++ [th.readEvent t k ver]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_R (Ne.symm n_R_ebegin)))
  have kX_A : th.eventKind (th.abortEvent t AbortReason.readSSI) = eabort := (h_abort_fields t AbortReason.readSSI).1
  have tX_A := (h_abort_fields t AbortReason.readSSI).2.1
  have n_A_ebegin : eabort ≠ ebegin := by grind
  have n_A_ecommit : eabort ≠ ecommit := by grind
  have n_A_eread : eabort ≠ eread := by grind
  have n_A_ewrite : eabort ≠ ewrite := by grind
  have eRK_A : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.readSSI]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_A] at h1; exact absurd h1 n_A_eread)
  have fAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_A : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_A : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_A : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_A : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_A : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_A (Ne.symm n_A_ewrite)))
  have eC_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
  have eCIc_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
  have eB_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
  have eCIb_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
  have nAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.readSSI) ≠ u := by
    intro u hu htu
    have : th.aborted (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_A, htu⟩
    rw [hu] at this; exact absurd this (by simp)
  refine ⟨fun hnma => ⟨fun hno hnh => ?g1, fun hco => ?g2⟩, fun x hx1 hx2 hx3 => ?g3⟩
  case g1 =>
    intro a b j hne haa hab hwa hwb
    simp only [eAb_R, eW_R, eC_R, eCIc_R, eCIb_R] at haa hab hwa hwb ⊢
    exact h_CsF0 a b j hne haa hab hwa hwb
  case g2 =>
    intro a b j hne haa hab hwa hwb
    simp only [eAb_R, eW_R, eC_R, eCIc_R, eCIb_R] at haa hab hwa hwb ⊢
    exact h_CsF0 a b j hne haa hab hwa hwb
  case g3 =>
    intro a b j hne haa hab hwa hwb
    simp only [eW_A, eC_A, eCIc_A, eCIb_A] at hwa hwb ⊢
    exact h_CsF0 a b j hne (fAb_A a haa) (fAb_A b hab) hwa hwb

@[veil]
theorem Read_CsBegFirst (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ]
    [Read_dec_0 :
      veil_delta%
        @CahillSSI.Read._veil_dec_type_0 key txn event (List event) (Finset txn) lockMap waitMap (List txn)
          HistoryFilter EventKind χ (@_root_.CahillSSI.proof_inst.histories event event_inhabited) χ_rep
          HistoryFilter_Enum]
    [Read_dec_1 :
      veil_delta%
        @CahillSSI.Read._veil_dec_type_1 txn key event (List event) (Finset txn) lockMap waitMap (List txn)
          HistoryFilter EventKind χ (@_root_.CahillSSI.proof_inst.histories event event_inhabited) χ_rep
          HistoryFilter_Enum] :
    ∀ (t : txn) (k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Read.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub Read_dec_0 Read_dec_1 t k)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsBegFirst ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsBegFirst] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields])
  intro haf hnc hna hnw hnrk ver hverIs
  have kX_R : th.eventKind (th.readEvent t k ver) = eread := (h_read_fields t k ver).1
  have tX_R := (h_read_fields t k ver).2.1
  have n_R_ebegin : eread ≠ ebegin := by grind
  have n_R_ecommit : eread ≠ ecommit := by grind
  have n_R_eabort : eread ≠ eabort := by grind
  have n_R_ewrite : eread ≠ ewrite := by grind
  have eAb_R : ∀ u, th.aborted (st.history ++ [th.readEvent t k ver]) u = th.aborted st.history u := fun u =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_R] at h1; exact absurd h1 n_R_eabort)
  have fAb_R : ∀ u, th.aborted (st.history ++ [th.readEvent t k ver]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_R : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.readEvent t k ver]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_R : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.readEvent t k ver]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_R : ∀ e, th.containsEvent (st.history ++ [th.readEvent t k ver]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_R : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.readEvent t k ver]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_R : ∀ u j, th.containsEvent (st.history ++ [th.readEvent t k ver]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_R (Ne.symm n_R_ewrite)))
  have eC_R : ∀ u, th.containsEvent (st.history ++ [th.readEvent t k ver]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_R (Ne.symm n_R_ecommit)))
  have eCIc_R : ∀ u, th.chooseIndex (st.history ++ [th.readEvent t k ver]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_R (Ne.symm n_R_ecommit)))
  have eB_R : ∀ u, th.containsEvent (st.history ++ [th.readEvent t k ver]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_R (Ne.symm n_R_ebegin)))
  have eCIb_R : ∀ u, th.chooseIndex (st.history ++ [th.readEvent t k ver]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_R (Ne.symm n_R_ebegin)))
  have kX_A : th.eventKind (th.abortEvent t AbortReason.readSSI) = eabort := (h_abort_fields t AbortReason.readSSI).1
  have tX_A := (h_abort_fields t AbortReason.readSSI).2.1
  have n_A_ebegin : eabort ≠ ebegin := by grind
  have n_A_ecommit : eabort ≠ ecommit := by grind
  have n_A_eread : eabort ≠ eread := by grind
  have n_A_ewrite : eabort ≠ ewrite := by grind
  have eRK_A : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.readSSI]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_A] at h1; exact absurd h1 n_A_eread)
  have fAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_A : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_A : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_A : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_A : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_A : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_A (Ne.symm n_A_ewrite)))
  have eC_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
  have eCIc_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
  have eB_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
  have eCIb_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
  have nAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.readSSI) ≠ u := by
    intro u hu htu
    have : th.aborted (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_A, htu⟩
    rw [hu] at this; exact absurd this (by simp)
  have hbm : th.beginEvent t ∈ st.history := by
    obtain ⟨e, he, het⟩ := (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).1 haf
    have := cs_bf_mem (fun e => th.beginEvent (th.eventTxn e)) st.history h_CsBegFirst e he
    simpa [het] using this
  have hbt : th.containsEvent st.history (th.beginEvent t) = true :=
    (cs_contains_iff th.containsEvent h_contains_event _ _).2 hbm
  refine ⟨fun hnma => ⟨fun hno hnh => ?g1, fun hco => ?g2⟩, fun x hx1 hx2 hx3 => ?g3⟩
  case g1 =>
    exact cs_bf_append_single (fun e => th.beginEvent (th.eventTxn e)) st.history _ h_CsBegFirst (Or.inl (by rw [tX_R]; exact hbm))
  case g2 =>
    exact cs_bf_append_single (fun e => th.beginEvent (th.eventTxn e)) st.history _ h_CsBegFirst (Or.inl (by rw [tX_R]; exact hbm))
  case g3 =>
    exact cs_bf_append_single (fun e => th.beginEvent (th.eventTxn e)) st.history _ h_CsBegFirst (Or.inl (by rw [tX_A]; exact hbm))

@[veil]
theorem Read_CsDL (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ]
    [Read_dec_0 :
      veil_delta%
        @CahillSSI.Read._veil_dec_type_0 key txn event (List event) (Finset txn) lockMap waitMap (List txn)
          HistoryFilter EventKind χ (@_root_.CahillSSI.proof_inst.histories event event_inhabited) χ_rep
          HistoryFilter_Enum]
    [Read_dec_1 :
      veil_delta%
        @CahillSSI.Read._veil_dec_type_1 txn key event (List event) (Finset txn) lockMap waitMap (List txn)
          HistoryFilter EventKind χ (@_root_.CahillSSI.proof_inst.histories event event_inhabited) χ_rep
          HistoryFilter_Enum] :
    ∀ (t : txn) (k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Read.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub Read_dec_0 Read_dec_1 t k)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsDL ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsDL] (assumptions := [release_locks, wait_clear_domain, wait_clear_data])
  intro haf hnc hna hnw hnrk ver hverIs
  refine ⟨fun hnma => ⟨fun hno hnh => ?g1, fun hco => ?g2⟩, fun x hx1 hx2 hx3 => ?g3⟩
  case g1 => exact h_CsDL _
  case g2 => exact h_CsDL _
  case g3 =>
    exact cs_dl_sub th.hasWait th.waitKey th.locksHold st.waits _ st.locks _ h_CsDL
      (fun u hu => ((h_wait_clear_domain _ _ _).1 hu).1)
      (fun u hu => h_wait_clear_data _ _ _ ((h_wait_clear_domain _ _ _).1 hu).1 ((h_wait_clear_domain _ _ _).1 hu).2)
      (fun u j hu => ((h_release_locks _ _ _ _).1 hu).1) _

@[veil]
theorem Read_CsF1_out (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ]
    [Read_dec_0 :
      veil_delta%
        @CahillSSI.Read._veil_dec_type_0 key txn event (List event) (Finset txn) lockMap waitMap (List txn)
          HistoryFilter EventKind χ (@_root_.CahillSSI.proof_inst.histories event event_inhabited) χ_rep
          HistoryFilter_Enum]
    [Read_dec_1 :
      veil_delta%
        @CahillSSI.Read._veil_dec_type_1 txn key event (List event) (Finset txn) lockMap waitMap (List txn)
          HistoryFilter EventKind χ (@_root_.CahillSSI.proof_inst.histories event event_inhabited) χ_rep
          HistoryFilter_Enum] :
    ∀ (t : txn) (k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Read.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub Read_dec_0 Read_dec_1 t k)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsF1_out ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsF1_out, CsInj, CsBegFirst, CsTermLast, CsF0, CsLX_hold, CsLX_write] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, history_rank_zero, history_rank_keep, history_rank_skip, history_select_length, history_select_entry, event_rebuild])
  intro haf hnc hna hnw hnrk ver hverIs
  have kX_R : th.eventKind (th.readEvent t k ver) = eread := (h_read_fields t k ver).1
  have tX_R := (h_read_fields t k ver).2.1
  have n_R_ebegin : eread ≠ ebegin := by grind
  have n_R_ecommit : eread ≠ ecommit := by grind
  have n_R_eabort : eread ≠ eabort := by grind
  have n_R_ewrite : eread ≠ ewrite := by grind
  have eAb_R : ∀ u, th.aborted (st.history ++ [th.readEvent t k ver]) u = th.aborted st.history u := fun u =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_R] at h1; exact absurd h1 n_R_eabort)
  have fAb_R : ∀ u, th.aborted (st.history ++ [th.readEvent t k ver]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_R : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.readEvent t k ver]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_R : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.readEvent t k ver]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_R : ∀ e, th.containsEvent (st.history ++ [th.readEvent t k ver]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_R : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.readEvent t k ver]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_R : ∀ u j, th.containsEvent (st.history ++ [th.readEvent t k ver]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_R (Ne.symm n_R_ewrite)))
  have eC_R : ∀ u, th.containsEvent (st.history ++ [th.readEvent t k ver]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_R (Ne.symm n_R_ecommit)))
  have eCIc_R : ∀ u, th.chooseIndex (st.history ++ [th.readEvent t k ver]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_R (Ne.symm n_R_ecommit)))
  have eB_R : ∀ u, th.containsEvent (st.history ++ [th.readEvent t k ver]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_R (Ne.symm n_R_ebegin)))
  have eCIb_R : ∀ u, th.chooseIndex (st.history ++ [th.readEvent t k ver]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_R (Ne.symm n_R_ebegin)))
  have kX_A : th.eventKind (th.abortEvent t AbortReason.readSSI) = eabort := (h_abort_fields t AbortReason.readSSI).1
  have tX_A := (h_abort_fields t AbortReason.readSSI).2.1
  have n_A_ebegin : eabort ≠ ebegin := by grind
  have n_A_ecommit : eabort ≠ ecommit := by grind
  have n_A_eread : eabort ≠ eread := by grind
  have n_A_ewrite : eabort ≠ ewrite := by grind
  have eRK_A : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.readSSI]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_A] at h1; exact absurd h1 n_A_eread)
  have fAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_A : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_A : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_A : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_A : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_A : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_A (Ne.symm n_A_ewrite)))
  have eC_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
  have eCIc_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
  have eB_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
  have eCIb_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
  have nAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.readSSI) ≠ u := by
    intro u hu htu
    have : th.aborted (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_A, htu⟩
    rw [hu] at this; exact absurd this (by simp)
  have hbm : th.beginEvent t ∈ st.history := by
    obtain ⟨e, he, het⟩ := (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).1 haf
    have := cs_bf_mem (fun e => th.beginEvent (th.eventTxn e)) st.history h_CsBegFirst e he
    simpa [het] using this
  have hbt : th.containsEvent st.history (th.beginEvent t) = true :=
    (cs_contains_iff th.containsEvent h_contains_event _ _).2 hbm
  have hRd : ∀ u j, th.readKeys (st.history ++ [th.readEvent t k ver]) u j = true → th.readKeys st.history u j = true ∨ (u = t ∧ j = k) := by
    intro u j hu
    obtain ⟨e, he, h1, h2, h3⟩ := (cs_readKeys_iff th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ _).1 hu
    rcases List.mem_append.1 he with he | he
    · exact Or.inl ((cs_readKeys_iff th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ _).2 ⟨e, he, h1, h2, h3⟩)
    · simp only [List.mem_singleton] at he; subst he
      exact Or.inr ⟨h2.symm.trans (h_read_fields t k ver).2.1, h3.symm.trans (h_read_fields t k ver).2.2.1⟩
  have dk1 : ebegin ≠ ecommit := by grind
  have dk2 : ewrite ≠ ecommit := by grind
  have dk4 : ecommit ≠ eabort := by grind
  have df1 : byWrite ≠ byCommit := by grind
  have df2 : byWrite ≠ byCommittedWrite := by grind
  have df3 : byCommittedWrite ≠ byCommit := by grind
  have newerW : ∀ w, w ≠ t → th.aborted st.history w = false → th.containsEvent st.history (th.writeEvent w k) = true →
      (th.containsEvent st.history (th.commitEvent w) = true → th.chooseIndex st.history (th.beginEvent t) < th.chooseIndex st.history (th.commitEvent w)) →
      (w ≠ t ∧ th.locksHold st.locks w k = true) ∨ th.activeOrFinalized (listSubSeq (th.selectHistory st.history byWrite k) (th.chooseIndex (th.selectHistory st.history byWrite k) (th.writeEvent ver k) + 1) ↑(th.selectHistory st.history byWrite k).length) w = true := by
    intro w hwt hwa hww hcw
    cases hc : th.containsEvent st.history (th.commitEvent w)
    · left
      have hafw : th.activeOrFinalized st.history w = true :=
        (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).2
          ⟨_, (cs_contains_iff th.containsEvent h_contains_event _ _).1 hww, (h_write_fields w k).2.1⟩
      exact ⟨hwt, h_CsLX_hold w k hafw hc hwa hww⟩
    · right
      have hlt := hcw hc
      rcases hverIs with ⟨hht, hvt⟩ | ⟨hht, hW5⟩
      · exfalso
        have htw := h_CsLX_write t k hht
        rcases h_CsF0 t w k (Ne.symm hwt) hna hwa htw hww with ⟨h1, -⟩ | ⟨-, h2⟩
        · rw [hnc] at h1; exact absurd h1 (by simp)
        · omega
      · classical
        exact cs_read_newer dk1 dk2 dk4 df1 df2 df3 h_contains_event h_choose_index h_active_or_finalized
          h_aborted_exact h_history_rank_zero h_history_rank_keep h_history_rank_skip h_history_select_length
          h_history_select_entry h_write_fields h_commit_fields h_begin_fields
          (fun e he => (h_event_rebuild e).2.2.2.2 he) st.history h_CsInj h_CsBegFirst h_CsTermLast h_CsF0
          t w ver k hbt hW5 hc hww hwa hlt
  refine ⟨fun hnma => ⟨fun hno hnh => ?g1, fun hco => ?g2⟩, fun x hx1 hx2 hx3 => ?g3⟩
  case g1 =>
    intro r w k1 hne har haw hrk hwk hc1 hc2
    simp only [eAb_R, eW_R, eC_R, eCIc_R, eCIb_R] at har haw hwk hc1 hc2
    rcases hRd r k1 hrk with hrk' | ⟨hrt, hk1⟩
    · exact h_CsF1_out r w k1 hne har haw hrk' hwk hc1 hc2
    · subst hrt; subst hk1
      rcases newerW w (Ne.symm hne) haw hwk hc2 with ⟨hwt, hh⟩ | hnw'
      · rw [hnh w hwt] at hh; exact absurd hh (by simp)
      · rw [hno w] at hnw'; exact absurd hnw' (by simp)
  case g2 =>
    intro r w k1 hne har haw hrk hwk hc1 hc2 hrt
    simp only [eAb_R, eW_R, eC_R, eCIc_R, eCIb_R] at har haw hwk hc1 hc2
    rcases hRd r k1 hrk with hrk' | ⟨hrt', -⟩
    · exact h_CsF1_out r w k1 hne har haw hrk' hwk hc1 hc2
    · exact absurd hrt'.symm hrt
  case g3 =>
    intro r w k1 hne har haw hrk hwk hc1 hc2
    have hrt := nAb_A r har
    rw [tX_A] at hrt
    simp only [eRK_A, eW_A, eC_A, eCIc_A, eCIb_A] at hrk hwk hc1 hc2
    exact ⟨hrt, h_CsF1_out r w k1 hne (fAb_A r har) (fAb_A w haw) hrk hwk hc1 hc2⟩

@[veil]
theorem Read_CsF1_in (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ]
    [Read_dec_0 :
      veil_delta%
        @CahillSSI.Read._veil_dec_type_0 key txn event (List event) (Finset txn) lockMap waitMap (List txn)
          HistoryFilter EventKind χ (@_root_.CahillSSI.proof_inst.histories event event_inhabited) χ_rep
          HistoryFilter_Enum]
    [Read_dec_1 :
      veil_delta%
        @CahillSSI.Read._veil_dec_type_1 txn key event (List event) (Finset txn) lockMap waitMap (List txn)
          HistoryFilter EventKind χ (@_root_.CahillSSI.proof_inst.histories event event_inhabited) χ_rep
          HistoryFilter_Enum] :
    ∀ (t : txn) (k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Read.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub Read_dec_0 Read_dec_1 t k)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsF1_in ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsF1_in, CsInj, CsBegFirst, CsTermLast, CsF0, CsLX_hold, CsLX_write] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, history_rank_zero, history_rank_keep, history_rank_skip, history_select_length, history_select_entry, event_rebuild])
  intro haf hnc hna hnw hnrk ver hverIs
  have kX_R : th.eventKind (th.readEvent t k ver) = eread := (h_read_fields t k ver).1
  have tX_R := (h_read_fields t k ver).2.1
  have n_R_ebegin : eread ≠ ebegin := by grind
  have n_R_ecommit : eread ≠ ecommit := by grind
  have n_R_eabort : eread ≠ eabort := by grind
  have n_R_ewrite : eread ≠ ewrite := by grind
  have eAb_R : ∀ u, th.aborted (st.history ++ [th.readEvent t k ver]) u = th.aborted st.history u := fun u =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_R] at h1; exact absurd h1 n_R_eabort)
  have fAb_R : ∀ u, th.aborted (st.history ++ [th.readEvent t k ver]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_R : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.readEvent t k ver]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_R : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.readEvent t k ver]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_R : ∀ e, th.containsEvent (st.history ++ [th.readEvent t k ver]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_R : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.readEvent t k ver]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_R : ∀ u j, th.containsEvent (st.history ++ [th.readEvent t k ver]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_R (Ne.symm n_R_ewrite)))
  have eC_R : ∀ u, th.containsEvent (st.history ++ [th.readEvent t k ver]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_R (Ne.symm n_R_ecommit)))
  have eCIc_R : ∀ u, th.chooseIndex (st.history ++ [th.readEvent t k ver]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_R (Ne.symm n_R_ecommit)))
  have eB_R : ∀ u, th.containsEvent (st.history ++ [th.readEvent t k ver]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_R (Ne.symm n_R_ebegin)))
  have eCIb_R : ∀ u, th.chooseIndex (st.history ++ [th.readEvent t k ver]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_R (Ne.symm n_R_ebegin)))
  have kX_A : th.eventKind (th.abortEvent t AbortReason.readSSI) = eabort := (h_abort_fields t AbortReason.readSSI).1
  have tX_A := (h_abort_fields t AbortReason.readSSI).2.1
  have n_A_ebegin : eabort ≠ ebegin := by grind
  have n_A_ecommit : eabort ≠ ecommit := by grind
  have n_A_eread : eabort ≠ eread := by grind
  have n_A_ewrite : eabort ≠ ewrite := by grind
  have eRK_A : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.readSSI]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_A] at h1; exact absurd h1 n_A_eread)
  have fAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_A : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_A : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_A : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_A : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_A : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_A (Ne.symm n_A_ewrite)))
  have eC_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
  have eCIc_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
  have eB_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
  have eCIb_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.readSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
  have nAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.readSSI) ≠ u := by
    intro u hu htu
    have : th.aborted (st.history ++ [th.abortEvent t AbortReason.readSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_A, htu⟩
    rw [hu] at this; exact absurd this (by simp)
  have hbm : th.beginEvent t ∈ st.history := by
    obtain ⟨e, he, het⟩ := (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).1 haf
    have := cs_bf_mem (fun e => th.beginEvent (th.eventTxn e)) st.history h_CsBegFirst e he
    simpa [het] using this
  have hbt : th.containsEvent st.history (th.beginEvent t) = true :=
    (cs_contains_iff th.containsEvent h_contains_event _ _).2 hbm
  have hRd : ∀ u j, th.readKeys (st.history ++ [th.readEvent t k ver]) u j = true → th.readKeys st.history u j = true ∨ (u = t ∧ j = k) := by
    intro u j hu
    obtain ⟨e, he, h1, h2, h3⟩ := (cs_readKeys_iff th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ _).1 hu
    rcases List.mem_append.1 he with he | he
    · exact Or.inl ((cs_readKeys_iff th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ _).2 ⟨e, he, h1, h2, h3⟩)
    · simp only [List.mem_singleton] at he; subst he
      exact Or.inr ⟨h2.symm.trans (h_read_fields t k ver).2.1, h3.symm.trans (h_read_fields t k ver).2.2.1⟩
  have dk1 : ebegin ≠ ecommit := by grind
  have dk2 : ewrite ≠ ecommit := by grind
  have dk4 : ecommit ≠ eabort := by grind
  have df1 : byWrite ≠ byCommit := by grind
  have df2 : byWrite ≠ byCommittedWrite := by grind
  have df3 : byCommittedWrite ≠ byCommit := by grind
  have newerW : ∀ w, w ≠ t → th.aborted st.history w = false → th.containsEvent st.history (th.writeEvent w k) = true →
      (th.containsEvent st.history (th.commitEvent w) = true → th.chooseIndex st.history (th.beginEvent t) < th.chooseIndex st.history (th.commitEvent w)) →
      (w ≠ t ∧ th.locksHold st.locks w k = true) ∨ th.activeOrFinalized (listSubSeq (th.selectHistory st.history byWrite k) (th.chooseIndex (th.selectHistory st.history byWrite k) (th.writeEvent ver k) + 1) ↑(th.selectHistory st.history byWrite k).length) w = true := by
    intro w hwt hwa hww hcw
    cases hc : th.containsEvent st.history (th.commitEvent w)
    · left
      have hafw : th.activeOrFinalized st.history w = true :=
        (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).2
          ⟨_, (cs_contains_iff th.containsEvent h_contains_event _ _).1 hww, (h_write_fields w k).2.1⟩
      exact ⟨hwt, h_CsLX_hold w k hafw hc hwa hww⟩
    · right
      have hlt := hcw hc
      rcases hverIs with ⟨hht, hvt⟩ | ⟨hht, hW5⟩
      · exfalso
        have htw := h_CsLX_write t k hht
        rcases h_CsF0 t w k (Ne.symm hwt) hna hwa htw hww with ⟨h1, -⟩ | ⟨-, h2⟩
        · rw [hnc] at h1; exact absurd h1 (by simp)
        · omega
      · classical
        exact cs_read_newer dk1 dk2 dk4 df1 df2 df3 h_contains_event h_choose_index h_active_or_finalized
          h_aborted_exact h_history_rank_zero h_history_rank_keep h_history_rank_skip h_history_select_length
          h_history_select_entry h_write_fields h_commit_fields h_begin_fields
          (fun e he => (h_event_rebuild e).2.2.2.2 he) st.history h_CsInj h_CsBegFirst h_CsTermLast h_CsF0
          t w ver k hbt hW5 hc hww hwa hlt
  refine ⟨fun hnma => ⟨fun hno hnh => ?g1, fun hco => ?g2⟩, fun x hx1 hx2 hx3 => ?g3⟩
  case g1 =>
    intro r w k1 hne har haw hrk hwk hc1 hc2 hnw' hnh'
    simp only [eAb_R, eW_R, eC_R, eCIc_R, eCIb_R] at har haw hwk hc1 hc2
    rcases hRd r k1 hrk with hrk' | ⟨hrt, hk1⟩
    · exact h_CsF1_in r w k1 hne har haw hrk' hwk hc1 hc2
    · subst hrt; subst hk1
      rcases newerW w (Ne.symm hne) haw hwk hc2 with ⟨hwt, hh⟩ | hnw''
      · rw [hnh' hwt] at hh; exact absurd hh (by simp)
      · rw [hnw'] at hnw''; exact absurd hnw'' (by simp)
  case g2 =>
    intro r w k1 hne har haw hrk hwk hc1 hc2 hnw' hnh'
    simp only [eAb_R, eW_R, eC_R, eCIc_R, eCIb_R] at har haw hwk hc1 hc2
    rcases hRd r k1 hrk with hrk' | ⟨hrt, hk1⟩
    · exact h_CsF1_in r w k1 hne har haw hrk' hwk hc1 hc2
    · subst hrt; subst hk1
      rcases newerW w (Ne.symm hne) haw hwk hc2 with ⟨hwt, hh⟩ | hnw''
      · rw [hnh' hwt] at hh; exact absurd hh (by simp)
      · rw [hnw'] at hnw''; exact absurd hnw'' (by simp)
  case g3 =>
    intro r w k1 hne har haw hrk hwk hc1 hc2
    have hwt := nAb_A w haw
    rw [tX_A] at hwt
    simp only [eRK_A, eW_A, eC_A, eCIc_A, eCIb_A] at hrk hwk hc1 hc2
    exact ⟨hwt, h_CsF1_in r w k1 hne (fAb_A r har) (fAb_A w haw) hrk hwk hc1 hc2⟩

@[veil]
theorem StartWriteMayBlock_CsBegFirst (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ]
    [StartWriteMayBlock_dec_0 :
      veil_delta%
        @CahillSSI.StartWriteMayBlock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ (@_root_.CahillSSI.proof_inst.histories event event_inhabited) χ_rep
          txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq event_inhabited
          (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [StartWriteMayBlock_dec_1 :
      veil_delta%
        @CahillSSI.StartWriteMayBlock._veil_dec_type_1 key txn event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep]
    [helperWriteCanAcquireXLock_dec_0 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [helperWriteCanAcquireXLock_dec_1 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_1 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum] :
    ∀ (t : txn) (k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@StartWriteMayBlock.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
          event_inhabited (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub StartWriteMayBlock_dec_0
          StartWriteMayBlock_dec_1 helperWriteCanAcquireXLock_dec_0 helperWriteCanAcquireXLock_dec_1 t k)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsBegFirst ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsBegFirst] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, wait_graph_reachability, event_rebuild])
  intro haf hnc hna hnw hnh
  have hbm : th.beginEvent t ∈ st.history := by
    obtain ⟨e, he, het⟩ := (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).1 haf
    have := cs_bf_mem (fun e => th.beginEvent (th.eventTxn e)) st.history h_CsBegFirst e he
    simpa [het] using this
  have hbt : th.containsEvent st.history (th.beginEvent t) = true :=
    (cs_contains_iff th.containsEvent h_contains_event _ _).2 hbm
  refine ⟨fun hntw => ⟨fun hnl => ⟨fun hno => ?gW1, fun x0 hx0 hh0 hc0 => ⟨fun hnm => ?gW2, fun x1 hx1 hh1 hc1 hci1 => ?gAw⟩⟩, fun o ho => ?gL⟩, fun x2 hx2 hx3 => ?gAf⟩
  case gW1 => exact cs_bf_append_single (fun e => th.beginEvent (th.eventTxn e)) st.history _ h_CsBegFirst (Or.inl (by rw [(h_write_fields t k).2.1]; exact hbm))
  case gW2 => exact cs_bf_append_single (fun e => th.beginEvent (th.eventTxn e)) st.history _ h_CsBegFirst (Or.inl (by rw [(h_write_fields t k).2.1]; exact hbm))
  case gAw => exact cs_bf_append_single (fun e => th.beginEvent (th.eventTxn e)) st.history _ h_CsBegFirst (Or.inl (by rw [(h_abort_fields t _).2.1]; exact hbm))
  case gAf => exact cs_bf_append_single (fun e => th.beginEvent (th.eventTxn e)) st.history _ h_CsBegFirst (Or.inl (by rw [(h_abort_fields t _).2.1]; exact hbm))
  case gL =>
    by_cases hcyc : th.reachesInWaitGraph st.history st.locks st.waits t k t t = true
    · rw [if_pos hcyc]
      intro toAbort hr1 hr2
      obtain ⟨pp, hp2, hp1, hpl, hpe⟩ := (h_wait_graph_reachability _ _ _ _ _ _ _).1 hr2
      have hdact := (hpe 1 le_rfl (by omega)).1
      rw [hp1] at hdact
      obtain ⟨daf, dnc, dna⟩ := hdact
      have hbD : th.beginEvent toAbort ∈ st.history := by
        obtain ⟨e, he, het⟩ := (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).1 daf
        have := cs_bf_mem (fun e => th.beginEvent (th.eventTxn e)) st.history h_CsBegFirst e he
        simpa [het] using this
      exact cs_bf_append_single (fun e => th.beginEvent (th.eventTxn e)) st.history _ h_CsBegFirst (Or.inl (by rw [(h_abort_fields toAbort _).2.1]; exact hbD))
    · rw [if_neg hcyc]
      exact h_CsBegFirst

@[veil]
theorem StartWriteMayBlock_CsInj (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ]
    [StartWriteMayBlock_dec_0 :
      veil_delta%
        @CahillSSI.StartWriteMayBlock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ (@_root_.CahillSSI.proof_inst.histories event event_inhabited) χ_rep
          txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq event_inhabited
          (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [StartWriteMayBlock_dec_1 :
      veil_delta%
        @CahillSSI.StartWriteMayBlock._veil_dec_type_1 key txn event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep]
    [helperWriteCanAcquireXLock_dec_0 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [helperWriteCanAcquireXLock_dec_1 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_1 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum] :
    ∀ (t : txn) (k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@StartWriteMayBlock.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
          event_inhabited (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub StartWriteMayBlock_dec_0
          StartWriteMayBlock_dec_1 helperWriteCanAcquireXLock_dec_0 helperWriteCanAcquireXLock_dec_1 t k)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsInj ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsInj, CsLX_hold] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, wait_graph_reachability, event_rebuild])
  intro haf hnc hna hnw hnh
  have hAbNot : ∀ u r, th.aborted st.history u = false → th.abortEvent u r ∉ st.history := by
    intro u r hu hm
    have : th.aborted st.history u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, hm, (h_abort_fields u r).1, (h_abort_fields u r).2.1⟩
    rw [hu] at this; exact absurd this (by simp)
  have hWnot : th.writeEvent t k ∉ st.history := by
    intro hm
    have := h_CsLX_hold t k haf hnc hna ((cs_contains_iff th.containsEvent h_contains_event _ _).2 hm)
    rw [hnh] at this; exact absurd this (by simp)
  refine ⟨fun hntw => ⟨fun hnl => ⟨fun hno => ?gW1, fun x0 hx0 hh0 hc0 => ⟨fun hnm => ?gW2, fun x1 hx1 hh1 hc1 hci1 => ?gAw⟩⟩, fun o ho => ?gL⟩, fun x2 hx2 hx3 => ?gAf⟩
  case gW1 => exact cs_inj_append_single st.history _ h_CsInj hWnot
  case gW2 => exact cs_inj_append_single st.history _ h_CsInj hWnot
  case gAw => exact cs_inj_append_single st.history _ h_CsInj (hAbNot t _ hna)
  case gAf => exact cs_inj_append_single st.history _ h_CsInj (hAbNot t _ hna)
  case gL =>
    by_cases hcyc : th.reachesInWaitGraph st.history st.locks st.waits t k t t = true
    · rw [if_pos hcyc]
      intro toAbort hr1 hr2
      obtain ⟨pp, hp2, hp1, hpl, hpe⟩ := (h_wait_graph_reachability _ _ _ _ _ _ _).1 hr2
      have hdact := (hpe 1 le_rfl (by omega)).1
      rw [hp1] at hdact
      obtain ⟨daf, dnc, dna⟩ := hdact
      exact cs_inj_append_single st.history _ h_CsInj (hAbNot toAbort _ dna)
    · rw [if_neg hcyc]
      exact h_CsInj

@[veil]
theorem StartWriteMayBlock_CsTermLast (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ]
    [StartWriteMayBlock_dec_0 :
      veil_delta%
        @CahillSSI.StartWriteMayBlock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ (@_root_.CahillSSI.proof_inst.histories event event_inhabited) χ_rep
          txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq event_inhabited
          (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [StartWriteMayBlock_dec_1 :
      veil_delta%
        @CahillSSI.StartWriteMayBlock._veil_dec_type_1 key txn event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep]
    [helperWriteCanAcquireXLock_dec_0 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [helperWriteCanAcquireXLock_dec_1 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_1 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum] :
    ∀ (t : txn) (k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@StartWriteMayBlock.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
          event_inhabited (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub StartWriteMayBlock_dec_0
          StartWriteMayBlock_dec_1 helperWriteCanAcquireXLock_dec_0 helperWriteCanAcquireXLock_dec_1 t k)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsTermLast ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsTermLast] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, wait_graph_reachability, event_rebuild])
  intro haf hnc hna hnw hnh
  have hntA : ∀ u, th.containsEvent st.history (th.commitEvent u) = false → th.aborted st.history u = false →
      ∀ f ∈ st.history, (th.eventKind f = ecommit ∨ th.eventKind f = eabort) → th.eventTxn f ≠ u := by
    intro u hc ha f hf hk hft
    rcases hk with hk | hk
    · have hfe := (h_event_rebuild f).2.1 hk
      rw [hft] at hfe
      have : th.containsEvent st.history (th.commitEvent u) = true :=
        (cs_contains_iff th.containsEvent h_contains_event _ _).2 (by rw [← hfe]; exact hf)
      rw [hc] at this; exact absurd this (by simp)
    · have : th.aborted st.history u = true :=
        (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2 ⟨f, hf, hk, hft⟩
      rw [ha] at this; exact absurd this (by simp)
  refine ⟨fun hntw => ⟨fun hnl => ⟨fun hno => ?gW1, fun x0 hx0 hh0 hc0 => ⟨fun hnm => ?gW2, fun x1 hx1 hh1 hc1 hci1 => ?gAw⟩⟩, fun o ho => ?gL⟩, fun x2 hx2 hx3 => ?gAf⟩
  case gW1 => exact cs_tl_append_single (fun e => th.eventKind e = ecommit ∨ th.eventKind e = eabort) th.eventTxn st.history _ h_CsTermLast (fun f hf hT => by rw [(h_write_fields t k).2.1]; exact hntA t hnc hna f hf hT)
  case gW2 => exact cs_tl_append_single (fun e => th.eventKind e = ecommit ∨ th.eventKind e = eabort) th.eventTxn st.history _ h_CsTermLast (fun f hf hT => by rw [(h_write_fields t k).2.1]; exact hntA t hnc hna f hf hT)
  case gAw => exact cs_tl_append_single (fun e => th.eventKind e = ecommit ∨ th.eventKind e = eabort) th.eventTxn st.history _ h_CsTermLast (fun f hf hT => by rw [(h_abort_fields t _).2.1]; exact hntA t hnc hna f hf hT)
  case gAf => exact cs_tl_append_single (fun e => th.eventKind e = ecommit ∨ th.eventKind e = eabort) th.eventTxn st.history _ h_CsTermLast (fun f hf hT => by rw [(h_abort_fields t _).2.1]; exact hntA t hnc hna f hf hT)
  case gL =>
    by_cases hcyc : th.reachesInWaitGraph st.history st.locks st.waits t k t t = true
    · rw [if_pos hcyc]
      intro toAbort hr1 hr2
      obtain ⟨pp, hp2, hp1, hpl, hpe⟩ := (h_wait_graph_reachability _ _ _ _ _ _ _).1 hr2
      have hdact := (hpe 1 le_rfl (by omega)).1
      rw [hp1] at hdact
      obtain ⟨daf, dnc, dna⟩ := hdact
      exact cs_tl_append_single (fun e => th.eventKind e = ecommit ∨ th.eventKind e = eabort) th.eventTxn st.history _ h_CsTermLast (fun f hf hT => by rw [(h_abort_fields toAbort _).2.1]; exact hntA toAbort dnc dna f hf hT)
    · rw [if_neg hcyc]
      exact h_CsTermLast

@[veil]
theorem StartWriteMayBlock_CsLX_active (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ]
    [StartWriteMayBlock_dec_0 :
      veil_delta%
        @CahillSSI.StartWriteMayBlock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ (@_root_.CahillSSI.proof_inst.histories event event_inhabited) χ_rep
          txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq event_inhabited
          (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [StartWriteMayBlock_dec_1 :
      veil_delta%
        @CahillSSI.StartWriteMayBlock._veil_dec_type_1 key txn event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep]
    [helperWriteCanAcquireXLock_dec_0 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [helperWriteCanAcquireXLock_dec_1 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_1 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum] :
    ∀ (t : txn) (k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@StartWriteMayBlock.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
          event_inhabited (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub StartWriteMayBlock_dec_0
          StartWriteMayBlock_dec_1 helperWriteCanAcquireXLock_dec_0 helperWriteCanAcquireXLock_dec_1 t k)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsLX_active ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsLX_active] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, wait_graph_reachability, event_rebuild, grant_lock, release_locks, wait_clear_domain, wait_clear_data, wait_set_domain, wait_set_here, wait_set_other])
  intro haf hnc hna hnw hnh
  have kX_W : th.eventKind (th.writeEvent t k) = ewrite := (h_write_fields t k).1
  have tX_W := (h_write_fields t k).2.1
  have n_W_ebegin : ewrite ≠ ebegin := by grind
  have n_W_ecommit : ewrite ≠ ecommit := by grind
  have n_W_eabort : ewrite ≠ eabort := by grind
  have n_W_eread : ewrite ≠ eread := by grind
  have eRK_W : ∀ u j, th.readKeys (st.history ++ [th.writeEvent t k]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_W] at h1; exact absurd h1 n_W_eread)
  have eAb_W : ∀ u, th.aborted (st.history ++ [th.writeEvent t k]) u = th.aborted st.history u := fun u =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_W] at h1; exact absurd h1 n_W_eabort)
  have fAb_W : ∀ u, th.aborted (st.history ++ [th.writeEvent t k]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_W : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.writeEvent t k]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_W : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.writeEvent t k]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_W : ∀ e, th.containsEvent (st.history ++ [th.writeEvent t k]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_W : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.writeEvent t k]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eC_W : ∀ u, th.containsEvent (st.history ++ [th.writeEvent t k]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_W (Ne.symm n_W_ecommit)))
  have eCIc_W : ∀ u, th.chooseIndex (st.history ++ [th.writeEvent t k]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_W (Ne.symm n_W_ecommit)))
  have eB_W : ∀ u, th.containsEvent (st.history ++ [th.writeEvent t k]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_W (Ne.symm n_W_ebegin)))
  have eCIb_W : ∀ u, th.chooseIndex (st.history ++ [th.writeEvent t k]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_W (Ne.symm n_W_ebegin)))
  have hWr_W : ∀ u j, th.containsEvent (st.history ++ [th.writeEvent t k]) (th.writeEvent u j) = true → th.containsEvent st.history (th.writeEvent u j) = true ∨ th.writeEvent u j = th.writeEvent t k := by
    intro u j hu
    have := (cs_contains_iff th.containsEvent h_contains_event _ _).1 hu
    rcases List.mem_append.1 this with h | h
    · exact Or.inl ((cs_contains_iff th.containsEvent h_contains_event _ _).2 h)
    · exact Or.inr (List.mem_singleton.1 h)
  have kX_Aw : th.eventKind (th.abortEvent t AbortReason.writeSSI) = eabort := (h_abort_fields t AbortReason.writeSSI).1
  have tX_Aw := (h_abort_fields t AbortReason.writeSSI).2.1
  have n_Aw_ebegin : eabort ≠ ebegin := by grind
  have n_Aw_ecommit : eabort ≠ ecommit := by grind
  have n_Aw_eread : eabort ≠ eread := by grind
  have n_Aw_ewrite : eabort ≠ ewrite := by grind
  have eRK_Aw : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_Aw] at h1; exact absurd h1 n_Aw_eread)
  have fAb_Aw : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_Aw : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_Aw : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_Aw : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_Aw : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_Aw : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_Aw (Ne.symm n_Aw_ewrite)))
  have eC_Aw : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Aw (Ne.symm n_Aw_ecommit)))
  have eCIc_Aw : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Aw (Ne.symm n_Aw_ecommit)))
  have eB_Aw : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Aw (Ne.symm n_Aw_ebegin)))
  have eCIb_Aw : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Aw (Ne.symm n_Aw_ebegin)))
  have eAbO_Aw : ∀ u, th.eventTxn (th.abortEvent t AbortReason.writeSSI) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = th.aborted st.history u := fun u hu =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
  have nAb_Aw : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.writeSSI) ≠ u := by
    intro u hu htu
    have : th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_Aw, htu⟩
    rw [hu] at this; exact absurd this (by simp)
  have kX_Af : th.eventKind (th.abortEvent t AbortReason.firstCommitterWins) = eabort := (h_abort_fields t AbortReason.firstCommitterWins).1
  have tX_Af := (h_abort_fields t AbortReason.firstCommitterWins).2.1
  have n_Af_ebegin : eabort ≠ ebegin := by grind
  have n_Af_ecommit : eabort ≠ ecommit := by grind
  have n_Af_eread : eabort ≠ eread := by grind
  have n_Af_ewrite : eabort ≠ ewrite := by grind
  have eRK_Af : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_Af] at h1; exact absurd h1 n_Af_eread)
  have fAb_Af : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_Af : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_Af : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_Af : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_Af : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_Af : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_Af (Ne.symm n_Af_ewrite)))
  have eC_Af : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Af (Ne.symm n_Af_ecommit)))
  have eCIc_Af : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Af (Ne.symm n_Af_ecommit)))
  have eB_Af : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Af (Ne.symm n_Af_ebegin)))
  have eCIb_Af : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Af (Ne.symm n_Af_ebegin)))
  have eAbO_Af : ∀ u, th.eventTxn (th.abortEvent t AbortReason.firstCommitterWins) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = th.aborted st.history u := fun u hu =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
  have nAb_Af : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = false → th.eventTxn (th.abortEvent t AbortReason.firstCommitterWins) ≠ u := by
    intro u hu htu
    have : th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_Af, htu⟩
    rw [hu] at this; exact absurd this (by simp)
  refine ⟨fun hntw => ⟨fun hnl => ⟨fun hno => ?gW1, fun x0 hx0 hh0 hc0 => ⟨fun hnm => ?gW2, fun x1 hx1 hh1 hc1 hci1 => ?gAw⟩⟩, fun o ho => ?gL⟩, fun x2 hx2 hx3 => ?gAf⟩
  case gW1 =>
    intro u j hu
    rcases (h_grant_lock _ _ _ _ _).1 hu with h1 | ⟨h1, -⟩
    · obtain ⟨a1, a2, a3⟩ := h_CsLX_active u j h1
      exact ⟨tAF_W u a1, by rw [eC_W]; exact a2, by rw [eAb_W]; exact a3⟩
    · subst h1
      exact ⟨tAF_W _ haf, by rw [eC_W]; exact hnc, by rw [eAb_W]; exact hna⟩
  case gW2 =>
    intro u j hu
    rcases (h_grant_lock _ _ _ _ _).1 hu with h1 | ⟨h1, -⟩
    · obtain ⟨a1, a2, a3⟩ := h_CsLX_active u j h1
      exact ⟨tAF_W u a1, by rw [eC_W]; exact a2, by rw [eAb_W]; exact a3⟩
    · subst h1
      exact ⟨tAF_W _ haf, by rw [eC_W]; exact hnc, by rw [eAb_W]; exact hna⟩
  case gAw =>
    intro u j hu
    obtain ⟨h1, hut⟩ := (h_release_locks _ _ _ _).1 hu
    obtain ⟨a1, a2, a3⟩ := h_CsLX_active u j h1
    exact ⟨tAF_Aw u a1, by rw [eC_Aw]; exact a2, by rw [eAbO_Aw u (by rw [tX_Aw]; exact Ne.symm hut)]; exact a3⟩
  case gAf =>
    intro u j hu
    obtain ⟨h1, hut⟩ := (h_release_locks _ _ _ _).1 hu
    obtain ⟨a1, a2, a3⟩ := h_CsLX_active u j h1
    exact ⟨tAF_Af u a1, by rw [eC_Af]; exact a2, by rw [eAbO_Af u (by rw [tX_Af]; exact Ne.symm hut)]; exact a3⟩
  case gL =>
    by_cases hcyc : th.reachesInWaitGraph st.history st.locks st.waits t k t t = true
    · rw [if_pos hcyc]
      intro toAbort hr1 hr2
      have kX_D : th.eventKind (th.abortEvent toAbort AbortReason.deadlockPrevention) = eabort := (h_abort_fields toAbort AbortReason.deadlockPrevention).1
      have tX_D := (h_abort_fields toAbort AbortReason.deadlockPrevention).2.1
      have n_D_ebegin : eabort ≠ ebegin := by grind
      have n_D_ecommit : eabort ≠ ecommit := by grind
      have n_D_eread : eabort ≠ eread := by grind
      have n_D_ewrite : eabort ≠ ewrite := by grind
      have eRK_D : ∀ u j, th.readKeys (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u j = th.readKeys st.history u j := fun u j =>
        cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
          (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_D] at h1; exact absurd h1 n_D_eread)
      have fAb_D : ∀ u, th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = false → th.aborted st.history u = false := fun u =>
        cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      have tAb_D : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = true := fun u =>
        cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      have tC_D : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) e = true := fun e =>
        cs_contains_append_true th.containsEvent h_contains_event _ _ e
      have fC_D : ∀ e, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) e = false → th.containsEvent st.history e = false := fun e =>
        cs_contains_append_false th.containsEvent h_contains_event _ _ e
      have tAF_D : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = true := fun u =>
        cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
      have eW_D : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
        cs_contains_append_eq th.containsEvent h_contains_event _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_D (Ne.symm n_D_ewrite)))
      have eC_D : ∀ u, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
        cs_contains_append_eq th.containsEvent h_contains_event _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_D (Ne.symm n_D_ecommit)))
      have eCIc_D : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
        cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_D (Ne.symm n_D_ecommit)))
      have eB_D : ∀ u, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
        cs_contains_append_eq th.containsEvent h_contains_event _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_D (Ne.symm n_D_ebegin)))
      have eCIb_D : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
        cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_D (Ne.symm n_D_ebegin)))
      have eAbO_D : ∀ u, th.eventTxn (th.abortEvent toAbort AbortReason.deadlockPrevention) ≠ u → th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = th.aborted st.history u := fun u hu =>
        cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
          (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
      have nAb_D : ∀ u, th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = false → th.eventTxn (th.abortEvent toAbort AbortReason.deadlockPrevention) ≠ u := by
        intro u hu htu
        have : th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
          ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_D, htu⟩
        rw [hu] at this; exact absurd this (by simp)
      by_cases hta : toAbort = t
      · rw [if_pos hta]
        subst hta
        intro u j hu
        obtain ⟨h1, hut⟩ := (h_release_locks _ _ _ _).1 hu
        obtain ⟨a1, a2, a3⟩ := h_CsLX_active u j h1
        exact ⟨tAF_D u a1, by rw [eC_D]; exact a2, by rw [eAbO_D u (by rw [tX_D]; exact Ne.symm hut)]; exact a3⟩
      · rw [if_neg hta]
        intro u j hu
        obtain ⟨h1, hut⟩ := (h_release_locks _ _ _ _).1 hu
        obtain ⟨a1, a2, a3⟩ := h_CsLX_active u j h1
        exact ⟨tAF_D u a1, by rw [eC_D]; exact a2, by rw [eAbO_D u (by rw [tX_D]; exact Ne.symm hut)]; exact a3⟩
    · rw [if_neg hcyc]
      exact h_CsLX_active

@[veil]
theorem StartWriteMayBlock_CsLX_write (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ]
    [StartWriteMayBlock_dec_0 :
      veil_delta%
        @CahillSSI.StartWriteMayBlock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ (@_root_.CahillSSI.proof_inst.histories event event_inhabited) χ_rep
          txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq event_inhabited
          (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [StartWriteMayBlock_dec_1 :
      veil_delta%
        @CahillSSI.StartWriteMayBlock._veil_dec_type_1 key txn event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep]
    [helperWriteCanAcquireXLock_dec_0 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [helperWriteCanAcquireXLock_dec_1 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_1 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum] :
    ∀ (t : txn) (k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@StartWriteMayBlock.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
          event_inhabited (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub StartWriteMayBlock_dec_0
          StartWriteMayBlock_dec_1 helperWriteCanAcquireXLock_dec_0 helperWriteCanAcquireXLock_dec_1 t k)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsLX_write ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsLX_write] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, wait_graph_reachability, event_rebuild, grant_lock, release_locks, wait_clear_domain, wait_clear_data, wait_set_domain, wait_set_here, wait_set_other])
  intro haf hnc hna hnw hnh
  have kX_W : th.eventKind (th.writeEvent t k) = ewrite := (h_write_fields t k).1
  have tX_W := (h_write_fields t k).2.1
  have n_W_ebegin : ewrite ≠ ebegin := by grind
  have n_W_ecommit : ewrite ≠ ecommit := by grind
  have n_W_eabort : ewrite ≠ eabort := by grind
  have n_W_eread : ewrite ≠ eread := by grind
  have eRK_W : ∀ u j, th.readKeys (st.history ++ [th.writeEvent t k]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_W] at h1; exact absurd h1 n_W_eread)
  have eAb_W : ∀ u, th.aborted (st.history ++ [th.writeEvent t k]) u = th.aborted st.history u := fun u =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_W] at h1; exact absurd h1 n_W_eabort)
  have fAb_W : ∀ u, th.aborted (st.history ++ [th.writeEvent t k]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_W : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.writeEvent t k]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_W : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.writeEvent t k]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_W : ∀ e, th.containsEvent (st.history ++ [th.writeEvent t k]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_W : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.writeEvent t k]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eC_W : ∀ u, th.containsEvent (st.history ++ [th.writeEvent t k]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_W (Ne.symm n_W_ecommit)))
  have eCIc_W : ∀ u, th.chooseIndex (st.history ++ [th.writeEvent t k]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_W (Ne.symm n_W_ecommit)))
  have eB_W : ∀ u, th.containsEvent (st.history ++ [th.writeEvent t k]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_W (Ne.symm n_W_ebegin)))
  have eCIb_W : ∀ u, th.chooseIndex (st.history ++ [th.writeEvent t k]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_W (Ne.symm n_W_ebegin)))
  have hWr_W : ∀ u j, th.containsEvent (st.history ++ [th.writeEvent t k]) (th.writeEvent u j) = true → th.containsEvent st.history (th.writeEvent u j) = true ∨ th.writeEvent u j = th.writeEvent t k := by
    intro u j hu
    have := (cs_contains_iff th.containsEvent h_contains_event _ _).1 hu
    rcases List.mem_append.1 this with h | h
    · exact Or.inl ((cs_contains_iff th.containsEvent h_contains_event _ _).2 h)
    · exact Or.inr (List.mem_singleton.1 h)
  have kX_Aw : th.eventKind (th.abortEvent t AbortReason.writeSSI) = eabort := (h_abort_fields t AbortReason.writeSSI).1
  have tX_Aw := (h_abort_fields t AbortReason.writeSSI).2.1
  have n_Aw_ebegin : eabort ≠ ebegin := by grind
  have n_Aw_ecommit : eabort ≠ ecommit := by grind
  have n_Aw_eread : eabort ≠ eread := by grind
  have n_Aw_ewrite : eabort ≠ ewrite := by grind
  have eRK_Aw : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_Aw] at h1; exact absurd h1 n_Aw_eread)
  have fAb_Aw : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_Aw : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_Aw : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_Aw : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_Aw : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_Aw : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_Aw (Ne.symm n_Aw_ewrite)))
  have eC_Aw : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Aw (Ne.symm n_Aw_ecommit)))
  have eCIc_Aw : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Aw (Ne.symm n_Aw_ecommit)))
  have eB_Aw : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Aw (Ne.symm n_Aw_ebegin)))
  have eCIb_Aw : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Aw (Ne.symm n_Aw_ebegin)))
  have eAbO_Aw : ∀ u, th.eventTxn (th.abortEvent t AbortReason.writeSSI) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = th.aborted st.history u := fun u hu =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
  have nAb_Aw : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.writeSSI) ≠ u := by
    intro u hu htu
    have : th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_Aw, htu⟩
    rw [hu] at this; exact absurd this (by simp)
  have kX_Af : th.eventKind (th.abortEvent t AbortReason.firstCommitterWins) = eabort := (h_abort_fields t AbortReason.firstCommitterWins).1
  have tX_Af := (h_abort_fields t AbortReason.firstCommitterWins).2.1
  have n_Af_ebegin : eabort ≠ ebegin := by grind
  have n_Af_ecommit : eabort ≠ ecommit := by grind
  have n_Af_eread : eabort ≠ eread := by grind
  have n_Af_ewrite : eabort ≠ ewrite := by grind
  have eRK_Af : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_Af] at h1; exact absurd h1 n_Af_eread)
  have fAb_Af : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_Af : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_Af : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_Af : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_Af : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_Af : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_Af (Ne.symm n_Af_ewrite)))
  have eC_Af : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Af (Ne.symm n_Af_ecommit)))
  have eCIc_Af : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Af (Ne.symm n_Af_ecommit)))
  have eB_Af : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Af (Ne.symm n_Af_ebegin)))
  have eCIb_Af : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Af (Ne.symm n_Af_ebegin)))
  have eAbO_Af : ∀ u, th.eventTxn (th.abortEvent t AbortReason.firstCommitterWins) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = th.aborted st.history u := fun u hu =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
  have nAb_Af : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = false → th.eventTxn (th.abortEvent t AbortReason.firstCommitterWins) ≠ u := by
    intro u hu htu
    have : th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_Af, htu⟩
    rw [hu] at this; exact absurd this (by simp)
  refine ⟨fun hntw => ⟨fun hnl => ⟨fun hno => ?gW1, fun x0 hx0 hh0 hc0 => ⟨fun hnm => ?gW2, fun x1 hx1 hh1 hc1 hci1 => ?gAw⟩⟩, fun o ho => ?gL⟩, fun x2 hx2 hx3 => ?gAf⟩
  case gW1 =>
    intro u j hu
    rcases (h_grant_lock _ _ _ _ _).1 hu with h1 | ⟨h1, h2⟩
    · exact tC_W _ (h_CsLX_write u j h1)
    · subst h1; subst h2
      exact (cs_contains_iff th.containsEvent h_contains_event _ _).2 (List.mem_append_right _ (List.mem_singleton_self _))
  case gW2 =>
    intro u j hu
    rcases (h_grant_lock _ _ _ _ _).1 hu with h1 | ⟨h1, h2⟩
    · exact tC_W _ (h_CsLX_write u j h1)
    · subst h1; subst h2
      exact (cs_contains_iff th.containsEvent h_contains_event _ _).2 (List.mem_append_right _ (List.mem_singleton_self _))
  case gAw =>
    intro u j hu
    exact tC_Aw _ (h_CsLX_write u j ((h_release_locks _ _ _ _).1 hu).1)
  case gAf =>
    intro u j hu
    exact tC_Af _ (h_CsLX_write u j ((h_release_locks _ _ _ _).1 hu).1)
  case gL =>
    by_cases hcyc : th.reachesInWaitGraph st.history st.locks st.waits t k t t = true
    · rw [if_pos hcyc]
      intro toAbort hr1 hr2
      have kX_D : th.eventKind (th.abortEvent toAbort AbortReason.deadlockPrevention) = eabort := (h_abort_fields toAbort AbortReason.deadlockPrevention).1
      have tX_D := (h_abort_fields toAbort AbortReason.deadlockPrevention).2.1
      have n_D_ebegin : eabort ≠ ebegin := by grind
      have n_D_ecommit : eabort ≠ ecommit := by grind
      have n_D_eread : eabort ≠ eread := by grind
      have n_D_ewrite : eabort ≠ ewrite := by grind
      have eRK_D : ∀ u j, th.readKeys (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u j = th.readKeys st.history u j := fun u j =>
        cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
          (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_D] at h1; exact absurd h1 n_D_eread)
      have fAb_D : ∀ u, th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = false → th.aborted st.history u = false := fun u =>
        cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      have tAb_D : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = true := fun u =>
        cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      have tC_D : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) e = true := fun e =>
        cs_contains_append_true th.containsEvent h_contains_event _ _ e
      have fC_D : ∀ e, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) e = false → th.containsEvent st.history e = false := fun e =>
        cs_contains_append_false th.containsEvent h_contains_event _ _ e
      have tAF_D : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = true := fun u =>
        cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
      have eW_D : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
        cs_contains_append_eq th.containsEvent h_contains_event _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_D (Ne.symm n_D_ewrite)))
      have eC_D : ∀ u, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
        cs_contains_append_eq th.containsEvent h_contains_event _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_D (Ne.symm n_D_ecommit)))
      have eCIc_D : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
        cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_D (Ne.symm n_D_ecommit)))
      have eB_D : ∀ u, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
        cs_contains_append_eq th.containsEvent h_contains_event _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_D (Ne.symm n_D_ebegin)))
      have eCIb_D : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
        cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_D (Ne.symm n_D_ebegin)))
      have eAbO_D : ∀ u, th.eventTxn (th.abortEvent toAbort AbortReason.deadlockPrevention) ≠ u → th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = th.aborted st.history u := fun u hu =>
        cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
          (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
      have nAb_D : ∀ u, th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = false → th.eventTxn (th.abortEvent toAbort AbortReason.deadlockPrevention) ≠ u := by
        intro u hu htu
        have : th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
          ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_D, htu⟩
        rw [hu] at this; exact absurd this (by simp)
      by_cases hta : toAbort = t
      · rw [if_pos hta]
        subst hta
        intro u j hu
        exact tC_D _ (h_CsLX_write u j ((h_release_locks _ _ _ _).1 hu).1)
      · rw [if_neg hta]
        intro u j hu
        exact tC_D _ (h_CsLX_write u j ((h_release_locks _ _ _ _).1 hu).1)
    · rw [if_neg hcyc]
      exact h_CsLX_write

@[veil]
theorem StartWriteMayBlock_CsLX_hold (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ]
    [StartWriteMayBlock_dec_0 :
      veil_delta%
        @CahillSSI.StartWriteMayBlock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ (@_root_.CahillSSI.proof_inst.histories event event_inhabited) χ_rep
          txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq event_inhabited
          (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [StartWriteMayBlock_dec_1 :
      veil_delta%
        @CahillSSI.StartWriteMayBlock._veil_dec_type_1 key txn event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep]
    [helperWriteCanAcquireXLock_dec_0 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [helperWriteCanAcquireXLock_dec_1 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_1 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum] :
    ∀ (t : txn) (k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@StartWriteMayBlock.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
          event_inhabited (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub StartWriteMayBlock_dec_0
          StartWriteMayBlock_dec_1 helperWriteCanAcquireXLock_dec_0 helperWriteCanAcquireXLock_dec_1 t k)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsLX_hold ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsLX_hold] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, wait_graph_reachability, event_rebuild, grant_lock, release_locks, wait_clear_domain, wait_clear_data, wait_set_domain, wait_set_here, wait_set_other])
  intro haf hnc hna hnw hnh
  have kX_W : th.eventKind (th.writeEvent t k) = ewrite := (h_write_fields t k).1
  have tX_W := (h_write_fields t k).2.1
  have n_W_ebegin : ewrite ≠ ebegin := by grind
  have n_W_ecommit : ewrite ≠ ecommit := by grind
  have n_W_eabort : ewrite ≠ eabort := by grind
  have n_W_eread : ewrite ≠ eread := by grind
  have eRK_W : ∀ u j, th.readKeys (st.history ++ [th.writeEvent t k]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_W] at h1; exact absurd h1 n_W_eread)
  have eAb_W : ∀ u, th.aborted (st.history ++ [th.writeEvent t k]) u = th.aborted st.history u := fun u =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_W] at h1; exact absurd h1 n_W_eabort)
  have fAb_W : ∀ u, th.aborted (st.history ++ [th.writeEvent t k]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_W : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.writeEvent t k]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_W : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.writeEvent t k]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_W : ∀ e, th.containsEvent (st.history ++ [th.writeEvent t k]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_W : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.writeEvent t k]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eC_W : ∀ u, th.containsEvent (st.history ++ [th.writeEvent t k]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_W (Ne.symm n_W_ecommit)))
  have eCIc_W : ∀ u, th.chooseIndex (st.history ++ [th.writeEvent t k]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_W (Ne.symm n_W_ecommit)))
  have eB_W : ∀ u, th.containsEvent (st.history ++ [th.writeEvent t k]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_W (Ne.symm n_W_ebegin)))
  have eCIb_W : ∀ u, th.chooseIndex (st.history ++ [th.writeEvent t k]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_W (Ne.symm n_W_ebegin)))
  have hWr_W : ∀ u j, th.containsEvent (st.history ++ [th.writeEvent t k]) (th.writeEvent u j) = true → th.containsEvent st.history (th.writeEvent u j) = true ∨ th.writeEvent u j = th.writeEvent t k := by
    intro u j hu
    have := (cs_contains_iff th.containsEvent h_contains_event _ _).1 hu
    rcases List.mem_append.1 this with h | h
    · exact Or.inl ((cs_contains_iff th.containsEvent h_contains_event _ _).2 h)
    · exact Or.inr (List.mem_singleton.1 h)
  have kX_Aw : th.eventKind (th.abortEvent t AbortReason.writeSSI) = eabort := (h_abort_fields t AbortReason.writeSSI).1
  have tX_Aw := (h_abort_fields t AbortReason.writeSSI).2.1
  have n_Aw_ebegin : eabort ≠ ebegin := by grind
  have n_Aw_ecommit : eabort ≠ ecommit := by grind
  have n_Aw_eread : eabort ≠ eread := by grind
  have n_Aw_ewrite : eabort ≠ ewrite := by grind
  have eRK_Aw : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_Aw] at h1; exact absurd h1 n_Aw_eread)
  have fAb_Aw : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_Aw : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_Aw : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_Aw : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_Aw : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_Aw : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_Aw (Ne.symm n_Aw_ewrite)))
  have eC_Aw : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Aw (Ne.symm n_Aw_ecommit)))
  have eCIc_Aw : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Aw (Ne.symm n_Aw_ecommit)))
  have eB_Aw : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Aw (Ne.symm n_Aw_ebegin)))
  have eCIb_Aw : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Aw (Ne.symm n_Aw_ebegin)))
  have eAbO_Aw : ∀ u, th.eventTxn (th.abortEvent t AbortReason.writeSSI) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = th.aborted st.history u := fun u hu =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
  have nAb_Aw : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.writeSSI) ≠ u := by
    intro u hu htu
    have : th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_Aw, htu⟩
    rw [hu] at this; exact absurd this (by simp)
  have kX_Af : th.eventKind (th.abortEvent t AbortReason.firstCommitterWins) = eabort := (h_abort_fields t AbortReason.firstCommitterWins).1
  have tX_Af := (h_abort_fields t AbortReason.firstCommitterWins).2.1
  have n_Af_ebegin : eabort ≠ ebegin := by grind
  have n_Af_ecommit : eabort ≠ ecommit := by grind
  have n_Af_eread : eabort ≠ eread := by grind
  have n_Af_ewrite : eabort ≠ ewrite := by grind
  have eRK_Af : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_Af] at h1; exact absurd h1 n_Af_eread)
  have fAb_Af : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_Af : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_Af : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_Af : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_Af : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_Af : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_Af (Ne.symm n_Af_ewrite)))
  have eC_Af : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Af (Ne.symm n_Af_ecommit)))
  have eCIc_Af : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Af (Ne.symm n_Af_ecommit)))
  have eB_Af : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Af (Ne.symm n_Af_ebegin)))
  have eCIb_Af : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Af (Ne.symm n_Af_ebegin)))
  have eAbO_Af : ∀ u, th.eventTxn (th.abortEvent t AbortReason.firstCommitterWins) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = th.aborted st.history u := fun u hu =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
  have nAb_Af : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = false → th.eventTxn (th.abortEvent t AbortReason.firstCommitterWins) ≠ u := by
    intro u hu htu
    have : th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_Af, htu⟩
    rw [hu] at this; exact absurd this (by simp)
  refine ⟨fun hntw => ⟨fun hnl => ⟨fun hno => ?gW1, fun x0 hx0 hh0 hc0 => ⟨fun hnm => ?gW2, fun x1 hx1 hh1 hc1 hci1 => ?gAw⟩⟩, fun o ho => ?gL⟩, fun x2 hx2 hx3 => ?gAf⟩
  case gW1 =>
    intro u j a1 a2 a3 hwr
    rcases hWr_W u j hwr with hw' | hw'
    · have hafu : th.activeOrFinalized st.history u = true :=
        (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).2
          ⟨_, (cs_contains_iff th.containsEvent h_contains_event _ _).1 hw', (h_write_fields u j).2.1⟩
      rw [eC_W] at a2; rw [eAb_W] at a3
      exact (h_grant_lock _ _ _ _ _).2 (Or.inl (h_CsLX_hold u j hafu a2 a3 hw'))
    · have e1 : u = t := by have := congrArg th.eventTxn hw'; rwa [(h_write_fields _ _).2.1, (h_write_fields _ _).2.1] at this
      have e2 : j = k := by have := congrArg th.eventKey hw'; rwa [(h_write_fields _ _).2.2, (h_write_fields _ _).2.2] at this
      exact (h_grant_lock _ _ _ _ _).2 (Or.inr ⟨e1, e2⟩)
  case gW2 =>
    intro u j a1 a2 a3 hwr
    rcases hWr_W u j hwr with hw' | hw'
    · have hafu : th.activeOrFinalized st.history u = true :=
        (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).2
          ⟨_, (cs_contains_iff th.containsEvent h_contains_event _ _).1 hw', (h_write_fields u j).2.1⟩
      rw [eC_W] at a2; rw [eAb_W] at a3
      exact (h_grant_lock _ _ _ _ _).2 (Or.inl (h_CsLX_hold u j hafu a2 a3 hw'))
    · have e1 : u = t := by have := congrArg th.eventTxn hw'; rwa [(h_write_fields _ _).2.1, (h_write_fields _ _).2.1] at this
      have e2 : j = k := by have := congrArg th.eventKey hw'; rwa [(h_write_fields _ _).2.2, (h_write_fields _ _).2.2] at this
      exact (h_grant_lock _ _ _ _ _).2 (Or.inr ⟨e1, e2⟩)
  case gAw =>
    intro u j a1 a2 a3 hwr
    have hut := nAb_Aw u a3
    rw [tX_Aw] at hut
    rw [eW_Aw] at hwr
    have hafu : th.activeOrFinalized st.history u = true :=
      (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).2
        ⟨_, (cs_contains_iff th.containsEvent h_contains_event _ _).1 hwr, (h_write_fields u j).2.1⟩
    rw [eC_Aw] at a2; rw [eAbO_Aw u (by rw [tX_Aw]; exact hut)] at a3
    exact (h_release_locks _ _ _ _).2 ⟨h_CsLX_hold u j hafu a2 a3 hwr, Ne.symm hut⟩
  case gAf =>
    intro u j a1 a2 a3 hwr
    have hut := nAb_Af u a3
    rw [tX_Af] at hut
    rw [eW_Af] at hwr
    have hafu : th.activeOrFinalized st.history u = true :=
      (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).2
        ⟨_, (cs_contains_iff th.containsEvent h_contains_event _ _).1 hwr, (h_write_fields u j).2.1⟩
    rw [eC_Af] at a2; rw [eAbO_Af u (by rw [tX_Af]; exact hut)] at a3
    exact (h_release_locks _ _ _ _).2 ⟨h_CsLX_hold u j hafu a2 a3 hwr, Ne.symm hut⟩
  case gL =>
    by_cases hcyc : th.reachesInWaitGraph st.history st.locks st.waits t k t t = true
    · rw [if_pos hcyc]
      intro toAbort hr1 hr2
      have kX_D : th.eventKind (th.abortEvent toAbort AbortReason.deadlockPrevention) = eabort := (h_abort_fields toAbort AbortReason.deadlockPrevention).1
      have tX_D := (h_abort_fields toAbort AbortReason.deadlockPrevention).2.1
      have n_D_ebegin : eabort ≠ ebegin := by grind
      have n_D_ecommit : eabort ≠ ecommit := by grind
      have n_D_eread : eabort ≠ eread := by grind
      have n_D_ewrite : eabort ≠ ewrite := by grind
      have eRK_D : ∀ u j, th.readKeys (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u j = th.readKeys st.history u j := fun u j =>
        cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
          (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_D] at h1; exact absurd h1 n_D_eread)
      have fAb_D : ∀ u, th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = false → th.aborted st.history u = false := fun u =>
        cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      have tAb_D : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = true := fun u =>
        cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      have tC_D : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) e = true := fun e =>
        cs_contains_append_true th.containsEvent h_contains_event _ _ e
      have fC_D : ∀ e, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) e = false → th.containsEvent st.history e = false := fun e =>
        cs_contains_append_false th.containsEvent h_contains_event _ _ e
      have tAF_D : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = true := fun u =>
        cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
      have eW_D : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
        cs_contains_append_eq th.containsEvent h_contains_event _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_D (Ne.symm n_D_ewrite)))
      have eC_D : ∀ u, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
        cs_contains_append_eq th.containsEvent h_contains_event _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_D (Ne.symm n_D_ecommit)))
      have eCIc_D : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
        cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_D (Ne.symm n_D_ecommit)))
      have eB_D : ∀ u, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
        cs_contains_append_eq th.containsEvent h_contains_event _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_D (Ne.symm n_D_ebegin)))
      have eCIb_D : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
        cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_D (Ne.symm n_D_ebegin)))
      have eAbO_D : ∀ u, th.eventTxn (th.abortEvent toAbort AbortReason.deadlockPrevention) ≠ u → th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = th.aborted st.history u := fun u hu =>
        cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
          (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
      have nAb_D : ∀ u, th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = false → th.eventTxn (th.abortEvent toAbort AbortReason.deadlockPrevention) ≠ u := by
        intro u hu htu
        have : th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
          ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_D, htu⟩
        rw [hu] at this; exact absurd this (by simp)
      by_cases hta : toAbort = t
      · rw [if_pos hta]
        subst hta
        intro u j a1 a2 a3 hwr
        have hut := nAb_D u a3
        rw [tX_D] at hut
        rw [eW_D] at hwr
        have hafu : th.activeOrFinalized st.history u = true :=
          (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).2
            ⟨_, (cs_contains_iff th.containsEvent h_contains_event _ _).1 hwr, (h_write_fields u j).2.1⟩
        rw [eC_D] at a2; rw [eAbO_D u (by rw [tX_D]; exact hut)] at a3
        exact (h_release_locks _ _ _ _).2 ⟨h_CsLX_hold u j hafu a2 a3 hwr, Ne.symm hut⟩
      · rw [if_neg hta]
        intro u j a1 a2 a3 hwr
        have hut := nAb_D u a3
        rw [tX_D] at hut
        rw [eW_D] at hwr
        have hafu : th.activeOrFinalized st.history u = true :=
          (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).2
            ⟨_, (cs_contains_iff th.containsEvent h_contains_event _ _).1 hwr, (h_write_fields u j).2.1⟩
        rw [eC_D] at a2; rw [eAbO_D u (by rw [tX_D]; exact hut)] at a3
        exact (h_release_locks _ _ _ _).2 ⟨h_CsLX_hold u j hafu a2 a3 hwr, Ne.symm hut⟩
    · rw [if_neg hcyc]
      exact h_CsLX_hold

@[veil]
theorem StartWriteMayBlock_CsLS_hold (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ]
    [StartWriteMayBlock_dec_0 :
      veil_delta%
        @CahillSSI.StartWriteMayBlock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ (@_root_.CahillSSI.proof_inst.histories event event_inhabited) χ_rep
          txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq event_inhabited
          (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [StartWriteMayBlock_dec_1 :
      veil_delta%
        @CahillSSI.StartWriteMayBlock._veil_dec_type_1 key txn event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep]
    [helperWriteCanAcquireXLock_dec_0 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [helperWriteCanAcquireXLock_dec_1 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_1 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum] :
    ∀ (t : txn) (k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@StartWriteMayBlock.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
          event_inhabited (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub StartWriteMayBlock_dec_0
          StartWriteMayBlock_dec_1 helperWriteCanAcquireXLock_dec_0 helperWriteCanAcquireXLock_dec_1 t k)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsLS_hold ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsLS_hold] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, wait_graph_reachability, event_rebuild])
  intro haf hnc hna hnw hnh
  have kX_W : th.eventKind (th.writeEvent t k) = ewrite := (h_write_fields t k).1
  have tX_W := (h_write_fields t k).2.1
  have n_W_ebegin : ewrite ≠ ebegin := by grind
  have n_W_ecommit : ewrite ≠ ecommit := by grind
  have n_W_eabort : ewrite ≠ eabort := by grind
  have n_W_eread : ewrite ≠ eread := by grind
  have eRK_W : ∀ u j, th.readKeys (st.history ++ [th.writeEvent t k]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_W] at h1; exact absurd h1 n_W_eread)
  have eAb_W : ∀ u, th.aborted (st.history ++ [th.writeEvent t k]) u = th.aborted st.history u := fun u =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_W] at h1; exact absurd h1 n_W_eabort)
  have fAb_W : ∀ u, th.aborted (st.history ++ [th.writeEvent t k]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_W : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.writeEvent t k]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_W : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.writeEvent t k]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_W : ∀ e, th.containsEvent (st.history ++ [th.writeEvent t k]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_W : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.writeEvent t k]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eC_W : ∀ u, th.containsEvent (st.history ++ [th.writeEvent t k]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_W (Ne.symm n_W_ecommit)))
  have eCIc_W : ∀ u, th.chooseIndex (st.history ++ [th.writeEvent t k]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_W (Ne.symm n_W_ecommit)))
  have eB_W : ∀ u, th.containsEvent (st.history ++ [th.writeEvent t k]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_W (Ne.symm n_W_ebegin)))
  have eCIb_W : ∀ u, th.chooseIndex (st.history ++ [th.writeEvent t k]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_W (Ne.symm n_W_ebegin)))
  have hWr_W : ∀ u j, th.containsEvent (st.history ++ [th.writeEvent t k]) (th.writeEvent u j) = true → th.containsEvent st.history (th.writeEvent u j) = true ∨ th.writeEvent u j = th.writeEvent t k := by
    intro u j hu
    have := (cs_contains_iff th.containsEvent h_contains_event _ _).1 hu
    rcases List.mem_append.1 this with h | h
    · exact Or.inl ((cs_contains_iff th.containsEvent h_contains_event _ _).2 h)
    · exact Or.inr (List.mem_singleton.1 h)
  have kX_Aw : th.eventKind (th.abortEvent t AbortReason.writeSSI) = eabort := (h_abort_fields t AbortReason.writeSSI).1
  have tX_Aw := (h_abort_fields t AbortReason.writeSSI).2.1
  have n_Aw_ebegin : eabort ≠ ebegin := by grind
  have n_Aw_ecommit : eabort ≠ ecommit := by grind
  have n_Aw_eread : eabort ≠ eread := by grind
  have n_Aw_ewrite : eabort ≠ ewrite := by grind
  have eRK_Aw : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_Aw] at h1; exact absurd h1 n_Aw_eread)
  have fAb_Aw : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_Aw : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_Aw : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_Aw : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_Aw : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_Aw : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_Aw (Ne.symm n_Aw_ewrite)))
  have eC_Aw : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Aw (Ne.symm n_Aw_ecommit)))
  have eCIc_Aw : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Aw (Ne.symm n_Aw_ecommit)))
  have eB_Aw : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Aw (Ne.symm n_Aw_ebegin)))
  have eCIb_Aw : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Aw (Ne.symm n_Aw_ebegin)))
  have eAbO_Aw : ∀ u, th.eventTxn (th.abortEvent t AbortReason.writeSSI) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = th.aborted st.history u := fun u hu =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
  have nAb_Aw : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.writeSSI) ≠ u := by
    intro u hu htu
    have : th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_Aw, htu⟩
    rw [hu] at this; exact absurd this (by simp)
  have kX_Af : th.eventKind (th.abortEvent t AbortReason.firstCommitterWins) = eabort := (h_abort_fields t AbortReason.firstCommitterWins).1
  have tX_Af := (h_abort_fields t AbortReason.firstCommitterWins).2.1
  have n_Af_ebegin : eabort ≠ ebegin := by grind
  have n_Af_ecommit : eabort ≠ ecommit := by grind
  have n_Af_eread : eabort ≠ eread := by grind
  have n_Af_ewrite : eabort ≠ ewrite := by grind
  have eRK_Af : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_Af] at h1; exact absurd h1 n_Af_eread)
  have fAb_Af : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_Af : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_Af : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_Af : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_Af : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_Af : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_Af (Ne.symm n_Af_ewrite)))
  have eC_Af : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Af (Ne.symm n_Af_ecommit)))
  have eCIc_Af : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Af (Ne.symm n_Af_ecommit)))
  have eB_Af : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Af (Ne.symm n_Af_ebegin)))
  have eCIb_Af : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Af (Ne.symm n_Af_ebegin)))
  have eAbO_Af : ∀ u, th.eventTxn (th.abortEvent t AbortReason.firstCommitterWins) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = th.aborted st.history u := fun u hu =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
  have nAb_Af : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = false → th.eventTxn (th.abortEvent t AbortReason.firstCommitterWins) ≠ u := by
    intro u hu htu
    have : th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_Af, htu⟩
    rw [hu] at this; exact absurd this (by simp)
  refine ⟨fun hntw => ⟨fun hnl => ⟨fun hno => ?gW1, fun x0 hx0 hh0 hc0 => ⟨fun hnm => ?gW2, fun x1 hx1 hh1 hc1 hci1 => ?gAw⟩⟩, fun o ho => ?gL⟩, fun x2 hx2 hx3 => ?gAf⟩
  case gW1 =>
    intro u j ha hr
    rw [eAb_W] at ha; rw [eRK_W] at hr
    exact h_CsLS_hold u j ha hr
  case gW2 =>
    intro u j ha hr
    rw [eAb_W] at ha; rw [eRK_W] at hr
    exact h_CsLS_hold u j ha hr
  case gAw =>
    intro u j ha hr
    have hut := nAb_Aw u ha
    rw [tX_Aw] at hut
    rw [eAbO_Aw u (by rw [tX_Aw]; exact hut)] at ha; rw [eRK_Aw] at hr
    exact ⟨hut, h_CsLS_hold u j ha hr⟩
  case gAf =>
    intro u j ha hr
    have hut := nAb_Af u ha
    rw [tX_Af] at hut
    rw [eAbO_Af u (by rw [tX_Af]; exact hut)] at ha; rw [eRK_Af] at hr
    exact ⟨hut, h_CsLS_hold u j ha hr⟩
  case gL =>
    by_cases hcyc : th.reachesInWaitGraph st.history st.locks st.waits t k t t = true
    · rw [if_pos hcyc]
      intro toAbort hr1 hr2
      have kX_D : th.eventKind (th.abortEvent toAbort AbortReason.deadlockPrevention) = eabort := (h_abort_fields toAbort AbortReason.deadlockPrevention).1
      have tX_D := (h_abort_fields toAbort AbortReason.deadlockPrevention).2.1
      have n_D_ebegin : eabort ≠ ebegin := by grind
      have n_D_ecommit : eabort ≠ ecommit := by grind
      have n_D_eread : eabort ≠ eread := by grind
      have n_D_ewrite : eabort ≠ ewrite := by grind
      have eRK_D : ∀ u j, th.readKeys (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u j = th.readKeys st.history u j := fun u j =>
        cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
          (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_D] at h1; exact absurd h1 n_D_eread)
      have fAb_D : ∀ u, th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = false → th.aborted st.history u = false := fun u =>
        cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      have tAb_D : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = true := fun u =>
        cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      have tC_D : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) e = true := fun e =>
        cs_contains_append_true th.containsEvent h_contains_event _ _ e
      have fC_D : ∀ e, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) e = false → th.containsEvent st.history e = false := fun e =>
        cs_contains_append_false th.containsEvent h_contains_event _ _ e
      have tAF_D : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = true := fun u =>
        cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
      have eW_D : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
        cs_contains_append_eq th.containsEvent h_contains_event _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_D (Ne.symm n_D_ewrite)))
      have eC_D : ∀ u, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
        cs_contains_append_eq th.containsEvent h_contains_event _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_D (Ne.symm n_D_ecommit)))
      have eCIc_D : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
        cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_D (Ne.symm n_D_ecommit)))
      have eB_D : ∀ u, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
        cs_contains_append_eq th.containsEvent h_contains_event _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_D (Ne.symm n_D_ebegin)))
      have eCIb_D : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
        cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_D (Ne.symm n_D_ebegin)))
      have eAbO_D : ∀ u, th.eventTxn (th.abortEvent toAbort AbortReason.deadlockPrevention) ≠ u → th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = th.aborted st.history u := fun u hu =>
        cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
          (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
      have nAb_D : ∀ u, th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = false → th.eventTxn (th.abortEvent toAbort AbortReason.deadlockPrevention) ≠ u := by
        intro u hu htu
        have : th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
          ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_D, htu⟩
        rw [hu] at this; exact absurd this (by simp)
      intro u j ha hr
      have hut := nAb_D u ha
      rw [tX_D] at hut
      rw [eAbO_D u (by rw [tX_D]; exact hut)] at ha; rw [eRK_D] at hr
      exact ⟨hut, h_CsLS_hold u j ha hr⟩
    · rw [if_neg hcyc]
      exact h_CsLS_hold

@[veil]
theorem StartWriteMayBlock_CsF1_out (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ]
    [StartWriteMayBlock_dec_0 :
      veil_delta%
        @CahillSSI.StartWriteMayBlock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ (@_root_.CahillSSI.proof_inst.histories event event_inhabited) χ_rep
          txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq event_inhabited
          (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [StartWriteMayBlock_dec_1 :
      veil_delta%
        @CahillSSI.StartWriteMayBlock._veil_dec_type_1 key txn event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep]
    [helperWriteCanAcquireXLock_dec_0 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [helperWriteCanAcquireXLock_dec_1 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_1 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum] :
    ∀ (t : txn) (k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@StartWriteMayBlock.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
          event_inhabited (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub StartWriteMayBlock_dec_0
          StartWriteMayBlock_dec_1 helperWriteCanAcquireXLock_dec_0 helperWriteCanAcquireXLock_dec_1 t k)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsF1_out ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsF1_out, CsLS_hold, CsBegFirst] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, wait_graph_reachability, event_rebuild])
  intro haf hnc hna hnw hnh
  have hbm : th.beginEvent t ∈ st.history := by
    obtain ⟨e, he, het⟩ := (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).1 haf
    have := cs_bf_mem (fun e => th.beginEvent (th.eventTxn e)) st.history h_CsBegFirst e he
    simpa [het] using this
  have hbt : th.containsEvent st.history (th.beginEvent t) = true :=
    (cs_contains_iff th.containsEvent h_contains_event _ _).2 hbm
  have kX_W : th.eventKind (th.writeEvent t k) = ewrite := (h_write_fields t k).1
  have tX_W := (h_write_fields t k).2.1
  have n_W_ebegin : ewrite ≠ ebegin := by grind
  have n_W_ecommit : ewrite ≠ ecommit := by grind
  have n_W_eabort : ewrite ≠ eabort := by grind
  have n_W_eread : ewrite ≠ eread := by grind
  have eRK_W : ∀ u j, th.readKeys (st.history ++ [th.writeEvent t k]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_W] at h1; exact absurd h1 n_W_eread)
  have eAb_W : ∀ u, th.aborted (st.history ++ [th.writeEvent t k]) u = th.aborted st.history u := fun u =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_W] at h1; exact absurd h1 n_W_eabort)
  have fAb_W : ∀ u, th.aborted (st.history ++ [th.writeEvent t k]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_W : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.writeEvent t k]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_W : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.writeEvent t k]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_W : ∀ e, th.containsEvent (st.history ++ [th.writeEvent t k]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_W : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.writeEvent t k]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eC_W : ∀ u, th.containsEvent (st.history ++ [th.writeEvent t k]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_W (Ne.symm n_W_ecommit)))
  have eCIc_W : ∀ u, th.chooseIndex (st.history ++ [th.writeEvent t k]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_W (Ne.symm n_W_ecommit)))
  have eB_W : ∀ u, th.containsEvent (st.history ++ [th.writeEvent t k]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_W (Ne.symm n_W_ebegin)))
  have eCIb_W : ∀ u, th.chooseIndex (st.history ++ [th.writeEvent t k]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_W (Ne.symm n_W_ebegin)))
  have hWr_W : ∀ u j, th.containsEvent (st.history ++ [th.writeEvent t k]) (th.writeEvent u j) = true → th.containsEvent st.history (th.writeEvent u j) = true ∨ th.writeEvent u j = th.writeEvent t k := by
    intro u j hu
    have := (cs_contains_iff th.containsEvent h_contains_event _ _).1 hu
    rcases List.mem_append.1 this with h | h
    · exact Or.inl ((cs_contains_iff th.containsEvent h_contains_event _ _).2 h)
    · exact Or.inr (List.mem_singleton.1 h)
  have kX_Aw : th.eventKind (th.abortEvent t AbortReason.writeSSI) = eabort := (h_abort_fields t AbortReason.writeSSI).1
  have tX_Aw := (h_abort_fields t AbortReason.writeSSI).2.1
  have n_Aw_ebegin : eabort ≠ ebegin := by grind
  have n_Aw_ecommit : eabort ≠ ecommit := by grind
  have n_Aw_eread : eabort ≠ eread := by grind
  have n_Aw_ewrite : eabort ≠ ewrite := by grind
  have eRK_Aw : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_Aw] at h1; exact absurd h1 n_Aw_eread)
  have fAb_Aw : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_Aw : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_Aw : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_Aw : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_Aw : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_Aw : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_Aw (Ne.symm n_Aw_ewrite)))
  have eC_Aw : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Aw (Ne.symm n_Aw_ecommit)))
  have eCIc_Aw : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Aw (Ne.symm n_Aw_ecommit)))
  have eB_Aw : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Aw (Ne.symm n_Aw_ebegin)))
  have eCIb_Aw : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Aw (Ne.symm n_Aw_ebegin)))
  have eAbO_Aw : ∀ u, th.eventTxn (th.abortEvent t AbortReason.writeSSI) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = th.aborted st.history u := fun u hu =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
  have nAb_Aw : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.writeSSI) ≠ u := by
    intro u hu htu
    have : th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_Aw, htu⟩
    rw [hu] at this; exact absurd this (by simp)
  have kX_Af : th.eventKind (th.abortEvent t AbortReason.firstCommitterWins) = eabort := (h_abort_fields t AbortReason.firstCommitterWins).1
  have tX_Af := (h_abort_fields t AbortReason.firstCommitterWins).2.1
  have n_Af_ebegin : eabort ≠ ebegin := by grind
  have n_Af_ecommit : eabort ≠ ecommit := by grind
  have n_Af_eread : eabort ≠ eread := by grind
  have n_Af_ewrite : eabort ≠ ewrite := by grind
  have eRK_Af : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_Af] at h1; exact absurd h1 n_Af_eread)
  have fAb_Af : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_Af : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_Af : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_Af : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_Af : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_Af : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_Af (Ne.symm n_Af_ewrite)))
  have eC_Af : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Af (Ne.symm n_Af_ecommit)))
  have eCIc_Af : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Af (Ne.symm n_Af_ecommit)))
  have eB_Af : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Af (Ne.symm n_Af_ebegin)))
  have eCIb_Af : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Af (Ne.symm n_Af_ebegin)))
  have eAbO_Af : ∀ u, th.eventTxn (th.abortEvent t AbortReason.firstCommitterWins) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = th.aborted st.history u := fun u hu =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
  have nAb_Af : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = false → th.eventTxn (th.abortEvent t AbortReason.firstCommitterWins) ≠ u := by
    intro u hu htu
    have : th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_Af, htu⟩
    rw [hu] at this; exact absurd this (by simp)
  refine ⟨fun hntw => ⟨fun hnl => ⟨fun hno => ?gW1, fun x0 hx0 hh0 hc0 => ⟨fun hnm => ?gW2, fun x1 hx1 hh1 hc1 hci1 => ?gAw⟩⟩, fun o ho => ?gL⟩, fun x2 hx2 hx3 => ?gAf⟩
  case gW1 =>
    intro r w j hne har haw hrk hwk hc1 hc2
    simp only [eAb_W, eRK_W, eC_W, eCIc_W, eCIb_W] at har haw hrk hc1 hc2
    rcases hWr_W w j hwk with hwk' | hwk'
    · exact h_CsF1_out r w j hne har haw hrk hwk' hc1 hc2
    · have e1 : w = t := by have := congrArg th.eventTxn hwk'; rwa [(h_write_fields _ _).2.1, tX_W] at this
      have e2 : j = k := by have := congrArg th.eventKey hwk'; rwa [(h_write_fields _ _).2.2, (h_write_fields _ _).2.2] at this
      subst e2; subst e1
      have hrh := h_CsLS_hold r _ har hrk
      obtain ⟨hcr, hle⟩ := hno r hne hrh
      have := hc1 hcr
      rw [if_pos hcr, if_pos hbt] at hle; omega
  case gW2 =>
    intro r w j hne har haw hrk hwk hc1 hc2 hx
    simp only [eAb_W, eRK_W, eC_W, eCIc_W, eCIb_W] at har haw hrk hc1 hc2
    rcases hWr_W w j hwk with hwk' | hwk'
    · exact h_CsF1_out r w j hne har haw hrk hwk' hc1 hc2
    · have e1 : w = t := by have := congrArg th.eventTxn hwk'; rwa [(h_write_fields _ _).2.1, tX_W] at this
      have e2 : j = k := by have := congrArg th.eventKey hwk'; rwa [(h_write_fields _ _).2.2, (h_write_fields _ _).2.2] at this
      subst e2; subst e1
      have hrh := h_CsLS_hold r _ har hrk
      obtain ⟨hcr, hle⟩ := hx hne hrh
      have := hc1 hcr
      rw [if_pos hcr, if_pos hbt] at hle; omega
  case gAw =>
    intro r w j hne har haw hrk hwk hc1 hc2
    have hxt := nAb_Aw r har
    rw [tX_Aw] at hxt
    simp only [eRK_Aw, eW_Aw, eC_Aw, eCIc_Aw, eCIb_Aw] at hrk hwk hc1 hc2
    exact ⟨hxt, h_CsF1_out r w j hne (fAb_Aw r har) (fAb_Aw w haw) hrk hwk hc1 hc2⟩
  case gAf =>
    intro r w j hne har haw hrk hwk hc1 hc2
    have hxt := nAb_Af r har
    rw [tX_Af] at hxt
    simp only [eRK_Af, eW_Af, eC_Af, eCIc_Af, eCIb_Af] at hrk hwk hc1 hc2
    exact ⟨hxt, h_CsF1_out r w j hne (fAb_Af r har) (fAb_Af w haw) hrk hwk hc1 hc2⟩
  case gL =>
    by_cases hcyc : th.reachesInWaitGraph st.history st.locks st.waits t k t t = true
    · rw [if_pos hcyc]
      intro toAbort hr1 hr2
      have kX_D : th.eventKind (th.abortEvent toAbort AbortReason.deadlockPrevention) = eabort := (h_abort_fields toAbort AbortReason.deadlockPrevention).1
      have tX_D := (h_abort_fields toAbort AbortReason.deadlockPrevention).2.1
      have n_D_ebegin : eabort ≠ ebegin := by grind
      have n_D_ecommit : eabort ≠ ecommit := by grind
      have n_D_eread : eabort ≠ eread := by grind
      have n_D_ewrite : eabort ≠ ewrite := by grind
      have eRK_D : ∀ u j, th.readKeys (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u j = th.readKeys st.history u j := fun u j =>
        cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
          (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_D] at h1; exact absurd h1 n_D_eread)
      have fAb_D : ∀ u, th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = false → th.aborted st.history u = false := fun u =>
        cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      have tAb_D : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = true := fun u =>
        cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      have tC_D : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) e = true := fun e =>
        cs_contains_append_true th.containsEvent h_contains_event _ _ e
      have fC_D : ∀ e, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) e = false → th.containsEvent st.history e = false := fun e =>
        cs_contains_append_false th.containsEvent h_contains_event _ _ e
      have tAF_D : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = true := fun u =>
        cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
      have eW_D : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
        cs_contains_append_eq th.containsEvent h_contains_event _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_D (Ne.symm n_D_ewrite)))
      have eC_D : ∀ u, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
        cs_contains_append_eq th.containsEvent h_contains_event _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_D (Ne.symm n_D_ecommit)))
      have eCIc_D : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
        cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_D (Ne.symm n_D_ecommit)))
      have eB_D : ∀ u, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
        cs_contains_append_eq th.containsEvent h_contains_event _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_D (Ne.symm n_D_ebegin)))
      have eCIb_D : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
        cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_D (Ne.symm n_D_ebegin)))
      have eAbO_D : ∀ u, th.eventTxn (th.abortEvent toAbort AbortReason.deadlockPrevention) ≠ u → th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = th.aborted st.history u := fun u hu =>
        cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
          (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
      have nAb_D : ∀ u, th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = false → th.eventTxn (th.abortEvent toAbort AbortReason.deadlockPrevention) ≠ u := by
        intro u hu htu
        have : th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
          ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_D, htu⟩
        rw [hu] at this; exact absurd this (by simp)
      intro r w j hne har haw hrk hwk hc1 hc2
      have hxt := nAb_D r har
      rw [tX_D] at hxt
      simp only [eRK_D, eW_D, eC_D, eCIc_D, eCIb_D] at hrk hwk hc1 hc2
      exact ⟨hxt, h_CsF1_out r w j hne (fAb_D r har) (fAb_D w haw) hrk hwk hc1 hc2⟩
    · rw [if_neg hcyc]
      exact h_CsF1_out

@[veil]
theorem StartWriteMayBlock_CsF0 (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ]
    [StartWriteMayBlock_dec_0 :
      veil_delta%
        @CahillSSI.StartWriteMayBlock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ (@_root_.CahillSSI.proof_inst.histories event event_inhabited) χ_rep
          txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq event_inhabited
          (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [StartWriteMayBlock_dec_1 :
      veil_delta%
        @CahillSSI.StartWriteMayBlock._veil_dec_type_1 key txn event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep]
    [helperWriteCanAcquireXLock_dec_0 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [helperWriteCanAcquireXLock_dec_1 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_1 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum] :
    ∀ (t : txn) (k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@StartWriteMayBlock.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
          event_inhabited (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub StartWriteMayBlock_dec_0
          StartWriteMayBlock_dec_1 helperWriteCanAcquireXLock_dec_0 helperWriteCanAcquireXLock_dec_1 t k)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsF0 ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsF0, CsLX_hold, CsInj, CsBegFirst] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, wait_graph_reachability, event_rebuild])
  intro haf hnc hna hnw hnh
  have hn : st.history.Nodup := (cs_inj_iff_nodup st.history).1 h_CsInj
  have hbm : th.beginEvent t ∈ st.history := by
    obtain ⟨e, he, het⟩ := (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).1 haf
    have := cs_bf_mem (fun e => th.beginEvent (th.eventTxn e)) st.history h_CsBegFirst e he
    simpa [het] using this
  have hbt : th.containsEvent st.history (th.beginEvent t) = true :=
    (cs_contains_iff th.containsEvent h_contains_event _ _).2 hbm
  have since_lt : (∀ x, th.containsEvent (listSubSeq st.history (th.chooseIndex st.history (th.beginEvent t)) ↑st.history.length) (th.commitEvent x) = true → th.containsEvent st.history (th.writeEvent x k) = false) →
      ∀ c, th.containsEvent st.history (th.commitEvent c) = true → th.containsEvent st.history (th.writeEvent c k) = true →
        th.chooseIndex st.history (th.commitEvent c) < th.chooseIndex st.history (th.beginEvent t) := by
    intro hntw c hc hw
    have hcm := (cs_contains_iff th.containsEvent h_contains_event _ _).1 hc
    have hnot : th.commitEvent c ∉ (listSubSeq st.history (th.chooseIndex st.history (th.beginEvent t)) ↑st.history.length) := by
      intro hm
      have := hntw c ((cs_contains_iff th.containsEvent h_contains_event _ _).2 hm)
      rw [hw] at this; exact absurd this (by simp)
    classical
    exact cs_since_lt th.chooseIndex h_choose_index st.history hn _ _ hbm hcm hnot
  have cb : (∀ x, th.locksHold st.locks x k = false) → (∀ x, th.containsEvent (listSubSeq st.history (th.chooseIndex st.history (th.beginEvent t)) ↑st.history.length) (th.commitEvent x) = true → th.containsEvent st.history (th.writeEvent x k) = false) →
      ∀ b, th.aborted st.history b = false → th.containsEvent st.history (th.writeEvent b k) = true →
      th.containsEvent st.history (th.commitEvent b) = true ∧ th.chooseIndex st.history (th.commitEvent b) < th.chooseIndex st.history (th.beginEvent t) := by
    intro hnl hntw b hab hwb
    have hcb : th.containsEvent st.history (th.commitEvent b) = true := by
      by_contra hcb
      have hafb : th.activeOrFinalized st.history b = true :=
        (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).2
          ⟨_, (cs_contains_iff th.containsEvent h_contains_event _ _).1 hwb, (h_write_fields _ _).2.1⟩
      have := h_CsLX_hold b _ hafb (by simpa using hcb) hab hwb
      rw [hnl b] at this; exact absurd this (by simp)
    exact ⟨hcb, since_lt hntw b hcb hwb⟩
  have kX_W : th.eventKind (th.writeEvent t k) = ewrite := (h_write_fields t k).1
  have tX_W := (h_write_fields t k).2.1
  have n_W_ebegin : ewrite ≠ ebegin := by grind
  have n_W_ecommit : ewrite ≠ ecommit := by grind
  have n_W_eabort : ewrite ≠ eabort := by grind
  have n_W_eread : ewrite ≠ eread := by grind
  have eRK_W : ∀ u j, th.readKeys (st.history ++ [th.writeEvent t k]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_W] at h1; exact absurd h1 n_W_eread)
  have eAb_W : ∀ u, th.aborted (st.history ++ [th.writeEvent t k]) u = th.aborted st.history u := fun u =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_W] at h1; exact absurd h1 n_W_eabort)
  have fAb_W : ∀ u, th.aborted (st.history ++ [th.writeEvent t k]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_W : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.writeEvent t k]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_W : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.writeEvent t k]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_W : ∀ e, th.containsEvent (st.history ++ [th.writeEvent t k]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_W : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.writeEvent t k]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eC_W : ∀ u, th.containsEvent (st.history ++ [th.writeEvent t k]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_W (Ne.symm n_W_ecommit)))
  have eCIc_W : ∀ u, th.chooseIndex (st.history ++ [th.writeEvent t k]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_W (Ne.symm n_W_ecommit)))
  have eB_W : ∀ u, th.containsEvent (st.history ++ [th.writeEvent t k]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_W (Ne.symm n_W_ebegin)))
  have eCIb_W : ∀ u, th.chooseIndex (st.history ++ [th.writeEvent t k]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_W (Ne.symm n_W_ebegin)))
  have hWr_W : ∀ u j, th.containsEvent (st.history ++ [th.writeEvent t k]) (th.writeEvent u j) = true → th.containsEvent st.history (th.writeEvent u j) = true ∨ th.writeEvent u j = th.writeEvent t k := by
    intro u j hu
    have := (cs_contains_iff th.containsEvent h_contains_event _ _).1 hu
    rcases List.mem_append.1 this with h | h
    · exact Or.inl ((cs_contains_iff th.containsEvent h_contains_event _ _).2 h)
    · exact Or.inr (List.mem_singleton.1 h)
  have kX_Aw : th.eventKind (th.abortEvent t AbortReason.writeSSI) = eabort := (h_abort_fields t AbortReason.writeSSI).1
  have tX_Aw := (h_abort_fields t AbortReason.writeSSI).2.1
  have n_Aw_ebegin : eabort ≠ ebegin := by grind
  have n_Aw_ecommit : eabort ≠ ecommit := by grind
  have n_Aw_eread : eabort ≠ eread := by grind
  have n_Aw_ewrite : eabort ≠ ewrite := by grind
  have eRK_Aw : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_Aw] at h1; exact absurd h1 n_Aw_eread)
  have fAb_Aw : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_Aw : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_Aw : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_Aw : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_Aw : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_Aw : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_Aw (Ne.symm n_Aw_ewrite)))
  have eC_Aw : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Aw (Ne.symm n_Aw_ecommit)))
  have eCIc_Aw : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Aw (Ne.symm n_Aw_ecommit)))
  have eB_Aw : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Aw (Ne.symm n_Aw_ebegin)))
  have eCIb_Aw : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Aw (Ne.symm n_Aw_ebegin)))
  have eAbO_Aw : ∀ u, th.eventTxn (th.abortEvent t AbortReason.writeSSI) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = th.aborted st.history u := fun u hu =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
  have nAb_Aw : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.writeSSI) ≠ u := by
    intro u hu htu
    have : th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_Aw, htu⟩
    rw [hu] at this; exact absurd this (by simp)
  have kX_Af : th.eventKind (th.abortEvent t AbortReason.firstCommitterWins) = eabort := (h_abort_fields t AbortReason.firstCommitterWins).1
  have tX_Af := (h_abort_fields t AbortReason.firstCommitterWins).2.1
  have n_Af_ebegin : eabort ≠ ebegin := by grind
  have n_Af_ecommit : eabort ≠ ecommit := by grind
  have n_Af_eread : eabort ≠ eread := by grind
  have n_Af_ewrite : eabort ≠ ewrite := by grind
  have eRK_Af : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_Af] at h1; exact absurd h1 n_Af_eread)
  have fAb_Af : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_Af : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_Af : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_Af : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_Af : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_Af : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_Af (Ne.symm n_Af_ewrite)))
  have eC_Af : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Af (Ne.symm n_Af_ecommit)))
  have eCIc_Af : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Af (Ne.symm n_Af_ecommit)))
  have eB_Af : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Af (Ne.symm n_Af_ebegin)))
  have eCIb_Af : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Af (Ne.symm n_Af_ebegin)))
  have eAbO_Af : ∀ u, th.eventTxn (th.abortEvent t AbortReason.firstCommitterWins) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = th.aborted st.history u := fun u hu =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
  have nAb_Af : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = false → th.eventTxn (th.abortEvent t AbortReason.firstCommitterWins) ≠ u := by
    intro u hu htu
    have : th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_Af, htu⟩
    rw [hu] at this; exact absurd this (by simp)
  refine ⟨fun hntw => ⟨fun hnl => ⟨fun hno => ?gW1, fun x0 hx0 hh0 hc0 => ⟨fun hnm => ?gW2, fun x1 hx1 hh1 hc1 hci1 => ?gAw⟩⟩, fun o ho => ?gL⟩, fun x2 hx2 hx3 => ?gAf⟩
  case gW1 =>
    intro a b j hne haa hab hwa hwb
    simp only [eAb_W, eC_W, eCIc_W, eCIb_W] at haa hab ⊢
    rcases hWr_W a j hwa with hwa' | hwa' <;> rcases hWr_W b j hwb with hwb' | hwb'
    · exact h_CsF0 a b j hne haa hab hwa' hwb'
    · have e1 : b = t := by have := congrArg th.eventTxn hwb'; rwa [(h_write_fields _ _).2.1, tX_W] at this
      have e2 : j = k := by have := congrArg th.eventKey hwb'; rwa [(h_write_fields _ _).2.2, (h_write_fields _ _).2.2] at this
      subst e2; subst e1
      exact Or.inl (cb hnl hntw a haa hwa')
    · have e1 : a = t := by have := congrArg th.eventTxn hwa'; rwa [(h_write_fields _ _).2.1, tX_W] at this
      have e2 : j = k := by have := congrArg th.eventKey hwa'; rwa [(h_write_fields _ _).2.2, (h_write_fields _ _).2.2] at this
      subst e2; subst e1
      exact Or.inr (cb hnl hntw b hab hwb')
    · have e1 : a = t := by have := congrArg th.eventTxn hwa'; rwa [(h_write_fields _ _).2.1, tX_W] at this
      have e3 : b = t := by have := congrArg th.eventTxn hwb'; rwa [(h_write_fields _ _).2.1, tX_W] at this
      exact absurd (e1.trans e3.symm) hne
  case gW2 =>
    intro a b j hne haa hab hwa hwb
    simp only [eAb_W, eC_W, eCIc_W, eCIb_W] at haa hab ⊢
    rcases hWr_W a j hwa with hwa' | hwa' <;> rcases hWr_W b j hwb with hwb' | hwb'
    · exact h_CsF0 a b j hne haa hab hwa' hwb'
    · have e1 : b = t := by have := congrArg th.eventTxn hwb'; rwa [(h_write_fields _ _).2.1, tX_W] at this
      have e2 : j = k := by have := congrArg th.eventKey hwb'; rwa [(h_write_fields _ _).2.2, (h_write_fields _ _).2.2] at this
      subst e2; subst e1
      exact Or.inl (cb hnl hntw a haa hwa')
    · have e1 : a = t := by have := congrArg th.eventTxn hwa'; rwa [(h_write_fields _ _).2.1, tX_W] at this
      have e2 : j = k := by have := congrArg th.eventKey hwa'; rwa [(h_write_fields _ _).2.2, (h_write_fields _ _).2.2] at this
      subst e2; subst e1
      exact Or.inr (cb hnl hntw b hab hwb')
    · have e1 : a = t := by have := congrArg th.eventTxn hwa'; rwa [(h_write_fields _ _).2.1, tX_W] at this
      have e3 : b = t := by have := congrArg th.eventTxn hwb'; rwa [(h_write_fields _ _).2.1, tX_W] at this
      exact absurd (e1.trans e3.symm) hne
  case gAw =>
    intro a b j hne haa hab hwa hwb
    simp only [eW_Aw, eC_Aw, eCIc_Aw, eCIb_Aw] at hwa hwb ⊢
    exact h_CsF0 a b j hne (fAb_Aw a haa) (fAb_Aw b hab) hwa hwb
  case gAf =>
    intro a b j hne haa hab hwa hwb
    simp only [eW_Af, eC_Af, eCIc_Af, eCIb_Af] at hwa hwb ⊢
    exact h_CsF0 a b j hne (fAb_Af a haa) (fAb_Af b hab) hwa hwb
  case gL =>
    by_cases hcyc : th.reachesInWaitGraph st.history st.locks st.waits t k t t = true
    · rw [if_pos hcyc]
      intro toAbort hr1 hr2
      have kX_D : th.eventKind (th.abortEvent toAbort AbortReason.deadlockPrevention) = eabort := (h_abort_fields toAbort AbortReason.deadlockPrevention).1
      have tX_D := (h_abort_fields toAbort AbortReason.deadlockPrevention).2.1
      have n_D_ebegin : eabort ≠ ebegin := by grind
      have n_D_ecommit : eabort ≠ ecommit := by grind
      have n_D_eread : eabort ≠ eread := by grind
      have n_D_ewrite : eabort ≠ ewrite := by grind
      have eRK_D : ∀ u j, th.readKeys (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u j = th.readKeys st.history u j := fun u j =>
        cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
          (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_D] at h1; exact absurd h1 n_D_eread)
      have fAb_D : ∀ u, th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = false → th.aborted st.history u = false := fun u =>
        cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      have tAb_D : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = true := fun u =>
        cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      have tC_D : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) e = true := fun e =>
        cs_contains_append_true th.containsEvent h_contains_event _ _ e
      have fC_D : ∀ e, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) e = false → th.containsEvent st.history e = false := fun e =>
        cs_contains_append_false th.containsEvent h_contains_event _ _ e
      have tAF_D : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = true := fun u =>
        cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
      have eW_D : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
        cs_contains_append_eq th.containsEvent h_contains_event _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_D (Ne.symm n_D_ewrite)))
      have eC_D : ∀ u, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
        cs_contains_append_eq th.containsEvent h_contains_event _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_D (Ne.symm n_D_ecommit)))
      have eCIc_D : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
        cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_D (Ne.symm n_D_ecommit)))
      have eB_D : ∀ u, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
        cs_contains_append_eq th.containsEvent h_contains_event _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_D (Ne.symm n_D_ebegin)))
      have eCIb_D : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
        cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_D (Ne.symm n_D_ebegin)))
      have eAbO_D : ∀ u, th.eventTxn (th.abortEvent toAbort AbortReason.deadlockPrevention) ≠ u → th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = th.aborted st.history u := fun u hu =>
        cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
          (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
      have nAb_D : ∀ u, th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = false → th.eventTxn (th.abortEvent toAbort AbortReason.deadlockPrevention) ≠ u := by
        intro u hu htu
        have : th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
          ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_D, htu⟩
        rw [hu] at this; exact absurd this (by simp)
      intro a b j hne haa hab hwa hwb
      simp only [eW_D, eC_D, eCIc_D, eCIb_D] at hwa hwb ⊢
      exact h_CsF0 a b j hne (fAb_D a haa) (fAb_D b hab) hwa hwb
    · rw [if_neg hcyc]
      exact h_CsF0

@[veil]
theorem StartWriteMayBlock_CsF1_in (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ]
    [StartWriteMayBlock_dec_0 :
      veil_delta%
        @CahillSSI.StartWriteMayBlock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ (@_root_.CahillSSI.proof_inst.histories event event_inhabited) χ_rep
          txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq event_inhabited
          (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [StartWriteMayBlock_dec_1 :
      veil_delta%
        @CahillSSI.StartWriteMayBlock._veil_dec_type_1 key txn event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep]
    [helperWriteCanAcquireXLock_dec_0 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [helperWriteCanAcquireXLock_dec_1 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_1 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum] :
    ∀ (t : txn) (k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@StartWriteMayBlock.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
          event_inhabited (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub StartWriteMayBlock_dec_0
          StartWriteMayBlock_dec_1 helperWriteCanAcquireXLock_dec_0 helperWriteCanAcquireXLock_dec_1 t k)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsF1_in ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsF1_in, CsLS_hold, CsBegFirst] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, wait_graph_reachability, event_rebuild])
  intro haf hnc hna hnw hnh
  have hbm : th.beginEvent t ∈ st.history := by
    obtain ⟨e, he, het⟩ := (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).1 haf
    have := cs_bf_mem (fun e => th.beginEvent (th.eventTxn e)) st.history h_CsBegFirst e he
    simpa [het] using this
  have hbt : th.containsEvent st.history (th.beginEvent t) = true :=
    (cs_contains_iff th.containsEvent h_contains_event _ _).2 hbm
  have kX_W : th.eventKind (th.writeEvent t k) = ewrite := (h_write_fields t k).1
  have tX_W := (h_write_fields t k).2.1
  have n_W_ebegin : ewrite ≠ ebegin := by grind
  have n_W_ecommit : ewrite ≠ ecommit := by grind
  have n_W_eabort : ewrite ≠ eabort := by grind
  have n_W_eread : ewrite ≠ eread := by grind
  have eRK_W : ∀ u j, th.readKeys (st.history ++ [th.writeEvent t k]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_W] at h1; exact absurd h1 n_W_eread)
  have eAb_W : ∀ u, th.aborted (st.history ++ [th.writeEvent t k]) u = th.aborted st.history u := fun u =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_W] at h1; exact absurd h1 n_W_eabort)
  have fAb_W : ∀ u, th.aborted (st.history ++ [th.writeEvent t k]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_W : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.writeEvent t k]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_W : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.writeEvent t k]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_W : ∀ e, th.containsEvent (st.history ++ [th.writeEvent t k]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_W : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.writeEvent t k]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eC_W : ∀ u, th.containsEvent (st.history ++ [th.writeEvent t k]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_W (Ne.symm n_W_ecommit)))
  have eCIc_W : ∀ u, th.chooseIndex (st.history ++ [th.writeEvent t k]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_W (Ne.symm n_W_ecommit)))
  have eB_W : ∀ u, th.containsEvent (st.history ++ [th.writeEvent t k]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_W (Ne.symm n_W_ebegin)))
  have eCIb_W : ∀ u, th.chooseIndex (st.history ++ [th.writeEvent t k]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_W (Ne.symm n_W_ebegin)))
  have hWr_W : ∀ u j, th.containsEvent (st.history ++ [th.writeEvent t k]) (th.writeEvent u j) = true → th.containsEvent st.history (th.writeEvent u j) = true ∨ th.writeEvent u j = th.writeEvent t k := by
    intro u j hu
    have := (cs_contains_iff th.containsEvent h_contains_event _ _).1 hu
    rcases List.mem_append.1 this with h | h
    · exact Or.inl ((cs_contains_iff th.containsEvent h_contains_event _ _).2 h)
    · exact Or.inr (List.mem_singleton.1 h)
  have kX_Aw : th.eventKind (th.abortEvent t AbortReason.writeSSI) = eabort := (h_abort_fields t AbortReason.writeSSI).1
  have tX_Aw := (h_abort_fields t AbortReason.writeSSI).2.1
  have n_Aw_ebegin : eabort ≠ ebegin := by grind
  have n_Aw_ecommit : eabort ≠ ecommit := by grind
  have n_Aw_eread : eabort ≠ eread := by grind
  have n_Aw_ewrite : eabort ≠ ewrite := by grind
  have eRK_Aw : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_Aw] at h1; exact absurd h1 n_Aw_eread)
  have fAb_Aw : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_Aw : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_Aw : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_Aw : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_Aw : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_Aw : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_Aw (Ne.symm n_Aw_ewrite)))
  have eC_Aw : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Aw (Ne.symm n_Aw_ecommit)))
  have eCIc_Aw : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Aw (Ne.symm n_Aw_ecommit)))
  have eB_Aw : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Aw (Ne.symm n_Aw_ebegin)))
  have eCIb_Aw : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Aw (Ne.symm n_Aw_ebegin)))
  have eAbO_Aw : ∀ u, th.eventTxn (th.abortEvent t AbortReason.writeSSI) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = th.aborted st.history u := fun u hu =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
  have nAb_Aw : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.writeSSI) ≠ u := by
    intro u hu htu
    have : th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_Aw, htu⟩
    rw [hu] at this; exact absurd this (by simp)
  have kX_Af : th.eventKind (th.abortEvent t AbortReason.firstCommitterWins) = eabort := (h_abort_fields t AbortReason.firstCommitterWins).1
  have tX_Af := (h_abort_fields t AbortReason.firstCommitterWins).2.1
  have n_Af_ebegin : eabort ≠ ebegin := by grind
  have n_Af_ecommit : eabort ≠ ecommit := by grind
  have n_Af_eread : eabort ≠ eread := by grind
  have n_Af_ewrite : eabort ≠ ewrite := by grind
  have eRK_Af : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_Af] at h1; exact absurd h1 n_Af_eread)
  have fAb_Af : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_Af : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_Af : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_Af : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_Af : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_Af : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_Af (Ne.symm n_Af_ewrite)))
  have eC_Af : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Af (Ne.symm n_Af_ecommit)))
  have eCIc_Af : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Af (Ne.symm n_Af_ecommit)))
  have eB_Af : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Af (Ne.symm n_Af_ebegin)))
  have eCIb_Af : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Af (Ne.symm n_Af_ebegin)))
  have eAbO_Af : ∀ u, th.eventTxn (th.abortEvent t AbortReason.firstCommitterWins) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = th.aborted st.history u := fun u hu =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
  have nAb_Af : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = false → th.eventTxn (th.abortEvent t AbortReason.firstCommitterWins) ≠ u := by
    intro u hu htu
    have : th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_Af, htu⟩
    rw [hu] at this; exact absurd this (by simp)
  refine ⟨fun hntw => ⟨fun hnl => ⟨fun hno => ?gW1, fun x0 hx0 hh0 hc0 => ⟨fun hnm => ?gW2, fun x1 hx1 hh1 hc1 hci1 => ?gAw⟩⟩, fun o ho => ?gL⟩, fun x2 hx2 hx3 => ?gAf⟩
  case gW1 =>
    intro r w j hne har haw hrk hwk hc1 hc2
    simp only [eAb_W, eRK_W, eC_W, eCIc_W, eCIb_W] at har haw hrk hc1 hc2
    rcases hWr_W w j hwk with hwk' | hwk'
    · exact h_CsF1_in r w j hne har haw hrk hwk' hc1 hc2
    · have e1 : w = t := by have := congrArg th.eventTxn hwk'; rwa [(h_write_fields _ _).2.1, tX_W] at this
      have e2 : j = k := by have := congrArg th.eventKey hwk'; rwa [(h_write_fields _ _).2.2, (h_write_fields _ _).2.2] at this
      subst e2; subst e1
      have hrh := h_CsLS_hold r _ har hrk
      obtain ⟨hcr, hle⟩ := hno r hne hrh
      have := hc1 hcr
      rw [if_pos hcr, if_pos hbt] at hle; omega
  case gW2 =>
    intro r w j hne har haw hrk hwk hc1 hc2 hx
    simp only [eAb_W, eRK_W, eC_W, eCIc_W, eCIb_W] at har haw hrk hc1 hc2
    rcases hWr_W w j hwk with hwk' | hwk'
    · exact h_CsF1_in r w j hne har haw hrk hwk' hc1 hc2
    · have e1 : w = t := by have := congrArg th.eventTxn hwk'; rwa [(h_write_fields _ _).2.1, tX_W] at this
      exact absurd e1.symm hx
  case gAw =>
    intro r w j hne har haw hrk hwk hc1 hc2
    have hxt := nAb_Aw w haw
    rw [tX_Aw] at hxt
    simp only [eRK_Aw, eW_Aw, eC_Aw, eCIc_Aw, eCIb_Aw] at hrk hwk hc1 hc2
    exact ⟨hxt, h_CsF1_in r w j hne (fAb_Aw r har) (fAb_Aw w haw) hrk hwk hc1 hc2⟩
  case gAf =>
    intro r w j hne har haw hrk hwk hc1 hc2
    have hxt := nAb_Af w haw
    rw [tX_Af] at hxt
    simp only [eRK_Af, eW_Af, eC_Af, eCIc_Af, eCIb_Af] at hrk hwk hc1 hc2
    exact ⟨hxt, h_CsF1_in r w j hne (fAb_Af r har) (fAb_Af w haw) hrk hwk hc1 hc2⟩
  case gL =>
    by_cases hcyc : th.reachesInWaitGraph st.history st.locks st.waits t k t t = true
    · rw [if_pos hcyc]
      intro toAbort hr1 hr2
      have kX_D : th.eventKind (th.abortEvent toAbort AbortReason.deadlockPrevention) = eabort := (h_abort_fields toAbort AbortReason.deadlockPrevention).1
      have tX_D := (h_abort_fields toAbort AbortReason.deadlockPrevention).2.1
      have n_D_ebegin : eabort ≠ ebegin := by grind
      have n_D_ecommit : eabort ≠ ecommit := by grind
      have n_D_eread : eabort ≠ eread := by grind
      have n_D_ewrite : eabort ≠ ewrite := by grind
      have eRK_D : ∀ u j, th.readKeys (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u j = th.readKeys st.history u j := fun u j =>
        cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
          (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_D] at h1; exact absurd h1 n_D_eread)
      have fAb_D : ∀ u, th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = false → th.aborted st.history u = false := fun u =>
        cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      have tAb_D : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = true := fun u =>
        cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      have tC_D : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) e = true := fun e =>
        cs_contains_append_true th.containsEvent h_contains_event _ _ e
      have fC_D : ∀ e, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) e = false → th.containsEvent st.history e = false := fun e =>
        cs_contains_append_false th.containsEvent h_contains_event _ _ e
      have tAF_D : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = true := fun u =>
        cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
      have eW_D : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
        cs_contains_append_eq th.containsEvent h_contains_event _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_D (Ne.symm n_D_ewrite)))
      have eC_D : ∀ u, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
        cs_contains_append_eq th.containsEvent h_contains_event _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_D (Ne.symm n_D_ecommit)))
      have eCIc_D : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
        cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_D (Ne.symm n_D_ecommit)))
      have eB_D : ∀ u, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
        cs_contains_append_eq th.containsEvent h_contains_event _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_D (Ne.symm n_D_ebegin)))
      have eCIb_D : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
        cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_D (Ne.symm n_D_ebegin)))
      have eAbO_D : ∀ u, th.eventTxn (th.abortEvent toAbort AbortReason.deadlockPrevention) ≠ u → th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = th.aborted st.history u := fun u hu =>
        cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
          (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
      have nAb_D : ∀ u, th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = false → th.eventTxn (th.abortEvent toAbort AbortReason.deadlockPrevention) ≠ u := by
        intro u hu htu
        have : th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
          ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_D, htu⟩
        rw [hu] at this; exact absurd this (by simp)
      intro r w j hne har haw hrk hwk hc1 hc2
      have hxt := nAb_D w haw
      rw [tX_D] at hxt
      simp only [eRK_D, eW_D, eC_D, eCIc_D, eCIb_D] at hrk hwk hc1 hc2
      exact ⟨hxt, h_CsF1_in r w j hne (fAb_D r har) (fAb_D w haw) hrk hwk hc1 hc2⟩
    · rw [if_neg hcyc]
      exact h_CsF1_in

@[veil]
theorem StartWriteMayBlock_CsLW (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ]
    [StartWriteMayBlock_dec_0 :
      veil_delta%
        @CahillSSI.StartWriteMayBlock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ (@_root_.CahillSSI.proof_inst.histories event event_inhabited) χ_rep
          txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq event_inhabited
          (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [StartWriteMayBlock_dec_1 :
      veil_delta%
        @CahillSSI.StartWriteMayBlock._veil_dec_type_1 key txn event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep]
    [helperWriteCanAcquireXLock_dec_0 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [helperWriteCanAcquireXLock_dec_1 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_1 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum] :
    ∀ (t : txn) (k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@StartWriteMayBlock.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
          event_inhabited (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub StartWriteMayBlock_dec_0
          StartWriteMayBlock_dec_1 helperWriteCanAcquireXLock_dec_0 helperWriteCanAcquireXLock_dec_1 t k)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsLW ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsLW] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, wait_graph_reachability, event_rebuild, grant_lock, release_locks, wait_clear_domain, wait_clear_data, wait_set_domain, wait_set_here, wait_set_other])
  intro haf hnc hna hnw hnh
  have kX_W : th.eventKind (th.writeEvent t k) = ewrite := (h_write_fields t k).1
  have tX_W := (h_write_fields t k).2.1
  have n_W_ebegin : ewrite ≠ ebegin := by grind
  have n_W_ecommit : ewrite ≠ ecommit := by grind
  have n_W_eabort : ewrite ≠ eabort := by grind
  have n_W_eread : ewrite ≠ eread := by grind
  have eRK_W : ∀ u j, th.readKeys (st.history ++ [th.writeEvent t k]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_W] at h1; exact absurd h1 n_W_eread)
  have eAb_W : ∀ u, th.aborted (st.history ++ [th.writeEvent t k]) u = th.aborted st.history u := fun u =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_W] at h1; exact absurd h1 n_W_eabort)
  have fAb_W : ∀ u, th.aborted (st.history ++ [th.writeEvent t k]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_W : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.writeEvent t k]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_W : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.writeEvent t k]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_W : ∀ e, th.containsEvent (st.history ++ [th.writeEvent t k]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_W : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.writeEvent t k]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eC_W : ∀ u, th.containsEvent (st.history ++ [th.writeEvent t k]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_W (Ne.symm n_W_ecommit)))
  have eCIc_W : ∀ u, th.chooseIndex (st.history ++ [th.writeEvent t k]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_W (Ne.symm n_W_ecommit)))
  have eB_W : ∀ u, th.containsEvent (st.history ++ [th.writeEvent t k]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_W (Ne.symm n_W_ebegin)))
  have eCIb_W : ∀ u, th.chooseIndex (st.history ++ [th.writeEvent t k]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_W (Ne.symm n_W_ebegin)))
  have hWr_W : ∀ u j, th.containsEvent (st.history ++ [th.writeEvent t k]) (th.writeEvent u j) = true → th.containsEvent st.history (th.writeEvent u j) = true ∨ th.writeEvent u j = th.writeEvent t k := by
    intro u j hu
    have := (cs_contains_iff th.containsEvent h_contains_event _ _).1 hu
    rcases List.mem_append.1 this with h | h
    · exact Or.inl ((cs_contains_iff th.containsEvent h_contains_event _ _).2 h)
    · exact Or.inr (List.mem_singleton.1 h)
  have kX_Aw : th.eventKind (th.abortEvent t AbortReason.writeSSI) = eabort := (h_abort_fields t AbortReason.writeSSI).1
  have tX_Aw := (h_abort_fields t AbortReason.writeSSI).2.1
  have n_Aw_ebegin : eabort ≠ ebegin := by grind
  have n_Aw_ecommit : eabort ≠ ecommit := by grind
  have n_Aw_eread : eabort ≠ eread := by grind
  have n_Aw_ewrite : eabort ≠ ewrite := by grind
  have eRK_Aw : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_Aw] at h1; exact absurd h1 n_Aw_eread)
  have fAb_Aw : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_Aw : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_Aw : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_Aw : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_Aw : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_Aw : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_Aw (Ne.symm n_Aw_ewrite)))
  have eC_Aw : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Aw (Ne.symm n_Aw_ecommit)))
  have eCIc_Aw : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Aw (Ne.symm n_Aw_ecommit)))
  have eB_Aw : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Aw (Ne.symm n_Aw_ebegin)))
  have eCIb_Aw : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Aw (Ne.symm n_Aw_ebegin)))
  have eAbO_Aw : ∀ u, th.eventTxn (th.abortEvent t AbortReason.writeSSI) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = th.aborted st.history u := fun u hu =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
  have nAb_Aw : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.writeSSI) ≠ u := by
    intro u hu htu
    have : th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_Aw, htu⟩
    rw [hu] at this; exact absurd this (by simp)
  have kX_Af : th.eventKind (th.abortEvent t AbortReason.firstCommitterWins) = eabort := (h_abort_fields t AbortReason.firstCommitterWins).1
  have tX_Af := (h_abort_fields t AbortReason.firstCommitterWins).2.1
  have n_Af_ebegin : eabort ≠ ebegin := by grind
  have n_Af_ecommit : eabort ≠ ecommit := by grind
  have n_Af_eread : eabort ≠ eread := by grind
  have n_Af_ewrite : eabort ≠ ewrite := by grind
  have eRK_Af : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_Af] at h1; exact absurd h1 n_Af_eread)
  have fAb_Af : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_Af : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_Af : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_Af : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_Af : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_Af : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_Af (Ne.symm n_Af_ewrite)))
  have eC_Af : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Af (Ne.symm n_Af_ecommit)))
  have eCIc_Af : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Af (Ne.symm n_Af_ecommit)))
  have eB_Af : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Af (Ne.symm n_Af_ebegin)))
  have eCIb_Af : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Af (Ne.symm n_Af_ebegin)))
  have eAbO_Af : ∀ u, th.eventTxn (th.abortEvent t AbortReason.firstCommitterWins) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = th.aborted st.history u := fun u hu =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
  have nAb_Af : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = false → th.eventTxn (th.abortEvent t AbortReason.firstCommitterWins) ≠ u := by
    intro u hu htu
    have : th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_Af, htu⟩
    rw [hu] at this; exact absurd this (by simp)
  refine ⟨fun hntw => ⟨fun hnl => ⟨fun hno => ?gW1, fun x0 hx0 hh0 hc0 => ⟨fun hnm => ?gW2, fun x1 hx1 hh1 hc1 hci1 => ?gAw⟩⟩, fun o ho => ?gL⟩, fun x2 hx2 hx3 => ?gAf⟩
  case gW1 =>
    intro u hu
    obtain ⟨hw1, hut⟩ := (h_wait_clear_domain _ _ _).1 hu
    obtain ⟨a1, a2, a3⟩ := h_CsLW u hw1
    exact ⟨tAF_W u a1, by rw [eC_W]; exact a2, by rw [eAb_W]; exact a3⟩
  case gW2 =>
    intro u hu
    obtain ⟨hw1, hut⟩ := (h_wait_clear_domain _ _ _).1 hu
    obtain ⟨a1, a2, a3⟩ := h_CsLW u hw1
    exact ⟨tAF_W u a1, by rw [eC_W]; exact a2, by rw [eAb_W]; exact a3⟩
  case gAw =>
    intro u hu
    obtain ⟨hw1, hut⟩ := (h_wait_clear_domain _ _ _).1 hu
    obtain ⟨a1, a2, a3⟩ := h_CsLW u hw1
    exact ⟨tAF_Aw u a1, by rw [eC_Aw]; exact a2, by rw [eAbO_Aw u (by rw [tX_Aw]; exact Ne.symm hut)]; exact a3⟩
  case gAf =>
    intro u hu
    have hut : u ≠ t := by intro h; subst h; rw [hnw] at hu; exact absurd hu (by simp)
    obtain ⟨a1, a2, a3⟩ := h_CsLW u hu
    exact ⟨tAF_Af u a1, by rw [eC_Af]; exact a2, by rw [eAbO_Af u (by rw [tX_Af]; exact Ne.symm hut)]; exact a3⟩
  case gL =>
    by_cases hcyc : th.reachesInWaitGraph st.history st.locks st.waits t k t t = true
    · rw [if_pos hcyc]
      intro toAbort hr1 hr2
      have kX_D : th.eventKind (th.abortEvent toAbort AbortReason.deadlockPrevention) = eabort := (h_abort_fields toAbort AbortReason.deadlockPrevention).1
      have tX_D := (h_abort_fields toAbort AbortReason.deadlockPrevention).2.1
      have n_D_ebegin : eabort ≠ ebegin := by grind
      have n_D_ecommit : eabort ≠ ecommit := by grind
      have n_D_eread : eabort ≠ eread := by grind
      have n_D_ewrite : eabort ≠ ewrite := by grind
      have eRK_D : ∀ u j, th.readKeys (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u j = th.readKeys st.history u j := fun u j =>
        cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
          (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_D] at h1; exact absurd h1 n_D_eread)
      have fAb_D : ∀ u, th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = false → th.aborted st.history u = false := fun u =>
        cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      have tAb_D : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = true := fun u =>
        cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      have tC_D : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) e = true := fun e =>
        cs_contains_append_true th.containsEvent h_contains_event _ _ e
      have fC_D : ∀ e, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) e = false → th.containsEvent st.history e = false := fun e =>
        cs_contains_append_false th.containsEvent h_contains_event _ _ e
      have tAF_D : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = true := fun u =>
        cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
      have eW_D : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
        cs_contains_append_eq th.containsEvent h_contains_event _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_D (Ne.symm n_D_ewrite)))
      have eC_D : ∀ u, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
        cs_contains_append_eq th.containsEvent h_contains_event _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_D (Ne.symm n_D_ecommit)))
      have eCIc_D : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
        cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_D (Ne.symm n_D_ecommit)))
      have eB_D : ∀ u, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
        cs_contains_append_eq th.containsEvent h_contains_event _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_D (Ne.symm n_D_ebegin)))
      have eCIb_D : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
        cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_D (Ne.symm n_D_ebegin)))
      have eAbO_D : ∀ u, th.eventTxn (th.abortEvent toAbort AbortReason.deadlockPrevention) ≠ u → th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = th.aborted st.history u := fun u hu =>
        cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
          (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
      have nAb_D : ∀ u, th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = false → th.eventTxn (th.abortEvent toAbort AbortReason.deadlockPrevention) ≠ u := by
        intro u hu htu
        have : th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
          ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_D, htu⟩
        rw [hu] at this; exact absurd this (by simp)
      by_cases hta : toAbort = t
      · rw [if_pos hta]
        subst toAbort
        intro u hu
        have hut : u ≠ t := by intro h; subst h; rw [hnw] at hu; exact absurd hu (by simp)
        obtain ⟨a1, a2, a3⟩ := h_CsLW u hu
        exact ⟨tAF_D u a1, by rw [eC_D]; exact a2, by rw [eAbO_D u (by rw [tX_D]; exact Ne.symm hut)]; exact a3⟩
      · rw [if_neg hta]
        intro u hu
        obtain ⟨hw1, hud⟩ := (h_wait_clear_domain _ _ _).1 hu
        have hact : th.activeOrFinalized st.history u = true ∧ th.containsEvent st.history (th.commitEvent u) = false ∧ th.aborted st.history u = false := by
          rcases (h_wait_set_domain _ _ _ _).1 hw1 with h1 | h1
          · subst h1; exact ⟨haf, hnc, hna⟩
          · exact h_CsLW u h1
        obtain ⟨a1, a2, a3⟩ := hact
        exact ⟨tAF_D u a1, by rw [eC_D]; exact a2, by rw [eAbO_D u (by rw [tX_D]; exact Ne.symm hud)]; exact a3⟩
    · rw [if_neg hcyc]
      intro u hu
      rcases (h_wait_set_domain _ _ _ _).1 hu with h1 | h1
      · subst h1; exact ⟨haf, hnc, hna⟩
      · exact h_CsLW u h1

@[veil]
theorem StartWriteMayBlock_CsLF (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ]
    [StartWriteMayBlock_dec_0 :
      veil_delta%
        @CahillSSI.StartWriteMayBlock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ (@_root_.CahillSSI.proof_inst.histories event event_inhabited) χ_rep
          txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq event_inhabited
          (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [StartWriteMayBlock_dec_1 :
      veil_delta%
        @CahillSSI.StartWriteMayBlock._veil_dec_type_1 key txn event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep]
    [helperWriteCanAcquireXLock_dec_0 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [helperWriteCanAcquireXLock_dec_1 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_1 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum] :
    ∀ (t : txn) (k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@StartWriteMayBlock.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
          event_inhabited (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub StartWriteMayBlock_dec_0
          StartWriteMayBlock_dec_1 helperWriteCanAcquireXLock_dec_0 helperWriteCanAcquireXLock_dec_1 t k)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsLF ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsLF, CsInj, CsBegFirst] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, wait_graph_reachability, event_rebuild, grant_lock, release_locks, wait_clear_domain, wait_clear_data, wait_set_domain, wait_set_here, wait_set_other])
  intro haf hnc hna hnw hnh
  have hn : st.history.Nodup := (cs_inj_iff_nodup st.history).1 h_CsInj
  have hbm : th.beginEvent t ∈ st.history := by
    obtain ⟨e, he, het⟩ := (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).1 haf
    have := cs_bf_mem (fun e => th.beginEvent (th.eventTxn e)) st.history h_CsBegFirst e he
    simpa [het] using this
  have hbt : th.containsEvent st.history (th.beginEvent t) = true :=
    (cs_contains_iff th.containsEvent h_contains_event _ _).2 hbm
  have since_lt : (∀ x, th.containsEvent (listSubSeq st.history (th.chooseIndex st.history (th.beginEvent t)) ↑st.history.length) (th.commitEvent x) = true → th.containsEvent st.history (th.writeEvent x k) = false) →
      ∀ c, th.containsEvent st.history (th.commitEvent c) = true → th.containsEvent st.history (th.writeEvent c k) = true →
        th.chooseIndex st.history (th.commitEvent c) < th.chooseIndex st.history (th.beginEvent t) := by
    intro hntw c hc hw
    have hcm := (cs_contains_iff th.containsEvent h_contains_event _ _).1 hc
    have hnot : th.commitEvent c ∉ (listSubSeq st.history (th.chooseIndex st.history (th.beginEvent t)) ↑st.history.length) := by
      intro hm
      have := hntw c ((cs_contains_iff th.containsEvent h_contains_event _ _).2 hm)
      rw [hw] at this; exact absurd this (by simp)
    classical
    exact cs_since_lt th.chooseIndex h_choose_index st.history hn _ _ hbm hcm hnot
  have kX_W : th.eventKind (th.writeEvent t k) = ewrite := (h_write_fields t k).1
  have tX_W := (h_write_fields t k).2.1
  have n_W_ebegin : ewrite ≠ ebegin := by grind
  have n_W_ecommit : ewrite ≠ ecommit := by grind
  have n_W_eabort : ewrite ≠ eabort := by grind
  have n_W_eread : ewrite ≠ eread := by grind
  have eRK_W : ∀ u j, th.readKeys (st.history ++ [th.writeEvent t k]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_W] at h1; exact absurd h1 n_W_eread)
  have eAb_W : ∀ u, th.aborted (st.history ++ [th.writeEvent t k]) u = th.aborted st.history u := fun u =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_W] at h1; exact absurd h1 n_W_eabort)
  have fAb_W : ∀ u, th.aborted (st.history ++ [th.writeEvent t k]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_W : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.writeEvent t k]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_W : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.writeEvent t k]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_W : ∀ e, th.containsEvent (st.history ++ [th.writeEvent t k]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_W : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.writeEvent t k]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eC_W : ∀ u, th.containsEvent (st.history ++ [th.writeEvent t k]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_W (Ne.symm n_W_ecommit)))
  have eCIc_W : ∀ u, th.chooseIndex (st.history ++ [th.writeEvent t k]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_W (Ne.symm n_W_ecommit)))
  have eB_W : ∀ u, th.containsEvent (st.history ++ [th.writeEvent t k]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_W (Ne.symm n_W_ebegin)))
  have eCIb_W : ∀ u, th.chooseIndex (st.history ++ [th.writeEvent t k]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_W (Ne.symm n_W_ebegin)))
  have hWr_W : ∀ u j, th.containsEvent (st.history ++ [th.writeEvent t k]) (th.writeEvent u j) = true → th.containsEvent st.history (th.writeEvent u j) = true ∨ th.writeEvent u j = th.writeEvent t k := by
    intro u j hu
    have := (cs_contains_iff th.containsEvent h_contains_event _ _).1 hu
    rcases List.mem_append.1 this with h | h
    · exact Or.inl ((cs_contains_iff th.containsEvent h_contains_event _ _).2 h)
    · exact Or.inr (List.mem_singleton.1 h)
  have kX_Aw : th.eventKind (th.abortEvent t AbortReason.writeSSI) = eabort := (h_abort_fields t AbortReason.writeSSI).1
  have tX_Aw := (h_abort_fields t AbortReason.writeSSI).2.1
  have n_Aw_ebegin : eabort ≠ ebegin := by grind
  have n_Aw_ecommit : eabort ≠ ecommit := by grind
  have n_Aw_eread : eabort ≠ eread := by grind
  have n_Aw_ewrite : eabort ≠ ewrite := by grind
  have eRK_Aw : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_Aw] at h1; exact absurd h1 n_Aw_eread)
  have fAb_Aw : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_Aw : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_Aw : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_Aw : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_Aw : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_Aw : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_Aw (Ne.symm n_Aw_ewrite)))
  have eC_Aw : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Aw (Ne.symm n_Aw_ecommit)))
  have eCIc_Aw : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Aw (Ne.symm n_Aw_ecommit)))
  have eB_Aw : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Aw (Ne.symm n_Aw_ebegin)))
  have eCIb_Aw : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.writeSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Aw (Ne.symm n_Aw_ebegin)))
  have eAbO_Aw : ∀ u, th.eventTxn (th.abortEvent t AbortReason.writeSSI) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = th.aborted st.history u := fun u hu =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
  have nAb_Aw : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.writeSSI) ≠ u := by
    intro u hu htu
    have : th.aborted (st.history ++ [th.abortEvent t AbortReason.writeSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_Aw, htu⟩
    rw [hu] at this; exact absurd this (by simp)
  have kX_Af : th.eventKind (th.abortEvent t AbortReason.firstCommitterWins) = eabort := (h_abort_fields t AbortReason.firstCommitterWins).1
  have tX_Af := (h_abort_fields t AbortReason.firstCommitterWins).2.1
  have n_Af_ebegin : eabort ≠ ebegin := by grind
  have n_Af_ecommit : eabort ≠ ecommit := by grind
  have n_Af_eread : eabort ≠ eread := by grind
  have n_Af_ewrite : eabort ≠ ewrite := by grind
  have eRK_Af : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u j = th.readKeys st.history u j := fun u j =>
    cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
      (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_Af] at h1; exact absurd h1 n_Af_eread)
  have fAb_Af : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = false → th.aborted st.history u = false := fun u =>
    cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tAb_Af : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = true := fun u =>
    cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
  have tC_Af : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) e = true := fun e =>
    cs_contains_append_true th.containsEvent h_contains_event _ _ e
  have fC_Af : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) e = false → th.containsEvent st.history e = false := fun e =>
    cs_contains_append_false th.containsEvent h_contains_event _ _ e
  have tAF_Af : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = true := fun u =>
    cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
  have eW_Af : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_Af (Ne.symm n_Af_ewrite)))
  have eC_Af : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Af (Ne.symm n_Af_ecommit)))
  have eCIc_Af : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_Af (Ne.symm n_Af_ecommit)))
  have eB_Af : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
    cs_contains_append_eq th.containsEvent h_contains_event _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Af (Ne.symm n_Af_ebegin)))
  have eCIb_Af : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
    cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
      (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_Af (Ne.symm n_Af_ebegin)))
  have eAbO_Af : ∀ u, th.eventTxn (th.abortEvent t AbortReason.firstCommitterWins) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = th.aborted st.history u := fun u hu =>
    cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
  have nAb_Af : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = false → th.eventTxn (th.abortEvent t AbortReason.firstCommitterWins) ≠ u := by
    intro u hu htu
    have : th.aborted (st.history ++ [th.abortEvent t AbortReason.firstCommitterWins]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
      ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_Af, htu⟩
    rw [hu] at this; exact absurd this (by simp)
  refine ⟨fun hntw => ⟨fun hnl => ⟨fun hno => ?gW1, fun x0 hx0 hh0 hc0 => ⟨fun hnm => ?gW2, fun x1 hx1 hh1 hc1 hci1 => ?gAw⟩⟩, fun o ho => ?gL⟩, fun x2 hx2 hx3 => ?gAf⟩
  case gW1 =>
    intro u c hc hwu hwc
    have hwu' := (h_wait_clear_domain _ _ _).1 hwu
    rw [h_wait_clear_data _ _ _ hwu'.1 hwu'.2] at hwc
    rw [eC_W] at hc
    rw [eCIc_W, eCIb_W]
    rcases hWr_W _ _ hwc with hwc' | hwc'
    · exact h_CsLF u c hc hwu'.1 hwc'
    · have : c = t := by
        have := congrArg th.eventTxn hwc'; rwa [(h_write_fields _ _).2.1, tX_W] at this
      subst this; rw [hnc] at hc; exact absurd hc (by simp)
  case gW2 =>
    intro u c hc hwu hwc
    have hwu' := (h_wait_clear_domain _ _ _).1 hwu
    rw [h_wait_clear_data _ _ _ hwu'.1 hwu'.2] at hwc
    rw [eC_W] at hc
    rw [eCIc_W, eCIb_W]
    rcases hWr_W _ _ hwc with hwc' | hwc'
    · exact h_CsLF u c hc hwu'.1 hwc'
    · have : c = t := by
        have := congrArg th.eventTxn hwc'; rwa [(h_write_fields _ _).2.1, tX_W] at this
      subst this; rw [hnc] at hc; exact absurd hc (by simp)
  case gAw =>
    intro u c hc hwu hwc
    have hwu' := (h_wait_clear_domain _ _ _).1 hwu
    rw [h_wait_clear_data _ _ _ hwu'.1 hwu'.2] at hwc
    rw [eC_Aw] at hc; rw [eW_Aw] at hwc
    rw [eCIc_Aw, eCIb_Aw]
    exact h_CsLF u c hc hwu'.1 hwc
  case gAf =>
    intro u c hc hwu hwc
    rw [eC_Af] at hc; rw [eW_Af] at hwc
    rw [eCIc_Af, eCIb_Af]
    exact h_CsLF u c hc hwu hwc
  case gL =>
    by_cases hcyc : th.reachesInWaitGraph st.history st.locks st.waits t k t t = true
    · rw [if_pos hcyc]
      intro toAbort hr1 hr2
      have kX_D : th.eventKind (th.abortEvent toAbort AbortReason.deadlockPrevention) = eabort := (h_abort_fields toAbort AbortReason.deadlockPrevention).1
      have tX_D := (h_abort_fields toAbort AbortReason.deadlockPrevention).2.1
      have n_D_ebegin : eabort ≠ ebegin := by grind
      have n_D_ecommit : eabort ≠ ecommit := by grind
      have n_D_eread : eabort ≠ eread := by grind
      have n_D_ewrite : eabort ≠ ewrite := by grind
      have eRK_D : ∀ u j, th.readKeys (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u j = th.readKeys st.history u j := fun u j =>
        cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
          (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_D] at h1; exact absurd h1 n_D_eread)
      have fAb_D : ∀ u, th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = false → th.aborted st.history u = false := fun u =>
        cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      have tAb_D : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = true := fun u =>
        cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
      have tC_D : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) e = true := fun e =>
        cs_contains_append_true th.containsEvent h_contains_event _ _ e
      have fC_D : ∀ e, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) e = false → th.containsEvent st.history e = false := fun e =>
        cs_contains_append_false th.containsEvent h_contains_event _ _ e
      have tAF_D : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = true := fun u =>
        cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
      have eW_D : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
        cs_contains_append_eq th.containsEvent h_contains_event _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_D (Ne.symm n_D_ewrite)))
      have eC_D : ∀ u, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
        cs_contains_append_eq th.containsEvent h_contains_event _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_D (Ne.symm n_D_ecommit)))
      have eCIc_D : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
        cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_D (Ne.symm n_D_ecommit)))
      have eB_D : ∀ u, th.containsEvent (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
        cs_contains_append_eq th.containsEvent h_contains_event _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_D (Ne.symm n_D_ebegin)))
      have eCIb_D : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
        cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
          (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_D (Ne.symm n_D_ebegin)))
      have eAbO_D : ∀ u, th.eventTxn (th.abortEvent toAbort AbortReason.deadlockPrevention) ≠ u → th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = th.aborted st.history u := fun u hu =>
        cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
          (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
      have nAb_D : ∀ u, th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = false → th.eventTxn (th.abortEvent toAbort AbortReason.deadlockPrevention) ≠ u := by
        intro u hu htu
        have : th.aborted (st.history ++ [th.abortEvent toAbort AbortReason.deadlockPrevention]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
          ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_D, htu⟩
        rw [hu] at this; exact absurd this (by simp)
      by_cases hta : toAbort = t
      · rw [if_pos hta]
        subst toAbort
        intro u c hc hwu hwc
        rw [eC_D] at hc; rw [eW_D] at hwc
        rw [eCIc_D, eCIb_D]
        exact h_CsLF u c hc hwu hwc
      · rw [if_neg hta]
        intro u c hc hwu hwc
        have hwu' := (h_wait_clear_domain _ _ _).1 hwu
        rw [h_wait_clear_data _ _ _ hwu'.1 hwu'.2] at hwc
        rw [eC_D] at hc; rw [eW_D] at hwc
        rw [eCIc_D, eCIb_D]
        by_cases hut : u = t
        · subst hut; rw [h_wait_set_here] at hwc; exact since_lt hntw c hc hwc
        · have hwu'' := ((h_wait_set_domain _ _ _ _).1 hwu'.1).resolve_left hut
          rw [h_wait_set_other _ _ _ _ hut hwu''] at hwc
          exact h_CsLF u c hc hwu'' hwc
    · rw [if_neg hcyc]
      intro u c hc hwu hwc
      by_cases hut : u = t
      · subst hut; rw [h_wait_set_here] at hwc; exact since_lt hntw c hc hwc
      · have hwu'' := ((h_wait_set_domain _ _ _ _).1 hwu).resolve_left hut
        rw [h_wait_set_other _ _ _ _ hut hwu''] at hwc
        exact h_CsLF u c hc hwu'' hwc

@[veil]
theorem Commit_CsLX_active (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Commit.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsLX_active ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsLX_active] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, abort_seq_members, abort_seq_entries, abort_seq_nodup, abort_losers, wait_clear_losers_domain, wait_clear_losers_data, release_commit_locks, release_locks, wait_clear_domain, wait_clear_data, event_rebuild])
  intro haf hnc hna hnw
  split_ifs with hcf
  · -- abort branch
    have kX_A : th.eventKind (th.abortEvent t AbortReason.commitSSI) = eabort := (h_abort_fields t AbortReason.commitSSI).1
    have tX_A := (h_abort_fields t AbortReason.commitSSI).2.1
    have n_A_ebegin : eabort ≠ ebegin := by grind
    have n_A_ecommit : eabort ≠ ecommit := by grind
    have n_A_eread : eabort ≠ eread := by grind
    have n_A_ewrite : eabort ≠ ewrite := by grind
    have eRK_A : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_A] at h1; exact absurd h1 n_A_eread)
    have fAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.aborted st.history u = false := fun u =>
      cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tAb_A : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tC_A : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have fC_A : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = false → th.containsEvent st.history e = false := fun e =>
      cs_contains_append_false th.containsEvent h_contains_event _ _ e
    have tAF_A : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eW_A : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_A (Ne.symm n_A_ewrite)))
    have eC_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eCIc_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eB_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eCIb_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eAbO_A : ∀ u, th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
    have nAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u := by
      intro u hu htu
      have : th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
        ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_A, htu⟩
      rw [hu] at this; exact absurd this (by simp)
    intro u j hu
    obtain ⟨h1, hut⟩ := (h_release_locks _ _ _ _).1 hu
    obtain ⟨a1, a2, a3⟩ := h_CsLX_active u j h1
    exact ⟨tAF_A u a1, by rw [eC_A]; exact a2, by rw [eAbO_A u (by rw [tX_A]; exact Ne.symm hut)]; exact a3⟩
  · -- commit branch
    have hL : ∀ b, b ∈ th.abortLosers st.locks st.waits t ↔ th.hasWait st.waits b = true ∧ th.locksHold st.locks t (th.waitKey st.waits b) = true :=
      fun b => h_abort_losers _ _ _ _
    have htL : t ∉ th.abortLosers st.locks st.waits t := by
      intro h; have := ((hL t).1 h).1; rw [hnw] at this; exact absurd this (by simp)
    have hAS : ∀ e, e ∈ th.abortSeq (th.abortLosers st.locks st.waits t) ↔ ∃ b ∈ th.abortLosers st.locks st.waits t, e = th.abortEvent b AbortReason.firstCommitterWins :=
      cs_abortSeq_mem th.abortSeq (fun b => th.abortEvent b AbortReason.firstCommitterWins) th.containsEvent
        h_contains_event h_abort_seq_members h_abort_seq_entries _
    have hASn : (th.abortSeq (th.abortLosers st.locks st.waits t)).Nodup := cs_abortSeq_nodup th.abortSeq h_abort_seq_nodup _
    have hsK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), (th.eventKind x = ecommit ∧ th.eventTxn x = t) ∨ (th.eventKind x = eabort ∧ th.eventTxn x ∈ th.abortLosers st.locks st.waits t) := by
      intro x hx
      rcases List.mem_cons.1 hx with h | h
      · subst h; exact Or.inl (h_commit_fields t)
      · obtain ⟨b, hb, hbe⟩ := (hAS x).1 h
        subst hbe
        exact Or.inr ⟨(h_abort_fields b _).1, by rw [(h_abort_fields b _).2.1]; exact hb⟩
    have dca : ecommit ≠ eabort := by grind
    have dcr : ecommit ≠ eread := by grind
    have dar : eabort ≠ eread := by grind
    have dcw : ecommit ≠ ewrite := by grind
    have daw : eabort ≠ ewrite := by grind
    have dcb : ecommit ≠ ebegin := by grind
    have dab : eabort ≠ ebegin := by grind
    have notK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), ∀ K, ecommit ≠ K → eabort ≠ K → th.eventKind x ≠ K := by
      intro x hx K h1 h2 hk
      rcases hsK x hx with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact h1 (h3.symm.trans hk)
      · exact h2 (h3.symm.trans hk)
    have eRK_C : ∀ u j, th.readKeys (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (fun x hx h1 => absurd h1 (notK x hx eread dcr dar))
    have eW_C : ∀ u j, th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (fun hm => notK _ hm ewrite dcw daw (h_write_fields u j).1)
    have eCIb_C : ∀ u, th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (fun hm => notK _ hm ebegin dcb dab (h_begin_fields u).1)
    have hcs : ∀ u, u ≠ t → th.commitEvent u ∉ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) := by
      intro u hu hm
      rcases hsK _ hm with ⟨-, h2⟩ | ⟨h1, -⟩
      · rw [(h_commit_fields u).2] at h2; exact hu h2
      · rw [(h_commit_fields u).1] at h1; exact dca h1
    have eC_C : ∀ u, u ≠ t → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) :=
      fun u hu => cs_contains_append_eq th.containsEvent h_contains_event _ _ _ (hcs u hu)
    have eCIc_C : ∀ u, u ≠ t → th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) :=
      fun u hu => cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _ (hcs u hu)
    have tC_C : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have tAF_C : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eAb_C : ∀ u, u ∉ th.abortLosers st.locks st.waits t → th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx h1 h2
            rcases hsK x hx with ⟨h3, -⟩ | ⟨-, h4⟩
            · rw [h3] at h1; exact dca h1
            · rw [h2] at h4; exact hu h4)
    have nAbL : ∀ u, th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = false → u ∉ th.abortLosers st.locks st.waits t := by
      intro u hu huL
      have : th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true :=
        (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
          ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ ((hAS _).2 ⟨u, huL, rfl⟩)),
            (h_abort_fields u _).1, (h_abort_fields u _).2.1⟩
      rw [hu] at this; exact absurd this (by simp)
    have cT : th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent t) = true :=
      (cs_contains_iff th.containsEvent h_contains_event _ _).2 (List.mem_append_right _ (List.mem_cons_self))
    intro u j hu
    obtain ⟨h1, hut, huL⟩ := (h_release_commit_locks _ _ _ _ _).1 hu
    obtain ⟨a1, a2, a3⟩ := h_CsLX_active u j h1
    exact ⟨tAF_C u a1, by rw [eC_C u hut]; exact a2, by rw [eAb_C u huL]; exact a3⟩

@[veil]
theorem Commit_CsBegFirst (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Commit.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsBegFirst ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsBegFirst, CsLW] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, abort_seq_members, abort_seq_entries, abort_seq_nodup, abort_losers, wait_clear_losers_domain, wait_clear_losers_data, release_commit_locks, release_locks, wait_clear_domain, wait_clear_data, event_rebuild])
  intro haf hnc hna hnw
  split_ifs with hcf
  · -- abort branch
    have hbm : th.beginEvent t ∈ st.history := by
      obtain ⟨e, he, het⟩ := (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).1 haf
      have := cs_bf_mem (fun e => th.beginEvent (th.eventTxn e)) st.history h_CsBegFirst e he
      simpa [het] using this
    have kX_A : th.eventKind (th.abortEvent t AbortReason.commitSSI) = eabort := (h_abort_fields t AbortReason.commitSSI).1
    have tX_A := (h_abort_fields t AbortReason.commitSSI).2.1
    have n_A_ebegin : eabort ≠ ebegin := by grind
    have n_A_ecommit : eabort ≠ ecommit := by grind
    have n_A_eread : eabort ≠ eread := by grind
    have n_A_ewrite : eabort ≠ ewrite := by grind
    have eRK_A : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_A] at h1; exact absurd h1 n_A_eread)
    have fAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.aborted st.history u = false := fun u =>
      cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tAb_A : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tC_A : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have fC_A : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = false → th.containsEvent st.history e = false := fun e =>
      cs_contains_append_false th.containsEvent h_contains_event _ _ e
    have tAF_A : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eW_A : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_A (Ne.symm n_A_ewrite)))
    have eC_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eCIc_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eB_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eCIb_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eAbO_A : ∀ u, th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
    have nAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u := by
      intro u hu htu
      have : th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
        ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_A, htu⟩
      rw [hu] at this; exact absurd this (by simp)
    exact cs_bf_append_single (fun e => th.beginEvent (th.eventTxn e)) st.history _ h_CsBegFirst (Or.inl (by rw [(h_abort_fields t _).2.1]; exact hbm))
  · -- commit branch
    have hbm : th.beginEvent t ∈ st.history := by
      obtain ⟨e, he, het⟩ := (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).1 haf
      have := cs_bf_mem (fun e => th.beginEvent (th.eventTxn e)) st.history h_CsBegFirst e he
      simpa [het] using this
    have hL : ∀ b, b ∈ th.abortLosers st.locks st.waits t ↔ th.hasWait st.waits b = true ∧ th.locksHold st.locks t (th.waitKey st.waits b) = true :=
      fun b => h_abort_losers _ _ _ _
    have htL : t ∉ th.abortLosers st.locks st.waits t := by
      intro h; have := ((hL t).1 h).1; rw [hnw] at this; exact absurd this (by simp)
    have hAS : ∀ e, e ∈ th.abortSeq (th.abortLosers st.locks st.waits t) ↔ ∃ b ∈ th.abortLosers st.locks st.waits t, e = th.abortEvent b AbortReason.firstCommitterWins :=
      cs_abortSeq_mem th.abortSeq (fun b => th.abortEvent b AbortReason.firstCommitterWins) th.containsEvent
        h_contains_event h_abort_seq_members h_abort_seq_entries _
    have hASn : (th.abortSeq (th.abortLosers st.locks st.waits t)).Nodup := cs_abortSeq_nodup th.abortSeq h_abort_seq_nodup _
    have hsK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), (th.eventKind x = ecommit ∧ th.eventTxn x = t) ∨ (th.eventKind x = eabort ∧ th.eventTxn x ∈ th.abortLosers st.locks st.waits t) := by
      intro x hx
      rcases List.mem_cons.1 hx with h | h
      · subst h; exact Or.inl (h_commit_fields t)
      · obtain ⟨b, hb, hbe⟩ := (hAS x).1 h
        subst hbe
        exact Or.inr ⟨(h_abort_fields b _).1, by rw [(h_abort_fields b _).2.1]; exact hb⟩
    have dca : ecommit ≠ eabort := by grind
    have dcr : ecommit ≠ eread := by grind
    have dar : eabort ≠ eread := by grind
    have dcw : ecommit ≠ ewrite := by grind
    have daw : eabort ≠ ewrite := by grind
    have dcb : ecommit ≠ ebegin := by grind
    have dab : eabort ≠ ebegin := by grind
    have notK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), ∀ K, ecommit ≠ K → eabort ≠ K → th.eventKind x ≠ K := by
      intro x hx K h1 h2 hk
      rcases hsK x hx with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact h1 (h3.symm.trans hk)
      · exact h2 (h3.symm.trans hk)
    have eRK_C : ∀ u j, th.readKeys (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (fun x hx h1 => absurd h1 (notK x hx eread dcr dar))
    have eW_C : ∀ u j, th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (fun hm => notK _ hm ewrite dcw daw (h_write_fields u j).1)
    have eCIb_C : ∀ u, th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (fun hm => notK _ hm ebegin dcb dab (h_begin_fields u).1)
    have hcs : ∀ u, u ≠ t → th.commitEvent u ∉ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) := by
      intro u hu hm
      rcases hsK _ hm with ⟨-, h2⟩ | ⟨h1, -⟩
      · rw [(h_commit_fields u).2] at h2; exact hu h2
      · rw [(h_commit_fields u).1] at h1; exact dca h1
    have eC_C : ∀ u, u ≠ t → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) :=
      fun u hu => cs_contains_append_eq th.containsEvent h_contains_event _ _ _ (hcs u hu)
    have eCIc_C : ∀ u, u ≠ t → th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) :=
      fun u hu => cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _ (hcs u hu)
    have tC_C : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have tAF_C : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eAb_C : ∀ u, u ∉ th.abortLosers st.locks st.waits t → th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx h1 h2
            rcases hsK x hx with ⟨h3, -⟩ | ⟨-, h4⟩
            · rw [h3] at h1; exact dca h1
            · rw [h2] at h4; exact hu h4)
    have nAbL : ∀ u, th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = false → u ∉ th.abortLosers st.locks st.waits t := by
      intro u hu huL
      have : th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true :=
        (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
          ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ ((hAS _).2 ⟨u, huL, rfl⟩)),
            (h_abort_fields u _).1, (h_abort_fields u _).2.1⟩
      rw [hu] at this; exact absurd this (by simp)
    have cT : th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent t) = true :=
      (cs_contains_iff th.containsEvent h_contains_event _ _).2 (List.mem_append_right _ (List.mem_cons_self))
    intro i hi1 hi2
    refine cs_bf_append (fun e => th.beginEvent (th.eventTxn e)) st.history _ h_CsBegFirst ?_ i hi1 (by simpa using hi2)
    intro x hx
    left
    rcases hsK x hx with ⟨-, h2⟩ | ⟨-, h2⟩
    · rw [h2]; exact hbm
    · obtain ⟨e, he, het⟩ := (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).1
        (h_CsLW _ ((hL _).1 h2).1).1
      have := cs_bf_mem (fun e => th.beginEvent (th.eventTxn e)) st.history h_CsBegFirst e he
      simpa [het] using this

@[veil]
theorem Commit_CsInj (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Commit.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsInj ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsInj, CsLW] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, abort_seq_members, abort_seq_entries, abort_seq_nodup, abort_losers, wait_clear_losers_domain, wait_clear_losers_data, release_commit_locks, release_locks, wait_clear_domain, wait_clear_data, event_rebuild])
  intro haf hnc hna hnw
  split_ifs with hcf
  · -- abort branch
    have kX_A : th.eventKind (th.abortEvent t AbortReason.commitSSI) = eabort := (h_abort_fields t AbortReason.commitSSI).1
    have tX_A := (h_abort_fields t AbortReason.commitSSI).2.1
    have n_A_ebegin : eabort ≠ ebegin := by grind
    have n_A_ecommit : eabort ≠ ecommit := by grind
    have n_A_eread : eabort ≠ eread := by grind
    have n_A_ewrite : eabort ≠ ewrite := by grind
    have eRK_A : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_A] at h1; exact absurd h1 n_A_eread)
    have fAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.aborted st.history u = false := fun u =>
      cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tAb_A : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tC_A : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have fC_A : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = false → th.containsEvent st.history e = false := fun e =>
      cs_contains_append_false th.containsEvent h_contains_event _ _ e
    have tAF_A : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eW_A : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_A (Ne.symm n_A_ewrite)))
    have eC_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eCIc_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eB_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eCIb_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eAbO_A : ∀ u, th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
    have nAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u := by
      intro u hu htu
      have : th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
        ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_A, htu⟩
      rw [hu] at this; exact absurd this (by simp)
    have hAbNot : ∀ u r, th.aborted st.history u = false → th.abortEvent u r ∉ st.history := by
      intro u r hu hm
      have : th.aborted st.history u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
        ⟨_, hm, (h_abort_fields u r).1, (h_abort_fields u r).2.1⟩
      rw [hu] at this; exact absurd this (by simp)
    exact cs_inj_append_single st.history _ h_CsInj (hAbNot t _ hna)
  · -- commit branch
    have hL : ∀ b, b ∈ th.abortLosers st.locks st.waits t ↔ th.hasWait st.waits b = true ∧ th.locksHold st.locks t (th.waitKey st.waits b) = true :=
      fun b => h_abort_losers _ _ _ _
    have htL : t ∉ th.abortLosers st.locks st.waits t := by
      intro h; have := ((hL t).1 h).1; rw [hnw] at this; exact absurd this (by simp)
    have hAS : ∀ e, e ∈ th.abortSeq (th.abortLosers st.locks st.waits t) ↔ ∃ b ∈ th.abortLosers st.locks st.waits t, e = th.abortEvent b AbortReason.firstCommitterWins :=
      cs_abortSeq_mem th.abortSeq (fun b => th.abortEvent b AbortReason.firstCommitterWins) th.containsEvent
        h_contains_event h_abort_seq_members h_abort_seq_entries _
    have hASn : (th.abortSeq (th.abortLosers st.locks st.waits t)).Nodup := cs_abortSeq_nodup th.abortSeq h_abort_seq_nodup _
    have hsK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), (th.eventKind x = ecommit ∧ th.eventTxn x = t) ∨ (th.eventKind x = eabort ∧ th.eventTxn x ∈ th.abortLosers st.locks st.waits t) := by
      intro x hx
      rcases List.mem_cons.1 hx with h | h
      · subst h; exact Or.inl (h_commit_fields t)
      · obtain ⟨b, hb, hbe⟩ := (hAS x).1 h
        subst hbe
        exact Or.inr ⟨(h_abort_fields b _).1, by rw [(h_abort_fields b _).2.1]; exact hb⟩
    have dca : ecommit ≠ eabort := by grind
    have dcr : ecommit ≠ eread := by grind
    have dar : eabort ≠ eread := by grind
    have dcw : ecommit ≠ ewrite := by grind
    have daw : eabort ≠ ewrite := by grind
    have dcb : ecommit ≠ ebegin := by grind
    have dab : eabort ≠ ebegin := by grind
    have notK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), ∀ K, ecommit ≠ K → eabort ≠ K → th.eventKind x ≠ K := by
      intro x hx K h1 h2 hk
      rcases hsK x hx with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact h1 (h3.symm.trans hk)
      · exact h2 (h3.symm.trans hk)
    have eRK_C : ∀ u j, th.readKeys (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (fun x hx h1 => absurd h1 (notK x hx eread dcr dar))
    have eW_C : ∀ u j, th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (fun hm => notK _ hm ewrite dcw daw (h_write_fields u j).1)
    have eCIb_C : ∀ u, th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (fun hm => notK _ hm ebegin dcb dab (h_begin_fields u).1)
    have hcs : ∀ u, u ≠ t → th.commitEvent u ∉ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) := by
      intro u hu hm
      rcases hsK _ hm with ⟨-, h2⟩ | ⟨h1, -⟩
      · rw [(h_commit_fields u).2] at h2; exact hu h2
      · rw [(h_commit_fields u).1] at h1; exact dca h1
    have eC_C : ∀ u, u ≠ t → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) :=
      fun u hu => cs_contains_append_eq th.containsEvent h_contains_event _ _ _ (hcs u hu)
    have eCIc_C : ∀ u, u ≠ t → th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) :=
      fun u hu => cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _ (hcs u hu)
    have tC_C : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have tAF_C : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eAb_C : ∀ u, u ∉ th.abortLosers st.locks st.waits t → th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx h1 h2
            rcases hsK x hx with ⟨h3, -⟩ | ⟨-, h4⟩
            · rw [h3] at h1; exact dca h1
            · rw [h2] at h4; exact hu h4)
    have nAbL : ∀ u, th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = false → u ∉ th.abortLosers st.locks st.waits t := by
      intro u hu huL
      have : th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true :=
        (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
          ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ ((hAS _).2 ⟨u, huL, rfl⟩)),
            (h_abort_fields u _).1, (h_abort_fields u _).2.1⟩
      rw [hu] at this; exact absurd this (by simp)
    have cT : th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent t) = true :=
      (cs_contains_iff th.containsEvent h_contains_event _ _).2 (List.mem_append_right _ (List.mem_cons_self))
    have hnd : (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)).Nodup := by
      rw [List.nodup_append]
      refine ⟨(cs_inj_iff_nodup _).1 h_CsInj, List.nodup_cons.2 ⟨fun h => ?_, hASn⟩, ?_⟩
      · obtain ⟨b, hb, hbe⟩ := (hAS _).1 h
        have := congrArg th.eventKind hbe; rw [(h_commit_fields t).1, (h_abort_fields b _).1] at this; exact dca this
      · intro a ha b hb hab; subst hab
        rcases List.mem_cons.1 hb with h | h
        · subst h; rw [(cs_contains_iff th.containsEvent h_contains_event _ _).2 ha] at hnc; exact absurd hnc (by simp)
        · obtain ⟨b', hb', hbe⟩ := (hAS _).1 h
          subst hbe
          have := (h_CsLW b' ((hL b').1 hb').1).2.2
          rw [(cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2 ⟨_, ha, (h_abort_fields b' _).1, (h_abort_fields b' _).2.1⟩] at this
          exact absurd this (by simp)
    intro i hi1 hi2 j hj1 hj2 hij
    exact (cs_inj_iff_nodup _).2 hnd i hi1 (by simpa using hi2) j hj1 (by simpa using hj2) hij

@[veil]
theorem Commit_CsLX_write (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Commit.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsLX_write ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsLX_write] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, abort_seq_members, abort_seq_entries, abort_seq_nodup, abort_losers, wait_clear_losers_domain, wait_clear_losers_data, release_commit_locks, release_locks, wait_clear_domain, wait_clear_data, event_rebuild])
  intro haf hnc hna hnw
  split_ifs with hcf
  · -- abort branch
    have kX_A : th.eventKind (th.abortEvent t AbortReason.commitSSI) = eabort := (h_abort_fields t AbortReason.commitSSI).1
    have tX_A := (h_abort_fields t AbortReason.commitSSI).2.1
    have n_A_ebegin : eabort ≠ ebegin := by grind
    have n_A_ecommit : eabort ≠ ecommit := by grind
    have n_A_eread : eabort ≠ eread := by grind
    have n_A_ewrite : eabort ≠ ewrite := by grind
    have eRK_A : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_A] at h1; exact absurd h1 n_A_eread)
    have fAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.aborted st.history u = false := fun u =>
      cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tAb_A : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tC_A : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have fC_A : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = false → th.containsEvent st.history e = false := fun e =>
      cs_contains_append_false th.containsEvent h_contains_event _ _ e
    have tAF_A : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eW_A : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_A (Ne.symm n_A_ewrite)))
    have eC_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eCIc_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eB_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eCIb_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eAbO_A : ∀ u, th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
    have nAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u := by
      intro u hu htu
      have : th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
        ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_A, htu⟩
      rw [hu] at this; exact absurd this (by simp)
    intro u j hu
    exact tC_A _ (h_CsLX_write u j ((h_release_locks _ _ _ _).1 hu).1)
  · -- commit branch
    have hL : ∀ b, b ∈ th.abortLosers st.locks st.waits t ↔ th.hasWait st.waits b = true ∧ th.locksHold st.locks t (th.waitKey st.waits b) = true :=
      fun b => h_abort_losers _ _ _ _
    have htL : t ∉ th.abortLosers st.locks st.waits t := by
      intro h; have := ((hL t).1 h).1; rw [hnw] at this; exact absurd this (by simp)
    have hAS : ∀ e, e ∈ th.abortSeq (th.abortLosers st.locks st.waits t) ↔ ∃ b ∈ th.abortLosers st.locks st.waits t, e = th.abortEvent b AbortReason.firstCommitterWins :=
      cs_abortSeq_mem th.abortSeq (fun b => th.abortEvent b AbortReason.firstCommitterWins) th.containsEvent
        h_contains_event h_abort_seq_members h_abort_seq_entries _
    have hASn : (th.abortSeq (th.abortLosers st.locks st.waits t)).Nodup := cs_abortSeq_nodup th.abortSeq h_abort_seq_nodup _
    have hsK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), (th.eventKind x = ecommit ∧ th.eventTxn x = t) ∨ (th.eventKind x = eabort ∧ th.eventTxn x ∈ th.abortLosers st.locks st.waits t) := by
      intro x hx
      rcases List.mem_cons.1 hx with h | h
      · subst h; exact Or.inl (h_commit_fields t)
      · obtain ⟨b, hb, hbe⟩ := (hAS x).1 h
        subst hbe
        exact Or.inr ⟨(h_abort_fields b _).1, by rw [(h_abort_fields b _).2.1]; exact hb⟩
    have dca : ecommit ≠ eabort := by grind
    have dcr : ecommit ≠ eread := by grind
    have dar : eabort ≠ eread := by grind
    have dcw : ecommit ≠ ewrite := by grind
    have daw : eabort ≠ ewrite := by grind
    have dcb : ecommit ≠ ebegin := by grind
    have dab : eabort ≠ ebegin := by grind
    have notK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), ∀ K, ecommit ≠ K → eabort ≠ K → th.eventKind x ≠ K := by
      intro x hx K h1 h2 hk
      rcases hsK x hx with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact h1 (h3.symm.trans hk)
      · exact h2 (h3.symm.trans hk)
    have eRK_C : ∀ u j, th.readKeys (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (fun x hx h1 => absurd h1 (notK x hx eread dcr dar))
    have eW_C : ∀ u j, th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (fun hm => notK _ hm ewrite dcw daw (h_write_fields u j).1)
    have eCIb_C : ∀ u, th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (fun hm => notK _ hm ebegin dcb dab (h_begin_fields u).1)
    have hcs : ∀ u, u ≠ t → th.commitEvent u ∉ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) := by
      intro u hu hm
      rcases hsK _ hm with ⟨-, h2⟩ | ⟨h1, -⟩
      · rw [(h_commit_fields u).2] at h2; exact hu h2
      · rw [(h_commit_fields u).1] at h1; exact dca h1
    have eC_C : ∀ u, u ≠ t → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) :=
      fun u hu => cs_contains_append_eq th.containsEvent h_contains_event _ _ _ (hcs u hu)
    have eCIc_C : ∀ u, u ≠ t → th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) :=
      fun u hu => cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _ (hcs u hu)
    have tC_C : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have tAF_C : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eAb_C : ∀ u, u ∉ th.abortLosers st.locks st.waits t → th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx h1 h2
            rcases hsK x hx with ⟨h3, -⟩ | ⟨-, h4⟩
            · rw [h3] at h1; exact dca h1
            · rw [h2] at h4; exact hu h4)
    have nAbL : ∀ u, th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = false → u ∉ th.abortLosers st.locks st.waits t := by
      intro u hu huL
      have : th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true :=
        (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
          ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ ((hAS _).2 ⟨u, huL, rfl⟩)),
            (h_abort_fields u _).1, (h_abort_fields u _).2.1⟩
      rw [hu] at this; exact absurd this (by simp)
    have cT : th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent t) = true :=
      (cs_contains_iff th.containsEvent h_contains_event _ _).2 (List.mem_append_right _ (List.mem_cons_self))
    intro u j hu
    exact tC_C _ (h_CsLX_write u j ((h_release_commit_locks _ _ _ _ _).1 hu).1)

@[veil]
theorem Commit_CsLX_hold (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Commit.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsLX_hold ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsLX_hold] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, abort_seq_members, abort_seq_entries, abort_seq_nodup, abort_losers, wait_clear_losers_domain, wait_clear_losers_data, release_commit_locks, release_locks, wait_clear_domain, wait_clear_data, event_rebuild])
  intro haf hnc hna hnw
  split_ifs with hcf
  · -- abort branch
    have kX_A : th.eventKind (th.abortEvent t AbortReason.commitSSI) = eabort := (h_abort_fields t AbortReason.commitSSI).1
    have tX_A := (h_abort_fields t AbortReason.commitSSI).2.1
    have n_A_ebegin : eabort ≠ ebegin := by grind
    have n_A_ecommit : eabort ≠ ecommit := by grind
    have n_A_eread : eabort ≠ eread := by grind
    have n_A_ewrite : eabort ≠ ewrite := by grind
    have eRK_A : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_A] at h1; exact absurd h1 n_A_eread)
    have fAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.aborted st.history u = false := fun u =>
      cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tAb_A : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tC_A : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have fC_A : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = false → th.containsEvent st.history e = false := fun e =>
      cs_contains_append_false th.containsEvent h_contains_event _ _ e
    have tAF_A : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eW_A : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_A (Ne.symm n_A_ewrite)))
    have eC_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eCIc_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eB_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eCIb_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eAbO_A : ∀ u, th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
    have nAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u := by
      intro u hu htu
      have : th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
        ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_A, htu⟩
      rw [hu] at this; exact absurd this (by simp)
    intro u j a1 a2 a3 hwr
    have hut := nAb_A u a3
    rw [tX_A] at hut
    rw [eW_A] at hwr
    have hafu : th.activeOrFinalized st.history u = true :=
      (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).2
        ⟨_, (cs_contains_iff th.containsEvent h_contains_event _ _).1 hwr, (h_write_fields u j).2.1⟩
    rw [eC_A] at a2; rw [eAbO_A u (by rw [tX_A]; exact hut)] at a3
    exact (h_release_locks _ _ _ _).2 ⟨h_CsLX_hold u j hafu a2 a3 hwr, Ne.symm hut⟩
  · -- commit branch
    have hL : ∀ b, b ∈ th.abortLosers st.locks st.waits t ↔ th.hasWait st.waits b = true ∧ th.locksHold st.locks t (th.waitKey st.waits b) = true :=
      fun b => h_abort_losers _ _ _ _
    have htL : t ∉ th.abortLosers st.locks st.waits t := by
      intro h; have := ((hL t).1 h).1; rw [hnw] at this; exact absurd this (by simp)
    have hAS : ∀ e, e ∈ th.abortSeq (th.abortLosers st.locks st.waits t) ↔ ∃ b ∈ th.abortLosers st.locks st.waits t, e = th.abortEvent b AbortReason.firstCommitterWins :=
      cs_abortSeq_mem th.abortSeq (fun b => th.abortEvent b AbortReason.firstCommitterWins) th.containsEvent
        h_contains_event h_abort_seq_members h_abort_seq_entries _
    have hASn : (th.abortSeq (th.abortLosers st.locks st.waits t)).Nodup := cs_abortSeq_nodup th.abortSeq h_abort_seq_nodup _
    have hsK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), (th.eventKind x = ecommit ∧ th.eventTxn x = t) ∨ (th.eventKind x = eabort ∧ th.eventTxn x ∈ th.abortLosers st.locks st.waits t) := by
      intro x hx
      rcases List.mem_cons.1 hx with h | h
      · subst h; exact Or.inl (h_commit_fields t)
      · obtain ⟨b, hb, hbe⟩ := (hAS x).1 h
        subst hbe
        exact Or.inr ⟨(h_abort_fields b _).1, by rw [(h_abort_fields b _).2.1]; exact hb⟩
    have dca : ecommit ≠ eabort := by grind
    have dcr : ecommit ≠ eread := by grind
    have dar : eabort ≠ eread := by grind
    have dcw : ecommit ≠ ewrite := by grind
    have daw : eabort ≠ ewrite := by grind
    have dcb : ecommit ≠ ebegin := by grind
    have dab : eabort ≠ ebegin := by grind
    have notK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), ∀ K, ecommit ≠ K → eabort ≠ K → th.eventKind x ≠ K := by
      intro x hx K h1 h2 hk
      rcases hsK x hx with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact h1 (h3.symm.trans hk)
      · exact h2 (h3.symm.trans hk)
    have eRK_C : ∀ u j, th.readKeys (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (fun x hx h1 => absurd h1 (notK x hx eread dcr dar))
    have eW_C : ∀ u j, th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (fun hm => notK _ hm ewrite dcw daw (h_write_fields u j).1)
    have eCIb_C : ∀ u, th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (fun hm => notK _ hm ebegin dcb dab (h_begin_fields u).1)
    have hcs : ∀ u, u ≠ t → th.commitEvent u ∉ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) := by
      intro u hu hm
      rcases hsK _ hm with ⟨-, h2⟩ | ⟨h1, -⟩
      · rw [(h_commit_fields u).2] at h2; exact hu h2
      · rw [(h_commit_fields u).1] at h1; exact dca h1
    have eC_C : ∀ u, u ≠ t → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) :=
      fun u hu => cs_contains_append_eq th.containsEvent h_contains_event _ _ _ (hcs u hu)
    have eCIc_C : ∀ u, u ≠ t → th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) :=
      fun u hu => cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _ (hcs u hu)
    have tC_C : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have tAF_C : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eAb_C : ∀ u, u ∉ th.abortLosers st.locks st.waits t → th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx h1 h2
            rcases hsK x hx with ⟨h3, -⟩ | ⟨-, h4⟩
            · rw [h3] at h1; exact dca h1
            · rw [h2] at h4; exact hu h4)
    have nAbL : ∀ u, th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = false → u ∉ th.abortLosers st.locks st.waits t := by
      intro u hu huL
      have : th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true :=
        (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
          ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ ((hAS _).2 ⟨u, huL, rfl⟩)),
            (h_abort_fields u _).1, (h_abort_fields u _).2.1⟩
      rw [hu] at this; exact absurd this (by simp)
    have cT : th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent t) = true :=
      (cs_contains_iff th.containsEvent h_contains_event _ _).2 (List.mem_append_right _ (List.mem_cons_self))
    intro u j a1 a2 a3 hwr
    have huL := nAbL u a3
    have hut : u ≠ t := by intro h; rw [h, cT] at a2; exact absurd a2 (by simp)
    rw [eW_C] at hwr
    have hafu : th.activeOrFinalized st.history u = true :=
      (cs_aof_iff th.activeOrFinalized th.eventTxn h_active_or_finalized _ _).2
        ⟨_, (cs_contains_iff th.containsEvent h_contains_event _ _).1 hwr, (h_write_fields u j).2.1⟩
    rw [eC_C u hut] at a2; rw [eAb_C u huL] at a3
    exact (h_release_commit_locks _ _ _ _ _).2 ⟨h_CsLX_hold u j hafu a2 a3 hwr, hut, huL⟩

@[veil]
theorem Commit_CsLW (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Commit.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsLW ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsLW] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, abort_seq_members, abort_seq_entries, abort_seq_nodup, abort_losers, wait_clear_losers_domain, wait_clear_losers_data, release_commit_locks, release_locks, wait_clear_domain, wait_clear_data, event_rebuild])
  intro haf hnc hna hnw
  split_ifs with hcf
  · -- abort branch
    have kX_A : th.eventKind (th.abortEvent t AbortReason.commitSSI) = eabort := (h_abort_fields t AbortReason.commitSSI).1
    have tX_A := (h_abort_fields t AbortReason.commitSSI).2.1
    have n_A_ebegin : eabort ≠ ebegin := by grind
    have n_A_ecommit : eabort ≠ ecommit := by grind
    have n_A_eread : eabort ≠ eread := by grind
    have n_A_ewrite : eabort ≠ ewrite := by grind
    have eRK_A : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_A] at h1; exact absurd h1 n_A_eread)
    have fAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.aborted st.history u = false := fun u =>
      cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tAb_A : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tC_A : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have fC_A : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = false → th.containsEvent st.history e = false := fun e =>
      cs_contains_append_false th.containsEvent h_contains_event _ _ e
    have tAF_A : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eW_A : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_A (Ne.symm n_A_ewrite)))
    have eC_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eCIc_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eB_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eCIb_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eAbO_A : ∀ u, th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
    have nAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u := by
      intro u hu htu
      have : th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
        ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_A, htu⟩
      rw [hu] at this; exact absurd this (by simp)
    intro u hu
    obtain ⟨hw1, hut⟩ := (h_wait_clear_domain _ _ _).1 hu
    obtain ⟨a1, a2, a3⟩ := h_CsLW u hw1
    exact ⟨tAF_A u a1, by rw [eC_A]; exact a2, by rw [eAbO_A u (by rw [tX_A]; exact Ne.symm hut)]; exact a3⟩
  · -- commit branch
    have hL : ∀ b, b ∈ th.abortLosers st.locks st.waits t ↔ th.hasWait st.waits b = true ∧ th.locksHold st.locks t (th.waitKey st.waits b) = true :=
      fun b => h_abort_losers _ _ _ _
    have htL : t ∉ th.abortLosers st.locks st.waits t := by
      intro h; have := ((hL t).1 h).1; rw [hnw] at this; exact absurd this (by simp)
    have hAS : ∀ e, e ∈ th.abortSeq (th.abortLosers st.locks st.waits t) ↔ ∃ b ∈ th.abortLosers st.locks st.waits t, e = th.abortEvent b AbortReason.firstCommitterWins :=
      cs_abortSeq_mem th.abortSeq (fun b => th.abortEvent b AbortReason.firstCommitterWins) th.containsEvent
        h_contains_event h_abort_seq_members h_abort_seq_entries _
    have hASn : (th.abortSeq (th.abortLosers st.locks st.waits t)).Nodup := cs_abortSeq_nodup th.abortSeq h_abort_seq_nodup _
    have hsK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), (th.eventKind x = ecommit ∧ th.eventTxn x = t) ∨ (th.eventKind x = eabort ∧ th.eventTxn x ∈ th.abortLosers st.locks st.waits t) := by
      intro x hx
      rcases List.mem_cons.1 hx with h | h
      · subst h; exact Or.inl (h_commit_fields t)
      · obtain ⟨b, hb, hbe⟩ := (hAS x).1 h
        subst hbe
        exact Or.inr ⟨(h_abort_fields b _).1, by rw [(h_abort_fields b _).2.1]; exact hb⟩
    have dca : ecommit ≠ eabort := by grind
    have dcr : ecommit ≠ eread := by grind
    have dar : eabort ≠ eread := by grind
    have dcw : ecommit ≠ ewrite := by grind
    have daw : eabort ≠ ewrite := by grind
    have dcb : ecommit ≠ ebegin := by grind
    have dab : eabort ≠ ebegin := by grind
    have notK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), ∀ K, ecommit ≠ K → eabort ≠ K → th.eventKind x ≠ K := by
      intro x hx K h1 h2 hk
      rcases hsK x hx with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact h1 (h3.symm.trans hk)
      · exact h2 (h3.symm.trans hk)
    have eRK_C : ∀ u j, th.readKeys (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (fun x hx h1 => absurd h1 (notK x hx eread dcr dar))
    have eW_C : ∀ u j, th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (fun hm => notK _ hm ewrite dcw daw (h_write_fields u j).1)
    have eCIb_C : ∀ u, th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (fun hm => notK _ hm ebegin dcb dab (h_begin_fields u).1)
    have hcs : ∀ u, u ≠ t → th.commitEvent u ∉ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) := by
      intro u hu hm
      rcases hsK _ hm with ⟨-, h2⟩ | ⟨h1, -⟩
      · rw [(h_commit_fields u).2] at h2; exact hu h2
      · rw [(h_commit_fields u).1] at h1; exact dca h1
    have eC_C : ∀ u, u ≠ t → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) :=
      fun u hu => cs_contains_append_eq th.containsEvent h_contains_event _ _ _ (hcs u hu)
    have eCIc_C : ∀ u, u ≠ t → th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) :=
      fun u hu => cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _ (hcs u hu)
    have tC_C : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have tAF_C : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eAb_C : ∀ u, u ∉ th.abortLosers st.locks st.waits t → th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx h1 h2
            rcases hsK x hx with ⟨h3, -⟩ | ⟨-, h4⟩
            · rw [h3] at h1; exact dca h1
            · rw [h2] at h4; exact hu h4)
    have nAbL : ∀ u, th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = false → u ∉ th.abortLosers st.locks st.waits t := by
      intro u hu huL
      have : th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true :=
        (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
          ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ ((hAS _).2 ⟨u, huL, rfl⟩)),
            (h_abort_fields u _).1, (h_abort_fields u _).2.1⟩
      rw [hu] at this; exact absurd this (by simp)
    have cT : th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent t) = true :=
      (cs_contains_iff th.containsEvent h_contains_event _ _).2 (List.mem_append_right _ (List.mem_cons_self))
    intro u hu
    obtain ⟨hw1, huL⟩ := (h_wait_clear_losers_domain _ _ _).1 hu
    have hut : u ≠ t := by intro h; rw [h, hnw] at hw1; exact absurd hw1 (by simp)
    obtain ⟨a1, a2, a3⟩ := h_CsLW u hw1
    exact ⟨tAF_C u a1, by rw [eC_C u hut]; exact a2, by rw [eAb_C u huL]; exact a3⟩

@[veil]
theorem Commit_CsLS_live (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Commit.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsLS_live ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsLS_live] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, abort_seq_members, abort_seq_entries, abort_seq_nodup, abort_losers, wait_clear_losers_domain, wait_clear_losers_data, release_commit_locks, release_locks, wait_clear_domain, wait_clear_data, event_rebuild])
  intro haf hnc hna hnw
  split_ifs with hcf
  · -- abort branch
    have kX_A : th.eventKind (th.abortEvent t AbortReason.commitSSI) = eabort := (h_abort_fields t AbortReason.commitSSI).1
    have tX_A := (h_abort_fields t AbortReason.commitSSI).2.1
    have n_A_ebegin : eabort ≠ ebegin := by grind
    have n_A_ecommit : eabort ≠ ecommit := by grind
    have n_A_eread : eabort ≠ eread := by grind
    have n_A_ewrite : eabort ≠ ewrite := by grind
    have eRK_A : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_A] at h1; exact absurd h1 n_A_eread)
    have fAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.aborted st.history u = false := fun u =>
      cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tAb_A : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tC_A : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have fC_A : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = false → th.containsEvent st.history e = false := fun e =>
      cs_contains_append_false th.containsEvent h_contains_event _ _ e
    have tAF_A : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eW_A : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_A (Ne.symm n_A_ewrite)))
    have eC_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eCIc_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eB_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eCIb_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eAbO_A : ∀ u, th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
    have nAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u := by
      intro u hu htu
      have : th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
        ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_A, htu⟩
      rw [hu] at this; exact absurd this (by simp)
    intro u j htu hh
    rw [eAbO_A u (by rw [tX_A]; exact htu)]
    exact h_CsLS_live u j hh
  · -- commit branch
    have hL : ∀ b, b ∈ th.abortLosers st.locks st.waits t ↔ th.hasWait st.waits b = true ∧ th.locksHold st.locks t (th.waitKey st.waits b) = true :=
      fun b => h_abort_losers _ _ _ _
    have htL : t ∉ th.abortLosers st.locks st.waits t := by
      intro h; have := ((hL t).1 h).1; rw [hnw] at this; exact absurd this (by simp)
    have hAS : ∀ e, e ∈ th.abortSeq (th.abortLosers st.locks st.waits t) ↔ ∃ b ∈ th.abortLosers st.locks st.waits t, e = th.abortEvent b AbortReason.firstCommitterWins :=
      cs_abortSeq_mem th.abortSeq (fun b => th.abortEvent b AbortReason.firstCommitterWins) th.containsEvent
        h_contains_event h_abort_seq_members h_abort_seq_entries _
    have hASn : (th.abortSeq (th.abortLosers st.locks st.waits t)).Nodup := cs_abortSeq_nodup th.abortSeq h_abort_seq_nodup _
    have hsK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), (th.eventKind x = ecommit ∧ th.eventTxn x = t) ∨ (th.eventKind x = eabort ∧ th.eventTxn x ∈ th.abortLosers st.locks st.waits t) := by
      intro x hx
      rcases List.mem_cons.1 hx with h | h
      · subst h; exact Or.inl (h_commit_fields t)
      · obtain ⟨b, hb, hbe⟩ := (hAS x).1 h
        subst hbe
        exact Or.inr ⟨(h_abort_fields b _).1, by rw [(h_abort_fields b _).2.1]; exact hb⟩
    have dca : ecommit ≠ eabort := by grind
    have dcr : ecommit ≠ eread := by grind
    have dar : eabort ≠ eread := by grind
    have dcw : ecommit ≠ ewrite := by grind
    have daw : eabort ≠ ewrite := by grind
    have dcb : ecommit ≠ ebegin := by grind
    have dab : eabort ≠ ebegin := by grind
    have notK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), ∀ K, ecommit ≠ K → eabort ≠ K → th.eventKind x ≠ K := by
      intro x hx K h1 h2 hk
      rcases hsK x hx with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact h1 (h3.symm.trans hk)
      · exact h2 (h3.symm.trans hk)
    have eRK_C : ∀ u j, th.readKeys (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (fun x hx h1 => absurd h1 (notK x hx eread dcr dar))
    have eW_C : ∀ u j, th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (fun hm => notK _ hm ewrite dcw daw (h_write_fields u j).1)
    have eCIb_C : ∀ u, th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (fun hm => notK _ hm ebegin dcb dab (h_begin_fields u).1)
    have hcs : ∀ u, u ≠ t → th.commitEvent u ∉ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) := by
      intro u hu hm
      rcases hsK _ hm with ⟨-, h2⟩ | ⟨h1, -⟩
      · rw [(h_commit_fields u).2] at h2; exact hu h2
      · rw [(h_commit_fields u).1] at h1; exact dca h1
    have eC_C : ∀ u, u ≠ t → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) :=
      fun u hu => cs_contains_append_eq th.containsEvent h_contains_event _ _ _ (hcs u hu)
    have eCIc_C : ∀ u, u ≠ t → th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) :=
      fun u hu => cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _ (hcs u hu)
    have tC_C : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have tAF_C : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eAb_C : ∀ u, u ∉ th.abortLosers st.locks st.waits t → th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx h1 h2
            rcases hsK x hx with ⟨h3, -⟩ | ⟨-, h4⟩
            · rw [h3] at h1; exact dca h1
            · rw [h2] at h4; exact hu h4)
    have nAbL : ∀ u, th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = false → u ∉ th.abortLosers st.locks st.waits t := by
      intro u hu huL
      have : th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true :=
        (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
          ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ ((hAS _).2 ⟨u, huL, rfl⟩)),
            (h_abort_fields u _).1, (h_abort_fields u _).2.1⟩
      rw [hu] at this; exact absurd this (by simp)
    have cT : th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent t) = true :=
      (cs_contains_iff th.containsEvent h_contains_event _ _).2 (List.mem_append_right _ (List.mem_cons_self))
    intro u j huL hh
    rw [eAb_C u huL]
    exact h_CsLS_live u j hh

@[veil]
theorem Commit_CsLS_read (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Commit.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsLS_read ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsLS_read] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, abort_seq_members, abort_seq_entries, abort_seq_nodup, abort_losers, wait_clear_losers_domain, wait_clear_losers_data, release_commit_locks, release_locks, wait_clear_domain, wait_clear_data, event_rebuild])
  intro haf hnc hna hnw
  split_ifs with hcf
  · -- abort branch
    have kX_A : th.eventKind (th.abortEvent t AbortReason.commitSSI) = eabort := (h_abort_fields t AbortReason.commitSSI).1
    have tX_A := (h_abort_fields t AbortReason.commitSSI).2.1
    have n_A_ebegin : eabort ≠ ebegin := by grind
    have n_A_ecommit : eabort ≠ ecommit := by grind
    have n_A_eread : eabort ≠ eread := by grind
    have n_A_ewrite : eabort ≠ ewrite := by grind
    have eRK_A : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_A] at h1; exact absurd h1 n_A_eread)
    have fAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.aborted st.history u = false := fun u =>
      cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tAb_A : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tC_A : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have fC_A : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = false → th.containsEvent st.history e = false := fun e =>
      cs_contains_append_false th.containsEvent h_contains_event _ _ e
    have tAF_A : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eW_A : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_A (Ne.symm n_A_ewrite)))
    have eC_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eCIc_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eB_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eCIb_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eAbO_A : ∀ u, th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
    have nAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u := by
      intro u hu htu
      have : th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
        ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_A, htu⟩
      rw [hu] at this; exact absurd this (by simp)
    intro u j htu hh
    rw [eRK_A]
    exact h_CsLS_read u j hh
  · -- commit branch
    have hL : ∀ b, b ∈ th.abortLosers st.locks st.waits t ↔ th.hasWait st.waits b = true ∧ th.locksHold st.locks t (th.waitKey st.waits b) = true :=
      fun b => h_abort_losers _ _ _ _
    have htL : t ∉ th.abortLosers st.locks st.waits t := by
      intro h; have := ((hL t).1 h).1; rw [hnw] at this; exact absurd this (by simp)
    have hAS : ∀ e, e ∈ th.abortSeq (th.abortLosers st.locks st.waits t) ↔ ∃ b ∈ th.abortLosers st.locks st.waits t, e = th.abortEvent b AbortReason.firstCommitterWins :=
      cs_abortSeq_mem th.abortSeq (fun b => th.abortEvent b AbortReason.firstCommitterWins) th.containsEvent
        h_contains_event h_abort_seq_members h_abort_seq_entries _
    have hASn : (th.abortSeq (th.abortLosers st.locks st.waits t)).Nodup := cs_abortSeq_nodup th.abortSeq h_abort_seq_nodup _
    have hsK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), (th.eventKind x = ecommit ∧ th.eventTxn x = t) ∨ (th.eventKind x = eabort ∧ th.eventTxn x ∈ th.abortLosers st.locks st.waits t) := by
      intro x hx
      rcases List.mem_cons.1 hx with h | h
      · subst h; exact Or.inl (h_commit_fields t)
      · obtain ⟨b, hb, hbe⟩ := (hAS x).1 h
        subst hbe
        exact Or.inr ⟨(h_abort_fields b _).1, by rw [(h_abort_fields b _).2.1]; exact hb⟩
    have dca : ecommit ≠ eabort := by grind
    have dcr : ecommit ≠ eread := by grind
    have dar : eabort ≠ eread := by grind
    have dcw : ecommit ≠ ewrite := by grind
    have daw : eabort ≠ ewrite := by grind
    have dcb : ecommit ≠ ebegin := by grind
    have dab : eabort ≠ ebegin := by grind
    have notK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), ∀ K, ecommit ≠ K → eabort ≠ K → th.eventKind x ≠ K := by
      intro x hx K h1 h2 hk
      rcases hsK x hx with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact h1 (h3.symm.trans hk)
      · exact h2 (h3.symm.trans hk)
    have eRK_C : ∀ u j, th.readKeys (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (fun x hx h1 => absurd h1 (notK x hx eread dcr dar))
    have eW_C : ∀ u j, th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (fun hm => notK _ hm ewrite dcw daw (h_write_fields u j).1)
    have eCIb_C : ∀ u, th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (fun hm => notK _ hm ebegin dcb dab (h_begin_fields u).1)
    have hcs : ∀ u, u ≠ t → th.commitEvent u ∉ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) := by
      intro u hu hm
      rcases hsK _ hm with ⟨-, h2⟩ | ⟨h1, -⟩
      · rw [(h_commit_fields u).2] at h2; exact hu h2
      · rw [(h_commit_fields u).1] at h1; exact dca h1
    have eC_C : ∀ u, u ≠ t → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) :=
      fun u hu => cs_contains_append_eq th.containsEvent h_contains_event _ _ _ (hcs u hu)
    have eCIc_C : ∀ u, u ≠ t → th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) :=
      fun u hu => cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _ (hcs u hu)
    have tC_C : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have tAF_C : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eAb_C : ∀ u, u ∉ th.abortLosers st.locks st.waits t → th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx h1 h2
            rcases hsK x hx with ⟨h3, -⟩ | ⟨-, h4⟩
            · rw [h3] at h1; exact dca h1
            · rw [h2] at h4; exact hu h4)
    have nAbL : ∀ u, th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = false → u ∉ th.abortLosers st.locks st.waits t := by
      intro u hu huL
      have : th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true :=
        (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
          ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ ((hAS _).2 ⟨u, huL, rfl⟩)),
            (h_abort_fields u _).1, (h_abort_fields u _).2.1⟩
      rw [hu] at this; exact absurd this (by simp)
    have cT : th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent t) = true :=
      (cs_contains_iff th.containsEvent h_contains_event _ _).2 (List.mem_append_right _ (List.mem_cons_self))
    intro u j huL hh
    rw [eRK_C]
    exact h_CsLS_read u j hh

@[veil]
theorem Commit_CsLS_hold (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Commit.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsLS_hold ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsLS_hold] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, abort_seq_members, abort_seq_entries, abort_seq_nodup, abort_losers, wait_clear_losers_domain, wait_clear_losers_data, release_commit_locks, release_locks, wait_clear_domain, wait_clear_data, event_rebuild])
  intro haf hnc hna hnw
  split_ifs with hcf
  · -- abort branch
    have kX_A : th.eventKind (th.abortEvent t AbortReason.commitSSI) = eabort := (h_abort_fields t AbortReason.commitSSI).1
    have tX_A := (h_abort_fields t AbortReason.commitSSI).2.1
    have n_A_ebegin : eabort ≠ ebegin := by grind
    have n_A_ecommit : eabort ≠ ecommit := by grind
    have n_A_eread : eabort ≠ eread := by grind
    have n_A_ewrite : eabort ≠ ewrite := by grind
    have eRK_A : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_A] at h1; exact absurd h1 n_A_eread)
    have fAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.aborted st.history u = false := fun u =>
      cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tAb_A : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tC_A : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have fC_A : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = false → th.containsEvent st.history e = false := fun e =>
      cs_contains_append_false th.containsEvent h_contains_event _ _ e
    have tAF_A : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eW_A : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_A (Ne.symm n_A_ewrite)))
    have eC_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eCIc_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eB_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eCIb_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eAbO_A : ∀ u, th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
    have nAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u := by
      intro u hu htu
      have : th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
        ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_A, htu⟩
      rw [hu] at this; exact absurd this (by simp)
    intro u j ha hr
    have hut := nAb_A u ha
    rw [tX_A] at hut
    rw [eAbO_A u (by rw [tX_A]; exact hut)] at ha; rw [eRK_A] at hr
    exact ⟨hut, h_CsLS_hold u j ha hr⟩
  · -- commit branch
    have hL : ∀ b, b ∈ th.abortLosers st.locks st.waits t ↔ th.hasWait st.waits b = true ∧ th.locksHold st.locks t (th.waitKey st.waits b) = true :=
      fun b => h_abort_losers _ _ _ _
    have htL : t ∉ th.abortLosers st.locks st.waits t := by
      intro h; have := ((hL t).1 h).1; rw [hnw] at this; exact absurd this (by simp)
    have hAS : ∀ e, e ∈ th.abortSeq (th.abortLosers st.locks st.waits t) ↔ ∃ b ∈ th.abortLosers st.locks st.waits t, e = th.abortEvent b AbortReason.firstCommitterWins :=
      cs_abortSeq_mem th.abortSeq (fun b => th.abortEvent b AbortReason.firstCommitterWins) th.containsEvent
        h_contains_event h_abort_seq_members h_abort_seq_entries _
    have hASn : (th.abortSeq (th.abortLosers st.locks st.waits t)).Nodup := cs_abortSeq_nodup th.abortSeq h_abort_seq_nodup _
    have hsK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), (th.eventKind x = ecommit ∧ th.eventTxn x = t) ∨ (th.eventKind x = eabort ∧ th.eventTxn x ∈ th.abortLosers st.locks st.waits t) := by
      intro x hx
      rcases List.mem_cons.1 hx with h | h
      · subst h; exact Or.inl (h_commit_fields t)
      · obtain ⟨b, hb, hbe⟩ := (hAS x).1 h
        subst hbe
        exact Or.inr ⟨(h_abort_fields b _).1, by rw [(h_abort_fields b _).2.1]; exact hb⟩
    have dca : ecommit ≠ eabort := by grind
    have dcr : ecommit ≠ eread := by grind
    have dar : eabort ≠ eread := by grind
    have dcw : ecommit ≠ ewrite := by grind
    have daw : eabort ≠ ewrite := by grind
    have dcb : ecommit ≠ ebegin := by grind
    have dab : eabort ≠ ebegin := by grind
    have notK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), ∀ K, ecommit ≠ K → eabort ≠ K → th.eventKind x ≠ K := by
      intro x hx K h1 h2 hk
      rcases hsK x hx with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact h1 (h3.symm.trans hk)
      · exact h2 (h3.symm.trans hk)
    have eRK_C : ∀ u j, th.readKeys (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (fun x hx h1 => absurd h1 (notK x hx eread dcr dar))
    have eW_C : ∀ u j, th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (fun hm => notK _ hm ewrite dcw daw (h_write_fields u j).1)
    have eCIb_C : ∀ u, th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (fun hm => notK _ hm ebegin dcb dab (h_begin_fields u).1)
    have hcs : ∀ u, u ≠ t → th.commitEvent u ∉ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) := by
      intro u hu hm
      rcases hsK _ hm with ⟨-, h2⟩ | ⟨h1, -⟩
      · rw [(h_commit_fields u).2] at h2; exact hu h2
      · rw [(h_commit_fields u).1] at h1; exact dca h1
    have eC_C : ∀ u, u ≠ t → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) :=
      fun u hu => cs_contains_append_eq th.containsEvent h_contains_event _ _ _ (hcs u hu)
    have eCIc_C : ∀ u, u ≠ t → th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) :=
      fun u hu => cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _ (hcs u hu)
    have tC_C : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have tAF_C : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eAb_C : ∀ u, u ∉ th.abortLosers st.locks st.waits t → th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx h1 h2
            rcases hsK x hx with ⟨h3, -⟩ | ⟨-, h4⟩
            · rw [h3] at h1; exact dca h1
            · rw [h2] at h4; exact hu h4)
    have nAbL : ∀ u, th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = false → u ∉ th.abortLosers st.locks st.waits t := by
      intro u hu huL
      have : th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true :=
        (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
          ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ ((hAS _).2 ⟨u, huL, rfl⟩)),
            (h_abort_fields u _).1, (h_abort_fields u _).2.1⟩
      rw [hu] at this; exact absurd this (by simp)
    have cT : th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent t) = true :=
      (cs_contains_iff th.containsEvent h_contains_event _ _).2 (List.mem_append_right _ (List.mem_cons_self))
    intro u j ha hr
    have huL := nAbL u ha
    rw [eAb_C u huL] at ha; rw [eRK_C] at hr
    exact ⟨huL, h_CsLS_hold u j ha hr⟩

@[veil]
theorem Commit_CsLF (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Commit.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsLF ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsLF, CsLX_hold] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, abort_seq_members, abort_seq_entries, abort_seq_nodup, abort_losers, wait_clear_losers_domain, wait_clear_losers_data, release_commit_locks, release_locks, wait_clear_domain, wait_clear_data, event_rebuild])
  intro haf hnc hna hnw
  split_ifs with hcf
  · -- abort branch
    have kX_A : th.eventKind (th.abortEvent t AbortReason.commitSSI) = eabort := (h_abort_fields t AbortReason.commitSSI).1
    have tX_A := (h_abort_fields t AbortReason.commitSSI).2.1
    have n_A_ebegin : eabort ≠ ebegin := by grind
    have n_A_ecommit : eabort ≠ ecommit := by grind
    have n_A_eread : eabort ≠ eread := by grind
    have n_A_ewrite : eabort ≠ ewrite := by grind
    have eRK_A : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_A] at h1; exact absurd h1 n_A_eread)
    have fAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.aborted st.history u = false := fun u =>
      cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tAb_A : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tC_A : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have fC_A : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = false → th.containsEvent st.history e = false := fun e =>
      cs_contains_append_false th.containsEvent h_contains_event _ _ e
    have tAF_A : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eW_A : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_A (Ne.symm n_A_ewrite)))
    have eC_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eCIc_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eB_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eCIb_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eAbO_A : ∀ u, th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
    have nAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u := by
      intro u hu htu
      have : th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
        ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_A, htu⟩
      rw [hu] at this; exact absurd this (by simp)
    intro u c hc hwu hwc
    have hwu' := (h_wait_clear_domain _ _ _).1 hwu
    rw [h_wait_clear_data _ _ _ hwu'.1 hwu'.2] at hwc
    rw [eC_A] at hc; rw [eW_A] at hwc
    rw [eCIc_A, eCIb_A]
    exact h_CsLF u c hc hwu'.1 hwc
  · -- commit branch
    have hL : ∀ b, b ∈ th.abortLosers st.locks st.waits t ↔ th.hasWait st.waits b = true ∧ th.locksHold st.locks t (th.waitKey st.waits b) = true :=
      fun b => h_abort_losers _ _ _ _
    have htL : t ∉ th.abortLosers st.locks st.waits t := by
      intro h; have := ((hL t).1 h).1; rw [hnw] at this; exact absurd this (by simp)
    have hAS : ∀ e, e ∈ th.abortSeq (th.abortLosers st.locks st.waits t) ↔ ∃ b ∈ th.abortLosers st.locks st.waits t, e = th.abortEvent b AbortReason.firstCommitterWins :=
      cs_abortSeq_mem th.abortSeq (fun b => th.abortEvent b AbortReason.firstCommitterWins) th.containsEvent
        h_contains_event h_abort_seq_members h_abort_seq_entries _
    have hASn : (th.abortSeq (th.abortLosers st.locks st.waits t)).Nodup := cs_abortSeq_nodup th.abortSeq h_abort_seq_nodup _
    have hsK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), (th.eventKind x = ecommit ∧ th.eventTxn x = t) ∨ (th.eventKind x = eabort ∧ th.eventTxn x ∈ th.abortLosers st.locks st.waits t) := by
      intro x hx
      rcases List.mem_cons.1 hx with h | h
      · subst h; exact Or.inl (h_commit_fields t)
      · obtain ⟨b, hb, hbe⟩ := (hAS x).1 h
        subst hbe
        exact Or.inr ⟨(h_abort_fields b _).1, by rw [(h_abort_fields b _).2.1]; exact hb⟩
    have dca : ecommit ≠ eabort := by grind
    have dcr : ecommit ≠ eread := by grind
    have dar : eabort ≠ eread := by grind
    have dcw : ecommit ≠ ewrite := by grind
    have daw : eabort ≠ ewrite := by grind
    have dcb : ecommit ≠ ebegin := by grind
    have dab : eabort ≠ ebegin := by grind
    have notK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), ∀ K, ecommit ≠ K → eabort ≠ K → th.eventKind x ≠ K := by
      intro x hx K h1 h2 hk
      rcases hsK x hx with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact h1 (h3.symm.trans hk)
      · exact h2 (h3.symm.trans hk)
    have eRK_C : ∀ u j, th.readKeys (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (fun x hx h1 => absurd h1 (notK x hx eread dcr dar))
    have eW_C : ∀ u j, th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (fun hm => notK _ hm ewrite dcw daw (h_write_fields u j).1)
    have eCIb_C : ∀ u, th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (fun hm => notK _ hm ebegin dcb dab (h_begin_fields u).1)
    have hcs : ∀ u, u ≠ t → th.commitEvent u ∉ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) := by
      intro u hu hm
      rcases hsK _ hm with ⟨-, h2⟩ | ⟨h1, -⟩
      · rw [(h_commit_fields u).2] at h2; exact hu h2
      · rw [(h_commit_fields u).1] at h1; exact dca h1
    have eC_C : ∀ u, u ≠ t → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) :=
      fun u hu => cs_contains_append_eq th.containsEvent h_contains_event _ _ _ (hcs u hu)
    have eCIc_C : ∀ u, u ≠ t → th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) :=
      fun u hu => cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _ (hcs u hu)
    have tC_C : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have tAF_C : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eAb_C : ∀ u, u ∉ th.abortLosers st.locks st.waits t → th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx h1 h2
            rcases hsK x hx with ⟨h3, -⟩ | ⟨-, h4⟩
            · rw [h3] at h1; exact dca h1
            · rw [h2] at h4; exact hu h4)
    have nAbL : ∀ u, th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = false → u ∉ th.abortLosers st.locks st.waits t := by
      intro u hu huL
      have : th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true :=
        (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
          ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ ((hAS _).2 ⟨u, huL, rfl⟩)),
            (h_abort_fields u _).1, (h_abort_fields u _).2.1⟩
      rw [hu] at this; exact absurd this (by simp)
    have cT : th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent t) = true :=
      (cs_contains_iff th.containsEvent h_contains_event _ _).2 (List.mem_append_right _ (List.mem_cons_self))
    intro u c hc hwu hwc
    obtain ⟨hw1, huL⟩ := (h_wait_clear_losers_domain _ _ _).1 hwu
    rw [h_wait_clear_losers_data _ _ _ hw1 huL] at hwc
    rw [eW_C] at hwc
    by_cases hct : c = t
    · rw [hct] at hwc
      exfalso
      have := h_CsLX_hold _ _ haf hnc hna hwc
      exact huL ((hL u).2 ⟨hw1, this⟩)
    · rw [eC_C c hct] at hc
      rw [eCIc_C c hct, eCIb_C]
      exact h_CsLF u c hc hw1 hwc

@[veil]
theorem Commit_CsF0 (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Commit.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsF0 ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsF0] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, abort_seq_members, abort_seq_entries, abort_seq_nodup, abort_losers, wait_clear_losers_domain, wait_clear_losers_data, release_commit_locks, release_locks, wait_clear_domain, wait_clear_data, event_rebuild])
  intro haf hnc hna hnw
  split_ifs with hcf
  · -- abort branch
    have kX_A : th.eventKind (th.abortEvent t AbortReason.commitSSI) = eabort := (h_abort_fields t AbortReason.commitSSI).1
    have tX_A := (h_abort_fields t AbortReason.commitSSI).2.1
    have n_A_ebegin : eabort ≠ ebegin := by grind
    have n_A_ecommit : eabort ≠ ecommit := by grind
    have n_A_eread : eabort ≠ eread := by grind
    have n_A_ewrite : eabort ≠ ewrite := by grind
    have eRK_A : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_A] at h1; exact absurd h1 n_A_eread)
    have fAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.aborted st.history u = false := fun u =>
      cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tAb_A : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tC_A : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have fC_A : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = false → th.containsEvent st.history e = false := fun e =>
      cs_contains_append_false th.containsEvent h_contains_event _ _ e
    have tAF_A : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eW_A : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_A (Ne.symm n_A_ewrite)))
    have eC_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eCIc_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eB_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eCIb_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eAbO_A : ∀ u, th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
    have nAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u := by
      intro u hu htu
      have : th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
        ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_A, htu⟩
      rw [hu] at this; exact absurd this (by simp)
    intro a b j hne haa hab hwa hwb
    simp only [eW_A, eC_A, eCIc_A, eCIb_A] at hwa hwb ⊢
    exact h_CsF0 a b j hne (fAb_A a haa) (fAb_A b hab) hwa hwb
  · -- commit branch
    have hL : ∀ b, b ∈ th.abortLosers st.locks st.waits t ↔ th.hasWait st.waits b = true ∧ th.locksHold st.locks t (th.waitKey st.waits b) = true :=
      fun b => h_abort_losers _ _ _ _
    have htL : t ∉ th.abortLosers st.locks st.waits t := by
      intro h; have := ((hL t).1 h).1; rw [hnw] at this; exact absurd this (by simp)
    have hAS : ∀ e, e ∈ th.abortSeq (th.abortLosers st.locks st.waits t) ↔ ∃ b ∈ th.abortLosers st.locks st.waits t, e = th.abortEvent b AbortReason.firstCommitterWins :=
      cs_abortSeq_mem th.abortSeq (fun b => th.abortEvent b AbortReason.firstCommitterWins) th.containsEvent
        h_contains_event h_abort_seq_members h_abort_seq_entries _
    have hASn : (th.abortSeq (th.abortLosers st.locks st.waits t)).Nodup := cs_abortSeq_nodup th.abortSeq h_abort_seq_nodup _
    have hsK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), (th.eventKind x = ecommit ∧ th.eventTxn x = t) ∨ (th.eventKind x = eabort ∧ th.eventTxn x ∈ th.abortLosers st.locks st.waits t) := by
      intro x hx
      rcases List.mem_cons.1 hx with h | h
      · subst h; exact Or.inl (h_commit_fields t)
      · obtain ⟨b, hb, hbe⟩ := (hAS x).1 h
        subst hbe
        exact Or.inr ⟨(h_abort_fields b _).1, by rw [(h_abort_fields b _).2.1]; exact hb⟩
    have dca : ecommit ≠ eabort := by grind
    have dcr : ecommit ≠ eread := by grind
    have dar : eabort ≠ eread := by grind
    have dcw : ecommit ≠ ewrite := by grind
    have daw : eabort ≠ ewrite := by grind
    have dcb : ecommit ≠ ebegin := by grind
    have dab : eabort ≠ ebegin := by grind
    have notK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), ∀ K, ecommit ≠ K → eabort ≠ K → th.eventKind x ≠ K := by
      intro x hx K h1 h2 hk
      rcases hsK x hx with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact h1 (h3.symm.trans hk)
      · exact h2 (h3.symm.trans hk)
    have eRK_C : ∀ u j, th.readKeys (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (fun x hx h1 => absurd h1 (notK x hx eread dcr dar))
    have eW_C : ∀ u j, th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (fun hm => notK _ hm ewrite dcw daw (h_write_fields u j).1)
    have eCIb_C : ∀ u, th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (fun hm => notK _ hm ebegin dcb dab (h_begin_fields u).1)
    have hcs : ∀ u, u ≠ t → th.commitEvent u ∉ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) := by
      intro u hu hm
      rcases hsK _ hm with ⟨-, h2⟩ | ⟨h1, -⟩
      · rw [(h_commit_fields u).2] at h2; exact hu h2
      · rw [(h_commit_fields u).1] at h1; exact dca h1
    have eC_C : ∀ u, u ≠ t → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) :=
      fun u hu => cs_contains_append_eq th.containsEvent h_contains_event _ _ _ (hcs u hu)
    have eCIc_C : ∀ u, u ≠ t → th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) :=
      fun u hu => cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _ (hcs u hu)
    have tC_C : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have tAF_C : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eAb_C : ∀ u, u ∉ th.abortLosers st.locks st.waits t → th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx h1 h2
            rcases hsK x hx with ⟨h3, -⟩ | ⟨-, h4⟩
            · rw [h3] at h1; exact dca h1
            · rw [h2] at h4; exact hu h4)
    have nAbL : ∀ u, th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = false → u ∉ th.abortLosers st.locks st.waits t := by
      intro u hu huL
      have : th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true :=
        (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
          ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ ((hAS _).2 ⟨u, huL, rfl⟩)),
            (h_abort_fields u _).1, (h_abort_fields u _).2.1⟩
      rw [hu] at this; exact absurd this (by simp)
    have cT : th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent t) = true :=
      (cs_contains_iff th.containsEvent h_contains_event _ _).2 (List.mem_append_right _ (List.mem_cons_self))
    intro a b j hne haa hab hwa hwb
    have haL := nAbL a haa
    have hbL := nAbL b hab
    rw [eAb_C a haL] at haa; rw [eAb_C b hbL] at hab
    rw [eW_C] at hwa hwb
    rcases h_CsF0 a b j hne haa hab hwa hwb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hat : a ≠ t := fun h => by rw [h, hnc] at h1; exact absurd h1 (by simp)
      left; exact ⟨tC_C _ h1, by rw [eCIc_C a hat, eCIb_C]; exact h2⟩
    · have hbt : b ≠ t := fun h => by rw [h, hnc] at h1; exact absurd h1 (by simp)
      right; exact ⟨tC_C _ h1, by rw [eCIc_C b hbt, eCIb_C]; exact h2⟩

@[veil]
theorem Commit_CsDL (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Commit.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsDL ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsDL] (assumptions := [release_locks, wait_clear_domain, wait_clear_data, release_commit_locks, wait_clear_losers_domain, wait_clear_losers_data])
  intro haf hnc hna hnw
  split_ifs with hcf
  · exact cs_dl_sub th.hasWait th.waitKey th.locksHold st.waits _ st.locks _ h_CsDL
      (fun u hu => ((h_wait_clear_domain _ _ _).1 hu).1)
      (fun u hu => h_wait_clear_data _ _ _ ((h_wait_clear_domain _ _ _).1 hu).1 ((h_wait_clear_domain _ _ _).1 hu).2)
      (fun u j hu => ((h_release_locks _ _ _ _).1 hu).1) _
  · exact cs_dl_sub th.hasWait th.waitKey th.locksHold st.waits _ st.locks _ h_CsDL
      (fun u hu => ((h_wait_clear_losers_domain _ _ _).1 hu).1)
      (fun u hu => h_wait_clear_losers_data _ _ _ ((h_wait_clear_losers_domain _ _ _).1 hu).1 ((h_wait_clear_losers_domain _ _ _).1 hu).2)
      (fun u j hu => ((h_release_commit_locks _ _ _ _ _).1 hu).1) _

@[veil]
theorem Commit_CsF1_out (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Commit.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsF1_out ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsF1_out] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, abort_seq_members, abort_seq_entries, abort_seq_nodup, abort_losers, wait_clear_losers_domain, wait_clear_losers_data, release_commit_locks, release_locks, wait_clear_domain, wait_clear_data, event_rebuild])
  intro haf hnc hna hnw
  split_ifs with hcf
  · -- abort branch
    have kX_A : th.eventKind (th.abortEvent t AbortReason.commitSSI) = eabort := (h_abort_fields t AbortReason.commitSSI).1
    have tX_A := (h_abort_fields t AbortReason.commitSSI).2.1
    have n_A_ebegin : eabort ≠ ebegin := by grind
    have n_A_ecommit : eabort ≠ ecommit := by grind
    have n_A_eread : eabort ≠ eread := by grind
    have n_A_ewrite : eabort ≠ ewrite := by grind
    have eRK_A : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_A] at h1; exact absurd h1 n_A_eread)
    have fAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.aborted st.history u = false := fun u =>
      cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tAb_A : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tC_A : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have fC_A : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = false → th.containsEvent st.history e = false := fun e =>
      cs_contains_append_false th.containsEvent h_contains_event _ _ e
    have tAF_A : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eW_A : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_A (Ne.symm n_A_ewrite)))
    have eC_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eCIc_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eB_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eCIb_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eAbO_A : ∀ u, th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
    have nAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u := by
      intro u hu htu
      have : th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
        ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_A, htu⟩
      rw [hu] at this; exact absurd this (by simp)
    intro r w j hne har haw hrk hwk hc1 hc2
    have hxt := nAb_A r har
    rw [tX_A] at hxt
    simp only [eRK_A, eW_A, eC_A, eCIc_A, eCIb_A] at hrk hwk hc1 hc2
    exact ⟨hxt, h_CsF1_out r w j hne (fAb_A r har) (fAb_A w haw) hrk hwk hc1 hc2⟩
  · -- commit branch
    have hL : ∀ b, b ∈ th.abortLosers st.locks st.waits t ↔ th.hasWait st.waits b = true ∧ th.locksHold st.locks t (th.waitKey st.waits b) = true :=
      fun b => h_abort_losers _ _ _ _
    have htL : t ∉ th.abortLosers st.locks st.waits t := by
      intro h; have := ((hL t).1 h).1; rw [hnw] at this; exact absurd this (by simp)
    have hAS : ∀ e, e ∈ th.abortSeq (th.abortLosers st.locks st.waits t) ↔ ∃ b ∈ th.abortLosers st.locks st.waits t, e = th.abortEvent b AbortReason.firstCommitterWins :=
      cs_abortSeq_mem th.abortSeq (fun b => th.abortEvent b AbortReason.firstCommitterWins) th.containsEvent
        h_contains_event h_abort_seq_members h_abort_seq_entries _
    have hASn : (th.abortSeq (th.abortLosers st.locks st.waits t)).Nodup := cs_abortSeq_nodup th.abortSeq h_abort_seq_nodup _
    have hsK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), (th.eventKind x = ecommit ∧ th.eventTxn x = t) ∨ (th.eventKind x = eabort ∧ th.eventTxn x ∈ th.abortLosers st.locks st.waits t) := by
      intro x hx
      rcases List.mem_cons.1 hx with h | h
      · subst h; exact Or.inl (h_commit_fields t)
      · obtain ⟨b, hb, hbe⟩ := (hAS x).1 h
        subst hbe
        exact Or.inr ⟨(h_abort_fields b _).1, by rw [(h_abort_fields b _).2.1]; exact hb⟩
    have dca : ecommit ≠ eabort := by grind
    have dcr : ecommit ≠ eread := by grind
    have dar : eabort ≠ eread := by grind
    have dcw : ecommit ≠ ewrite := by grind
    have daw : eabort ≠ ewrite := by grind
    have dcb : ecommit ≠ ebegin := by grind
    have dab : eabort ≠ ebegin := by grind
    have notK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), ∀ K, ecommit ≠ K → eabort ≠ K → th.eventKind x ≠ K := by
      intro x hx K h1 h2 hk
      rcases hsK x hx with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact h1 (h3.symm.trans hk)
      · exact h2 (h3.symm.trans hk)
    have eRK_C : ∀ u j, th.readKeys (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (fun x hx h1 => absurd h1 (notK x hx eread dcr dar))
    have eW_C : ∀ u j, th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (fun hm => notK _ hm ewrite dcw daw (h_write_fields u j).1)
    have eCIb_C : ∀ u, th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (fun hm => notK _ hm ebegin dcb dab (h_begin_fields u).1)
    have hcs : ∀ u, u ≠ t → th.commitEvent u ∉ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) := by
      intro u hu hm
      rcases hsK _ hm with ⟨-, h2⟩ | ⟨h1, -⟩
      · rw [(h_commit_fields u).2] at h2; exact hu h2
      · rw [(h_commit_fields u).1] at h1; exact dca h1
    have eC_C : ∀ u, u ≠ t → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) :=
      fun u hu => cs_contains_append_eq th.containsEvent h_contains_event _ _ _ (hcs u hu)
    have eCIc_C : ∀ u, u ≠ t → th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) :=
      fun u hu => cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _ (hcs u hu)
    have tC_C : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have tAF_C : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eAb_C : ∀ u, u ∉ th.abortLosers st.locks st.waits t → th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx h1 h2
            rcases hsK x hx with ⟨h3, -⟩ | ⟨-, h4⟩
            · rw [h3] at h1; exact dca h1
            · rw [h2] at h4; exact hu h4)
    have nAbL : ∀ u, th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = false → u ∉ th.abortLosers st.locks st.waits t := by
      intro u hu huL
      have : th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true :=
        (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
          ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ ((hAS _).2 ⟨u, huL, rfl⟩)),
            (h_abort_fields u _).1, (h_abort_fields u _).2.1⟩
      rw [hu] at this; exact absurd this (by simp)
    have cT : th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent t) = true :=
      (cs_contains_iff th.containsEvent h_contains_event _ _).2 (List.mem_append_right _ (List.mem_cons_self))
    intro r w j hne har haw hrk hwk hc1 hc2
    have hrL := nAbL r har
    have hwL := nAbL w haw
    rw [eAb_C r hrL] at har; rw [eAb_C w hwL] at haw
    rw [eRK_C] at hrk; rw [eW_C] at hwk
    refine ⟨hrL, h_CsF1_out r w j hne har haw hrk hwk ?_ ?_⟩
    · intro hcr
      have hrt : r ≠ t := fun h => by rw [h, hnc] at hcr; exact absurd hcr (by simp)
      have := hc1 (tC_C _ hcr)
      rwa [eCIb_C, eCIc_C r hrt] at this
    · intro hcw
      have hwt : w ≠ t := fun h => by rw [h, hnc] at hcw; exact absurd hcw (by simp)
      have := hc2 (tC_C _ hcw)
      rwa [eCIb_C, eCIc_C w hwt] at this

@[veil]
theorem Commit_CsF1_in (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Commit.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsF1_in ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsF1_in] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, abort_seq_members, abort_seq_entries, abort_seq_nodup, abort_losers, wait_clear_losers_domain, wait_clear_losers_data, release_commit_locks, release_locks, wait_clear_domain, wait_clear_data, event_rebuild])
  intro haf hnc hna hnw
  split_ifs with hcf
  · -- abort branch
    have kX_A : th.eventKind (th.abortEvent t AbortReason.commitSSI) = eabort := (h_abort_fields t AbortReason.commitSSI).1
    have tX_A := (h_abort_fields t AbortReason.commitSSI).2.1
    have n_A_ebegin : eabort ≠ ebegin := by grind
    have n_A_ecommit : eabort ≠ ecommit := by grind
    have n_A_eread : eabort ≠ eread := by grind
    have n_A_ewrite : eabort ≠ ewrite := by grind
    have eRK_A : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_A] at h1; exact absurd h1 n_A_eread)
    have fAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.aborted st.history u = false := fun u =>
      cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tAb_A : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tC_A : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have fC_A : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = false → th.containsEvent st.history e = false := fun e =>
      cs_contains_append_false th.containsEvent h_contains_event _ _ e
    have tAF_A : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eW_A : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_A (Ne.symm n_A_ewrite)))
    have eC_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eCIc_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eB_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eCIb_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eAbO_A : ∀ u, th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
    have nAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u := by
      intro u hu htu
      have : th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
        ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_A, htu⟩
      rw [hu] at this; exact absurd this (by simp)
    intro r w j hne har haw hrk hwk hc1 hc2
    have hxt := nAb_A w haw
    rw [tX_A] at hxt
    simp only [eRK_A, eW_A, eC_A, eCIc_A, eCIb_A] at hrk hwk hc1 hc2
    exact ⟨hxt, h_CsF1_in r w j hne (fAb_A r har) (fAb_A w haw) hrk hwk hc1 hc2⟩
  · -- commit branch
    have hL : ∀ b, b ∈ th.abortLosers st.locks st.waits t ↔ th.hasWait st.waits b = true ∧ th.locksHold st.locks t (th.waitKey st.waits b) = true :=
      fun b => h_abort_losers _ _ _ _
    have htL : t ∉ th.abortLosers st.locks st.waits t := by
      intro h; have := ((hL t).1 h).1; rw [hnw] at this; exact absurd this (by simp)
    have hAS : ∀ e, e ∈ th.abortSeq (th.abortLosers st.locks st.waits t) ↔ ∃ b ∈ th.abortLosers st.locks st.waits t, e = th.abortEvent b AbortReason.firstCommitterWins :=
      cs_abortSeq_mem th.abortSeq (fun b => th.abortEvent b AbortReason.firstCommitterWins) th.containsEvent
        h_contains_event h_abort_seq_members h_abort_seq_entries _
    have hASn : (th.abortSeq (th.abortLosers st.locks st.waits t)).Nodup := cs_abortSeq_nodup th.abortSeq h_abort_seq_nodup _
    have hsK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), (th.eventKind x = ecommit ∧ th.eventTxn x = t) ∨ (th.eventKind x = eabort ∧ th.eventTxn x ∈ th.abortLosers st.locks st.waits t) := by
      intro x hx
      rcases List.mem_cons.1 hx with h | h
      · subst h; exact Or.inl (h_commit_fields t)
      · obtain ⟨b, hb, hbe⟩ := (hAS x).1 h
        subst hbe
        exact Or.inr ⟨(h_abort_fields b _).1, by rw [(h_abort_fields b _).2.1]; exact hb⟩
    have dca : ecommit ≠ eabort := by grind
    have dcr : ecommit ≠ eread := by grind
    have dar : eabort ≠ eread := by grind
    have dcw : ecommit ≠ ewrite := by grind
    have daw : eabort ≠ ewrite := by grind
    have dcb : ecommit ≠ ebegin := by grind
    have dab : eabort ≠ ebegin := by grind
    have notK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), ∀ K, ecommit ≠ K → eabort ≠ K → th.eventKind x ≠ K := by
      intro x hx K h1 h2 hk
      rcases hsK x hx with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact h1 (h3.symm.trans hk)
      · exact h2 (h3.symm.trans hk)
    have eRK_C : ∀ u j, th.readKeys (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (fun x hx h1 => absurd h1 (notK x hx eread dcr dar))
    have eW_C : ∀ u j, th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (fun hm => notK _ hm ewrite dcw daw (h_write_fields u j).1)
    have eCIb_C : ∀ u, th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (fun hm => notK _ hm ebegin dcb dab (h_begin_fields u).1)
    have hcs : ∀ u, u ≠ t → th.commitEvent u ∉ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) := by
      intro u hu hm
      rcases hsK _ hm with ⟨-, h2⟩ | ⟨h1, -⟩
      · rw [(h_commit_fields u).2] at h2; exact hu h2
      · rw [(h_commit_fields u).1] at h1; exact dca h1
    have eC_C : ∀ u, u ≠ t → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) :=
      fun u hu => cs_contains_append_eq th.containsEvent h_contains_event _ _ _ (hcs u hu)
    have eCIc_C : ∀ u, u ≠ t → th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) :=
      fun u hu => cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _ (hcs u hu)
    have tC_C : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have tAF_C : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eAb_C : ∀ u, u ∉ th.abortLosers st.locks st.waits t → th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx h1 h2
            rcases hsK x hx with ⟨h3, -⟩ | ⟨-, h4⟩
            · rw [h3] at h1; exact dca h1
            · rw [h2] at h4; exact hu h4)
    have nAbL : ∀ u, th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = false → u ∉ th.abortLosers st.locks st.waits t := by
      intro u hu huL
      have : th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true :=
        (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
          ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ ((hAS _).2 ⟨u, huL, rfl⟩)),
            (h_abort_fields u _).1, (h_abort_fields u _).2.1⟩
      rw [hu] at this; exact absurd this (by simp)
    have cT : th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent t) = true :=
      (cs_contains_iff th.containsEvent h_contains_event _ _).2 (List.mem_append_right _ (List.mem_cons_self))
    intro r w j hne har haw hrk hwk hc1 hc2
    have hrL := nAbL r har
    have hwL := nAbL w haw
    rw [eAb_C r hrL] at har; rw [eAb_C w hwL] at haw
    rw [eRK_C] at hrk; rw [eW_C] at hwk
    refine ⟨hwL, h_CsF1_in r w j hne har haw hrk hwk ?_ ?_⟩
    · intro hcr
      have hrt : r ≠ t := fun h => by rw [h, hnc] at hcr; exact absurd hcr (by simp)
      have := hc1 (tC_C _ hcr)
      rwa [eCIb_C, eCIc_C r hrt] at this
    · intro hcw
      have hwt : w ≠ t := fun h => by rw [h, hnc] at hcw; exact absurd hcw (by simp)
      have := hc2 (tC_C _ hcw)
      rwa [eCIb_C, eCIc_C w hwt] at this

@[veil]
theorem Commit_CsF2 (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Commit.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsF2 ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsF2] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, abort_seq_members, abort_seq_entries, abort_seq_nodup, abort_losers, wait_clear_losers_domain, wait_clear_losers_data, release_commit_locks, release_locks, wait_clear_domain, wait_clear_data, event_rebuild])
  intro haf hnc hna hnw
  split_ifs with hcf
  · -- abort branch
    have kX_A : th.eventKind (th.abortEvent t AbortReason.commitSSI) = eabort := (h_abort_fields t AbortReason.commitSSI).1
    have tX_A := (h_abort_fields t AbortReason.commitSSI).2.1
    have n_A_ebegin : eabort ≠ ebegin := by grind
    have n_A_ecommit : eabort ≠ ecommit := by grind
    have n_A_eread : eabort ≠ eread := by grind
    have n_A_ewrite : eabort ≠ ewrite := by grind
    have eRK_A : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_A] at h1; exact absurd h1 n_A_eread)
    have fAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.aborted st.history u = false := fun u =>
      cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tAb_A : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tC_A : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have fC_A : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = false → th.containsEvent st.history e = false := fun e =>
      cs_contains_append_false th.containsEvent h_contains_event _ _ e
    have tAF_A : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eW_A : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_A (Ne.symm n_A_ewrite)))
    have eC_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eCIc_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eB_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eCIb_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eAbO_A : ∀ u, th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
    have nAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u := by
      intro u hu htu
      have : th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
        ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_A, htu⟩
      rw [hu] at this; exact absurd this (by simp)
    intro x hcx hxt hin _
    rw [eC_A] at hcx
    exact h_CsF2 x hcx hin
  · -- commit branch
    have hL : ∀ b, b ∈ th.abortLosers st.locks st.waits t ↔ th.hasWait st.waits b = true ∧ th.locksHold st.locks t (th.waitKey st.waits b) = true :=
      fun b => h_abort_losers _ _ _ _
    have htL : t ∉ th.abortLosers st.locks st.waits t := by
      intro h; have := ((hL t).1 h).1; rw [hnw] at this; exact absurd this (by simp)
    have hAS : ∀ e, e ∈ th.abortSeq (th.abortLosers st.locks st.waits t) ↔ ∃ b ∈ th.abortLosers st.locks st.waits t, e = th.abortEvent b AbortReason.firstCommitterWins :=
      cs_abortSeq_mem th.abortSeq (fun b => th.abortEvent b AbortReason.firstCommitterWins) th.containsEvent
        h_contains_event h_abort_seq_members h_abort_seq_entries _
    have hASn : (th.abortSeq (th.abortLosers st.locks st.waits t)).Nodup := cs_abortSeq_nodup th.abortSeq h_abort_seq_nodup _
    have hsK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), (th.eventKind x = ecommit ∧ th.eventTxn x = t) ∨ (th.eventKind x = eabort ∧ th.eventTxn x ∈ th.abortLosers st.locks st.waits t) := by
      intro x hx
      rcases List.mem_cons.1 hx with h | h
      · subst h; exact Or.inl (h_commit_fields t)
      · obtain ⟨b, hb, hbe⟩ := (hAS x).1 h
        subst hbe
        exact Or.inr ⟨(h_abort_fields b _).1, by rw [(h_abort_fields b _).2.1]; exact hb⟩
    have dca : ecommit ≠ eabort := by grind
    have dcr : ecommit ≠ eread := by grind
    have dar : eabort ≠ eread := by grind
    have dcw : ecommit ≠ ewrite := by grind
    have daw : eabort ≠ ewrite := by grind
    have dcb : ecommit ≠ ebegin := by grind
    have dab : eabort ≠ ebegin := by grind
    have notK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), ∀ K, ecommit ≠ K → eabort ≠ K → th.eventKind x ≠ K := by
      intro x hx K h1 h2 hk
      rcases hsK x hx with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact h1 (h3.symm.trans hk)
      · exact h2 (h3.symm.trans hk)
    have eRK_C : ∀ u j, th.readKeys (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (fun x hx h1 => absurd h1 (notK x hx eread dcr dar))
    have eW_C : ∀ u j, th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (fun hm => notK _ hm ewrite dcw daw (h_write_fields u j).1)
    have eCIb_C : ∀ u, th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (fun hm => notK _ hm ebegin dcb dab (h_begin_fields u).1)
    have hcs : ∀ u, u ≠ t → th.commitEvent u ∉ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) := by
      intro u hu hm
      rcases hsK _ hm with ⟨-, h2⟩ | ⟨h1, -⟩
      · rw [(h_commit_fields u).2] at h2; exact hu h2
      · rw [(h_commit_fields u).1] at h1; exact dca h1
    have eC_C : ∀ u, u ≠ t → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) :=
      fun u hu => cs_contains_append_eq th.containsEvent h_contains_event _ _ _ (hcs u hu)
    have eCIc_C : ∀ u, u ≠ t → th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) :=
      fun u hu => cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _ (hcs u hu)
    have tC_C : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have tAF_C : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eAb_C : ∀ u, u ∉ th.abortLosers st.locks st.waits t → th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx h1 h2
            rcases hsK x hx with ⟨h3, -⟩ | ⟨-, h4⟩
            · rw [h3] at h1; exact dca h1
            · rw [h2] at h4; exact hu h4)
    have nAbL : ∀ u, th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = false → u ∉ th.abortLosers st.locks st.waits t := by
      intro u hu huL
      have : th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true :=
        (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
          ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ ((hAS _).2 ⟨u, huL, rfl⟩)),
            (h_abort_fields u _).1, (h_abort_fields u _).2.1⟩
      rw [hu] at this; exact absurd this (by simp)
    have cT : th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent t) = true :=
      (cs_contains_iff th.containsEvent h_contains_event _ _).2 (List.mem_append_right _ (List.mem_cons_self))
    intro x hcx hxL hin _
    by_cases hxt : x = t
    · rw [hxt] at hin ⊢
      cases hout : st.outConflict t
      · rfl
      · exact absurd ⟨hin, hout⟩ hcf
    · rw [eC_C x hxt] at hcx
      exact h_CsF2 x hcx hin

@[veil]
theorem Commit_CsTermLast (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Commit.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsTermLast ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsTermLast, CsLW] (assumptions := [contains_event, aborted_exact, read_keys, active_or_finalized, choose_index, choose_index_ext, begin_fields, commit_fields, abort_fields, read_fields, write_fields, abort_seq_members, abort_seq_entries, abort_seq_nodup, abort_losers, wait_clear_losers_domain, wait_clear_losers_data, release_commit_locks, release_locks, wait_clear_domain, wait_clear_data, event_rebuild])
  intro haf hnc hna hnw
  split_ifs with hcf
  · -- abort branch
    have hntA : ∀ u, th.containsEvent st.history (th.commitEvent u) = false → th.aborted st.history u = false →
        ∀ f ∈ st.history, (th.eventKind f = ecommit ∨ th.eventKind f = eabort) → th.eventTxn f ≠ u := by
      intro u hc ha f hf hk hft
      rcases hk with hk | hk
      · have hfe := (h_event_rebuild f).2.1 hk
        rw [hft] at hfe
        have : th.containsEvent st.history (th.commitEvent u) = true :=
          (cs_contains_iff th.containsEvent h_contains_event _ _).2 (by rw [← hfe]; exact hf)
        rw [hc] at this; exact absurd this (by simp)
      · have : th.aborted st.history u = true :=
          (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2 ⟨f, hf, hk, hft⟩
        rw [ha] at this; exact absurd this (by simp)
    have kX_A : th.eventKind (th.abortEvent t AbortReason.commitSSI) = eabort := (h_abort_fields t AbortReason.commitSSI).1
    have tX_A := (h_abort_fields t AbortReason.commitSSI).2.1
    have n_A_ebegin : eabort ≠ ebegin := by grind
    have n_A_ecommit : eabort ≠ ecommit := by grind
    have n_A_eread : eabort ≠ eread := by grind
    have n_A_ewrite : eabort ≠ ewrite := by grind
    have eRK_A : ∀ u j, th.readKeys (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (by intro x hx h1; simp only [List.mem_singleton] at hx; subst hx; rw [kX_A] at h1; exact absurd h1 n_A_eread)
    have fAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.aborted st.history u = false := fun u =>
      cs_aborted_append_false th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tAb_A : ∀ u, th.aborted st.history u = true → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aborted_append_true th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
    have tC_A : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have fC_A : ∀ e, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) e = false → th.containsEvent st.history e = false := fun e =>
      cs_contains_append_false th.containsEvent h_contains_event _ _ e
    have tAF_A : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eW_A : ∀ u j, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_write_fields u j).1 kX_A (Ne.symm n_A_ewrite)))
    have eC_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eCIc_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_commit_fields u).1 kX_A (Ne.symm n_A_ecommit)))
    have eB_A : ∀ u, th.containsEvent (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.containsEvent st.history (th.beginEvent u) := fun u =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eCIb_A : ∀ u, th.chooseIndex (st.history ++ [th.abortEvent t AbortReason.commitSSI]) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (cs_not_mem_single _ _ (cs_ne_of_kind th.eventKind _ _ _ _ (h_begin_fields u).1 kX_A (Ne.symm n_A_ebegin)))
    have eAbO_A : ∀ u, th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u → th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx _; simp only [List.mem_singleton] at hx; subst hx; exact hu)
    have nAb_A : ∀ u, th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = false → th.eventTxn (th.abortEvent t AbortReason.commitSSI) ≠ u := by
      intro u hu htu
      have : th.aborted (st.history ++ [th.abortEvent t AbortReason.commitSSI]) u = true := (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
        ⟨_, List.mem_append_right _ (List.mem_singleton_self _), kX_A, htu⟩
      rw [hu] at this; exact absurd this (by simp)
    exact cs_tl_append_single (fun e => th.eventKind e = ecommit ∨ th.eventKind e = eabort) th.eventTxn st.history _ h_CsTermLast (fun f hf hT => by rw [(h_abort_fields t _).2.1]; exact hntA t hnc hna f hf hT)
  · -- commit branch
    have hntA : ∀ u, th.containsEvent st.history (th.commitEvent u) = false → th.aborted st.history u = false →
        ∀ f ∈ st.history, (th.eventKind f = ecommit ∨ th.eventKind f = eabort) → th.eventTxn f ≠ u := by
      intro u hc ha f hf hk hft
      rcases hk with hk | hk
      · have hfe := (h_event_rebuild f).2.1 hk
        rw [hft] at hfe
        have : th.containsEvent st.history (th.commitEvent u) = true :=
          (cs_contains_iff th.containsEvent h_contains_event _ _).2 (by rw [← hfe]; exact hf)
        rw [hc] at this; exact absurd this (by simp)
      · have : th.aborted st.history u = true :=
          (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2 ⟨f, hf, hk, hft⟩
        rw [ha] at this; exact absurd this (by simp)
    have hL : ∀ b, b ∈ th.abortLosers st.locks st.waits t ↔ th.hasWait st.waits b = true ∧ th.locksHold st.locks t (th.waitKey st.waits b) = true :=
      fun b => h_abort_losers _ _ _ _
    have htL : t ∉ th.abortLosers st.locks st.waits t := by
      intro h; have := ((hL t).1 h).1; rw [hnw] at this; exact absurd this (by simp)
    have hAS : ∀ e, e ∈ th.abortSeq (th.abortLosers st.locks st.waits t) ↔ ∃ b ∈ th.abortLosers st.locks st.waits t, e = th.abortEvent b AbortReason.firstCommitterWins :=
      cs_abortSeq_mem th.abortSeq (fun b => th.abortEvent b AbortReason.firstCommitterWins) th.containsEvent
        h_contains_event h_abort_seq_members h_abort_seq_entries _
    have hASn : (th.abortSeq (th.abortLosers st.locks st.waits t)).Nodup := cs_abortSeq_nodup th.abortSeq h_abort_seq_nodup _
    have hsK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), (th.eventKind x = ecommit ∧ th.eventTxn x = t) ∨ (th.eventKind x = eabort ∧ th.eventTxn x ∈ th.abortLosers st.locks st.waits t) := by
      intro x hx
      rcases List.mem_cons.1 hx with h | h
      · subst h; exact Or.inl (h_commit_fields t)
      · obtain ⟨b, hb, hbe⟩ := (hAS x).1 h
        subst hbe
        exact Or.inr ⟨(h_abort_fields b _).1, by rw [(h_abort_fields b _).2.1]; exact hb⟩
    have dca : ecommit ≠ eabort := by grind
    have dcr : ecommit ≠ eread := by grind
    have dar : eabort ≠ eread := by grind
    have dcw : ecommit ≠ ewrite := by grind
    have daw : eabort ≠ ewrite := by grind
    have dcb : ecommit ≠ ebegin := by grind
    have dab : eabort ≠ ebegin := by grind
    have notK : ∀ x ∈ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)), ∀ K, ecommit ≠ K → eabort ≠ K → th.eventKind x ≠ K := by
      intro x hx K h1 h2 hk
      rcases hsK x hx with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact h1 (h3.symm.trans hk)
      · exact h2 (h3.symm.trans hk)
    have eRK_C : ∀ u j, th.readKeys (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u j = th.readKeys st.history u j := fun u j =>
      cs_readKeys_append_eq th.readKeys th.eventKind eread th.eventTxn th.eventKey h_read_keys _ _ u j
        (fun x hx h1 => absurd h1 (notK x hx eread dcr dar))
    have eW_C : ∀ u j, th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.writeEvent u j) = th.containsEvent st.history (th.writeEvent u j) := fun u j =>
      cs_contains_append_eq th.containsEvent h_contains_event _ _ _
        (fun hm => notK _ hm ewrite dcw daw (h_write_fields u j).1)
    have eCIb_C : ∀ u, th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.beginEvent u) = th.chooseIndex st.history (th.beginEvent u) := fun u =>
      cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _
        (fun hm => notK _ hm ebegin dcb dab (h_begin_fields u).1)
    have hcs : ∀ u, u ≠ t → th.commitEvent u ∉ (th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) := by
      intro u hu hm
      rcases hsK _ hm with ⟨-, h2⟩ | ⟨h1, -⟩
      · rw [(h_commit_fields u).2] at h2; exact hu h2
      · rw [(h_commit_fields u).1] at h1; exact dca h1
    have eC_C : ∀ u, u ≠ t → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.containsEvent st.history (th.commitEvent u) :=
      fun u hu => cs_contains_append_eq th.containsEvent h_contains_event _ _ _ (hcs u hu)
    have eCIc_C : ∀ u, u ≠ t → th.chooseIndex (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent u) = th.chooseIndex st.history (th.commitEvent u) :=
      fun u hu => cs_ci_append_of_not_mem th.chooseIndex h_choose_index_ext _ _ _ (hcs u hu)
    have tC_C : ∀ e, th.containsEvent st.history e = true → th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) e = true := fun e =>
      cs_contains_append_true th.containsEvent h_contains_event _ _ e
    have tAF_C : ∀ u, th.activeOrFinalized st.history u = true → th.activeOrFinalized (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true := fun u =>
      cs_aof_append_true th.activeOrFinalized th.eventTxn h_active_or_finalized _ _ u
    have eAb_C : ∀ u, u ∉ th.abortLosers st.locks st.waits t → th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = th.aborted st.history u := fun u hu =>
      cs_aborted_append_eq th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _ u
        (by intro x hx h1 h2
            rcases hsK x hx with ⟨h3, -⟩ | ⟨-, h4⟩
            · rw [h3] at h1; exact dca h1
            · rw [h2] at h4; exact hu h4)
    have nAbL : ∀ u, th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = false → u ∉ th.abortLosers st.locks st.waits t := by
      intro u hu huL
      have : th.aborted (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) u = true :=
        (cs_aborted_iff th.aborted th.eventKind eabort th.eventTxn h_aborted_exact _ _).2
          ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ ((hAS _).2 ⟨u, huL, rfl⟩)),
            (h_abort_fields u _).1, (h_abort_fields u _).2.1⟩
      rw [hu] at this; exact absurd this (by simp)
    have cT : th.containsEvent (st.history ++ th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t)) (th.commitEvent t) = true :=
      (cs_contains_iff th.containsEvent h_contains_event _ _).2 (List.mem_append_right _ (List.mem_cons_self))
    have hmapnd : (((th.commitEvent t :: th.abortSeq (th.abortLosers st.locks st.waits t))).map th.eventTxn).Nodup := by
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · rw [(h_commit_fields t).2]
        intro hm
        obtain ⟨x, hx, hxt⟩ := List.mem_map.1 hm
        obtain ⟨b, hb, hbe⟩ := (hAS x).1 hx
        subst hbe
        rw [(h_abort_fields b _).2.1] at hxt
        exact htL (hxt ▸ hb)
      · apply List.Nodup.map_on _ hASn
        intro x hx y hy hxy
        obtain ⟨b, hb, hbe⟩ := (hAS x).1 hx
        obtain ⟨b', hb', hbe'⟩ := (hAS y).1 hy
        subst hbe; subst hbe'
        rw [(h_abort_fields b _).2.1, (h_abort_fields b' _).2.1] at hxy
        rw [hxy]
    intro i hi1 hi2 j hj1 hj2
    refine cs_tl_append (fun e => th.eventKind e = ecommit ∨ th.eventKind e = eabort) th.eventTxn st.history _ h_CsTermLast
      (cs_tl_of_nodup_map (fun e => th.eventKind e = ecommit ∨ th.eventKind e = eabort) th.eventTxn _ hmapnd) ?_ i hi1 (by simpa using hi2) j hj1 (by simpa using hj2)
    intro e he f hf hT
    rcases hsK e he with ⟨-, h2⟩ | ⟨-, h2⟩
    · rw [h2]; exact hntA t hnc hna f hf hT
    · obtain ⟨-, a2, a3⟩ := h_CsLW _ ((hL _).1 h2).1
      exact hntA _ a2 a3 f hf hT

@[veil]
theorem CahillSerializable_derived (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub th) →
        (@CsInj ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
            (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
            (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
            (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
            (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
            (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn)
            (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq lockMap_inhabited waitMap
            waitMap_dec_eq waitMap_inhabited (List txn) (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
            (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
            HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
            EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@CsBegFirst ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
              (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
              (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
              (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
              (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
              (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn)
              (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq lockMap_inhabited
              waitMap waitMap_dec_eq waitMap_inhabited (List txn)
              (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
              (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn)
              (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited) HistoryFilter HistoryFilter_dec_eq
              HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq EventKind_inhabited EventKind_Enum χ
              χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@CsTermLast ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
                event_inhabited (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
                (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
                (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
                (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
                (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn)
                (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq lockMap_inhabited
                waitMap waitMap_dec_eq waitMap_inhabited (List txn)
                (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
                (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn)
                (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited) HistoryFilter HistoryFilter_dec_eq
                HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq EventKind_inhabited EventKind_Enum
                χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
              (@CsF0 ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
                  (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
                  (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
                  (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
                  (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
                  (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn)
                  (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq lockMap_inhabited
                  waitMap waitMap_dec_eq waitMap_inhabited (List txn)
                  (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
                  (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn)
                  (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited) HistoryFilter HistoryFilter_dec_eq
                  HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq EventKind_inhabited
                  EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                (@CsF1_out ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
                    event_inhabited (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
                    (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
                    (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
                    (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
                    (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn)
                    (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq lockMap_inhabited
                    waitMap waitMap_dec_eq waitMap_inhabited (List txn)
                    (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
                    (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn)
                    (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited) HistoryFilter HistoryFilter_dec_eq
                    HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq EventKind_inhabited
                    EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                  (@CsF1_in ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
                      event_inhabited (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
                      (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
                      (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
                      (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
                      (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn)
                      (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq
                      lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
                      (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
                      (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn)
                      (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited) HistoryFilter HistoryFilter_dec_eq
                      HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq EventKind_inhabited
                      EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                    (@CsF2 ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
                        event_inhabited (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
                        (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
                        (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
                        (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
                        (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn)
                        (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq
                        lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
                        (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
                        (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn)
                        (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited) HistoryFilter HistoryFilter_dec_eq
                        HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq EventKind_inhabited
                        EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                      (@CahillSerializable ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event
                        event_dec_eq event_inhabited (List event)
                        (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
                        (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
                        (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
                        (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
                        (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn)
                        (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq
                        lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
                        (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
                        (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn)
                        (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited) HistoryFilter HistoryFilter_dec_eq
                        HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq EventKind_inhabited
                        EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named (assumptions := [contains_event, choose_index, aborted_exact, history_rank_zero, history_rank_keep, history_rank_skip, history_select_length, history_select_entry, write_fields, commit_fields, begin_fields, serialization_graph_reachability])
  cases hr : th.reachesInSerializationGraph st.history t t
  · rfl
  · exfalso
    have dk1 : ebegin ≠ ecommit := by grind
    have dk2 : ewrite ≠ ecommit := by grind
    have dk4 : ecommit ≠ eabort := by grind
    have df1 : byWrite ≠ byCommit := by grind
    have df3 : byCommittedWrite ≠ byCommit := by grind
    classical
    exact cs_serializable dk1 dk2 dk4 df1 df3 h_contains_event h_choose_index h_aborted_exact
      h_history_rank_zero h_history_rank_keep h_history_rank_skip h_history_select_length h_history_select_entry
      h_write_fields h_commit_fields h_begin_fields st.history st.inConflict st.outConflict
      h_CsInj h_CsBegFirst h_CsTermLast h_CsF0 h_CsF1_out h_CsF1_in h_CsF2 t
      ((h_serialization_graph_reachability _ _ _).1 hr)

@[veil]
theorem StartWriteMayBlock_CsDL (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (HistoryFilter : Type)
    [HistoryFilter_dec_eq : DecidableEq.{1} HistoryFilter] [HistoryFilter_inhabited : Inhabited.{1} HistoryFilter]
    [HistoryFilter_Enum : @HistoryFilter_EnumClass HistoryFilter] (EventKind : Type)
    [EventKind_dec_eq : DecidableEq.{1} EventKind] [EventKind_inhabited : Inhabited.{1} EventKind]
    [EventKind_Enum : @EventKind_EnumClass EventKind] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter
            EventKind __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub :
      IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn) HistoryFilter EventKind)
        ρ]
    [StartWriteMayBlock_dec_0 :
      veil_delta%
        @CahillSSI.StartWriteMayBlock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ (@_root_.CahillSSI.proof_inst.histories event event_inhabited) χ_rep
          txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq event_inhabited
          (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [StartWriteMayBlock_dec_1 :
      veil_delta%
        @CahillSSI.StartWriteMayBlock._veil_dec_type_1 key txn event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep]
    [helperWriteCanAcquireXLock_dec_0 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_0 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum]
    [helperWriteCanAcquireXLock_dec_1 :
      veil_delta%
        @CahillSSI.helperWriteCanAcquireXLock._veil_dec_type_1 txn key event (List event) (Finset txn) lockMap waitMap
          (List txn) HistoryFilter EventKind χ χ_rep txn_dec_eq txn_inhabited key_dec_eq key_inhabited event_dec_eq
          event_inhabited (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap_dec_eq lockMap_inhabited waitMap_dec_eq waitMap_inhabited
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind_dec_eq EventKind_inhabited
          EventKind_Enum] :
    ∀ (t : txn) (k : key),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@StartWriteMayBlock.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
          event_inhabited (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub StartWriteMayBlock_dec_0
          StartWriteMayBlock_dec_1 helperWriteCanAcquireXLock_dec_0 helperWriteCanAcquireXLock_dec_1 t k)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@CsDL ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnSet_inhabited txn) (@_root_.CahillSSI.proof_inst.transactions txn txn_dec_eq)
          lockMap lockMap_dec_eq lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
          (@_root_.CahillSSI.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI.proof_inst.txnPath_inhabited txn) (@_root_.CahillSSI.proof_inst.paths txn txn_inhabited)
          HistoryFilter HistoryFilter_dec_eq HistoryFilter_inhabited HistoryFilter_Enum EventKind EventKind_dec_eq
          EventKind_inhabited EventKind_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [CsDL, CsLX_active, CsLX_write, CsF0, CsLW] (assumptions := [wait_clear_domain, wait_clear_data, grant_lock, release_locks, wait_set_domain, wait_set_here, wait_set_other, wait_graph_reachability, active_owners, choose_txn])
  intro haf hnc hna hnw hnh
  have huniq : ∀ u v j, th.locksHold st.locks u j = true → th.locksHold st.locks v j = true → u = v := by
    intro u v j hu hv
    by_contra hne
    obtain ⟨-, hcu, hau⟩ := h_CsLX_active u j hu
    obtain ⟨-, hcv, hav⟩ := h_CsLX_active v j hv
    rcases h_CsF0 u v j hne hau hav (h_CsLX_write u j hu) (h_CsLX_write v j hv) with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [hcu] at h1; exact absurd h1 (by simp)
    · rw [hcv] at h1; exact absurd h1 (by simp)
  refine ⟨fun hntw => ⟨fun hnl => ⟨fun hno => ?gW1, fun x0 hx0 hh0 hc0 => ⟨fun hnm => ?gW2, fun x1 hx1 hh1 hc1 hci1 => ?gAw⟩⟩, fun o ho => ?gL⟩, fun x2 hx2 hx3 => ?gAf⟩
  case gW1 =>
    exact cs_dl_grant th.hasWait th.waitKey th.locksHold st.waits _ st.locks _ t h_CsDL
      (fun u hu => ((h_wait_clear_domain _ _ _).1 hu).1)
      (fun u hu => h_wait_clear_data _ _ _ ((h_wait_clear_domain _ _ _).1 hu).1 ((h_wait_clear_domain _ _ _).1 hu).2)
      (fun u j hu => by
        rcases (h_grant_lock _ _ _ _ _).1 hu with h1 | h1
        · exact Or.inl h1
        · exact Or.inr h1.1)
      (by cases h : th.hasWait (th.clearWait st.waits t) t
          · rfl
          · exact absurd rfl ((h_wait_clear_domain _ _ _).1 h).2) _
  case gW2 =>
    exact cs_dl_grant th.hasWait th.waitKey th.locksHold st.waits _ st.locks _ t h_CsDL
      (fun u hu => ((h_wait_clear_domain _ _ _).1 hu).1)
      (fun u hu => h_wait_clear_data _ _ _ ((h_wait_clear_domain _ _ _).1 hu).1 ((h_wait_clear_domain _ _ _).1 hu).2)
      (fun u j hu => by
        rcases (h_grant_lock _ _ _ _ _).1 hu with h1 | h1
        · exact Or.inl h1
        · exact Or.inr h1.1)
      (by cases h : th.hasWait (th.clearWait st.waits t) t
          · rfl
          · exact absurd rfl ((h_wait_clear_domain _ _ _).1 h).2) _
  case gAw =>
    exact cs_dl_sub th.hasWait th.waitKey th.locksHold st.waits _ st.locks _ h_CsDL
      (fun u hu => ((h_wait_clear_domain _ _ _).1 hu).1)
      (fun u hu => h_wait_clear_data _ _ _ ((h_wait_clear_domain _ _ _).1 hu).1 ((h_wait_clear_domain _ _ _).1 hu).2)
      (fun u j hu => ((h_release_locks _ _ _ _).1 hu).1) _
  case gAf =>
    exact cs_dl_sub th.hasWait th.waitKey th.locksHold st.waits st.waits st.locks _ h_CsDL
      (fun u hu => hu) (fun u _ => rfl)
      (fun u j hu => ((h_release_locks _ _ _ _).1 hu).1) _
  case gL =>
    by_cases hcyc : th.reachesInWaitGraph st.history st.locks st.waits t k t t = true
    · rw [if_pos hcyc]
      intro toAbort hr1 hr2
      by_cases hta : toAbort = t
      · rw [if_pos hta]
        exact cs_dl_sub th.hasWait th.waitKey th.locksHold st.waits st.waits st.locks _ h_CsDL
          (fun u hu => hu) (fun u _ => rfl)
          (fun u j hu => ((h_release_locks _ _ _ _).1 hu).1) _
      · rw [if_neg hta]
        exact cs_dl_abort_other (th.locksHold st.locks) (th.locksHold (th.releaseLocks st.locks toAbort))
          (th.hasWait st.waits) (th.hasWait (th.clearWait (th.setWait st.waits t k) toAbort))
          (th.waitKey st.waits) (th.waitKey (th.clearWait (th.setWait st.waits t k) toAbort))
          (fun x => th.activeOrFinalized st.history x = true ∧ th.containsEvent st.history (th.commitEvent x) = false ∧ th.aborted st.history x = false)
          (th.activeOwners st.history st.locks) th.chooseTxn t toAbort k
          ((h_wait_graph_reachability _ _ _ _ _ _ _).1 hr1) h_CsDL huniq
          (fun j u => h_active_owners _ _ _ _)
          (fun a h => ⟨(h_wait_set_domain _ _ _ _).1 ((h_wait_clear_domain _ _ _).1 h).1, ((h_wait_clear_domain _ _ _).1 h).2⟩)
          (by rw [h_wait_clear_data _ _ _ ((h_wait_set_domain _ _ _ _).2 (Or.inl rfl)) (fun h => hta h.symm), h_wait_set_here])
          (fun a h1 h2 h3 => by rw [h_wait_clear_data _ _ _ ((h_wait_set_domain _ _ _ _).2 (Or.inr h3)) h2, h_wait_set_other _ _ _ _ h1 h3])
          (fun u j h => ((h_release_locks _ _ _ _).1 h).1) _
    · rw [if_neg hcyc]
      exact cs_dl_wait (th.locksHold st.locks) (th.hasWait st.waits) (th.waitKey st.waits)
        (th.hasWait (th.setWait st.waits t k)) (th.waitKey (th.setWait st.waits t k))
        (fun x => th.activeOrFinalized st.history x = true ∧ th.containsEvent st.history (th.commitEvent x) = false ∧ th.aborted st.history x = false)
        (th.activeOwners st.history st.locks) th.chooseTxn (th.reachesInWaitGraph st.history st.locks st.waits t k) t k
        (fun a b => h_wait_graph_reachability _ _ _ _ _ a b) h_CsDL huniq h_CsLX_active h_CsLW
        (fun j u => h_active_owners _ _ _ _) h_choose_txn ⟨haf, hnc, hna⟩
        (fun a h => (h_wait_set_domain _ _ _ _).1 h) (h_wait_set_here _ _ _)
        (fun a h1 h2 => h_wait_set_other _ _ _ _ h1 h2)
        (by simpa using hcyc) _
end InVeilProofs

#shrink_vc_premises "results/ablation/given-invariant/proofs/cahills-serializable-snapshot-isolation-given/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end CahillSSI
