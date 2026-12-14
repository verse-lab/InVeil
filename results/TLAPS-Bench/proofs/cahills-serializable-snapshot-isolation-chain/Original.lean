import Mathlib.Data.FinEnum
import VeilRefinement.AssumptionWitness
import VeilRefinement.TLA.FinSetOfTSet
import VeilRefinement.Frontend
import VeilRefinement.TLA.Sequences
import VeilRefinement.TLA.FinSet

/-! Faithful finite-function/integer port of TLAPS-Bench CahillSSI,
commit 3c2c23c1e53b08f3c33192853d173d58caf2f5e5,
benchmark/proof-from-scratch-module/CahillSSI/CahillSerializability/CahillSSIModel.tla.
Sequences are extensional values with domain 1..Len; arithmetic uses Int.
CHOOSE is fixed by theory functions, including AbortOpSeq; no action enumerates
a runtime container. See PORTING_NOTES.md for closure/choice scope and validation. -/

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

veil module CahillSSI_v0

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

#gen_spec

#register_module

end CahillSSI_v0
