import results.«TLAPS-Bench».proofs.«cahills-serializable-snapshot-isolation-chain».Original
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

veil module CahillSSI_v5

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

individual locks : lockMap
individual waits : waitMap
relation inConflict : txn → Bool
relation outConflict : txn → Bool
relation holdingSIREADlocks : txn → key → Bool
-- Ghost record of the history: a clock and each event's time (0: absent).
individual clk : Int
function bt : txn → Int
function ct : txn → Int
relation abd : txn → Bool
relation rd : txn → key → Bool
function wt : txn → key → Int

#gen_state
prove_on_instantiation { historySeq := List event, txnSet := Finset txn, txnPath := List txn }

assumption [seq_length_nonneg] ∀ (s : historySeq), 0 ≤ TSeq.len s

assumption [abort_losers] ∀ (l : lockMap) (w : waitMap) (t b : txn),
  FinSet.mem b (abortLosers l w t) ↔ hasWait w b ∧ locksHold l t (waitKey w b)

assumption [locks_empty] ∀ (t : txn) (k : key), ¬ locksHold locksEmpty t k
assumption [grant_lock] ∀ (l : lockMap) (t u : txn) (k j : key),
  locksHold (grantLock l t k) u j ↔ locksHold l u j ∨ (u = t ∧ j = k)
assumption [release_locks] ∀ (l : lockMap) (t u : txn) (k : key),
  locksHold (releaseLocks l t) u k ↔ locksHold l u k ∧ u ≠ t
assumption [release_commit_locks] ∀ (l : lockMap) (t u : txn) (k : key) (s : txnSet),
  locksHold (releaseCommitLocks l t s) u k ↔ locksHold l u k ∧ u ≠ t ∧ ¬ FinSet.mem u s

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

-- The history-based guards, read from the ghost record of the history.
ghost relation gActive (t : txn) := bt t ≠ 0 ∧ ct t = 0 ∧ ¬ abd t

ghost relation gCanOp (t : txn) := gActive t ∧ ¬ hasWait waits t

-- `o` holds a SIREAD lock on `k` and did not commit before `t` began.
ghost relation gConcurrentOwner (t : txn) (k : key) (o : txn) :=
  o ≠ t ∧ holdingSIREADlocks o k ∧ (ct o = 0 ∨ bt t < ct o)

-- The version `t` reads of `k`: its own write, or a write committed before `t` began.
ghost relation gVersion (t : txn) (k : key) (v : txn) :=
  (holdingXLocks t k ∧ v = t) ∨ (¬ holdingXLocks t k ∧ wt v k ≠ 0 ∧ ct v ≠ 0 ∧ ct v < bt t)

-- `x` wrote `k` after `ver` did.
ghost relation gNewer (k : key) (ver x : txn) := wt x k ≠ 0 ∧ wt ver k < wt x k

-- The multi-version serialization graph, over the ghost record.
ghost relation gEdge (t1 t2 : txn) :=
  ct t1 ≠ 0 ∧ ct t2 ≠ 0 ∧ t1 ≠ t2 ∧
    ∃ x : key,
      (wt t1 x ≠ 0 ∧ wt t2 x ≠ 0 ∧ wt t1 x < wt t2 x) ∨
      (wt t1 x ≠ 0 ∧ rd t2 x ∧ ct t1 < bt t2) ∨
      (rd t1 x ∧ wt t2 x ≠ 0 ∧ bt t1 < ct t2)

attribute [local smtSimp] hasPath id_eq instIsSubReaderOfRefl.readFrom_id
attribute [ghostRelSimp] holdingXLocks gActive gCanOp gConcurrentOwner gVersion gNewer gEdge

after_init {
  locks := locksEmpty
  waits := waitsEmpty
  inConflict T := false
  outConflict T := false
  holdingSIREADlocks T K := false
  clk := 0
  bt T := 0
  ct T := 0
  abd T := false
  rd T K := false
  wt T K := 0
}

-- `internalAbort(txn, reason)`
procedure internalAbort (t : txn) (r : AbortReason) {
  locks := releaseLocks locks t
  waits := clearWait waits t
  inConflict t := false
  outConflict t := false
  holdingSIREADlocks t K := false
  abd t := true
  clk := clk + 1
}

-- `snapshotIsolationWriteAction(txn, key)` (the other variables are set by
-- the callers).
procedure snapshotIsolationWriteAction (t : txn) (k : key) {
  locks := grantLock locks t k
  waits := clearWait waits t
  wt t k := clk + 1
  clk := clk + 1
}

-- `HelperWriteCanAcquireXLock(txn, key)`.
procedure helperWriteCanAcquireXLock (t : txn) (k : key) {
  let hasOwner : Bool :| hasOwner = true ↔ (∃ o : txn, gConcurrentOwner t k o)
  if hasOwner then
    let mustAbort : Bool :| mustAbort = true ↔
      (∃ o : txn, gConcurrentOwner t k o ∧ (ct o ≠ 0 ∨ inConflict o))
    if mustAbort then
      internalAbort t AbortReason.writeSSI
    else
      snapshotIsolationWriteAction t k
      outConflict T := if gConcurrentOwner t k T then true else outConflict T
      inConflict t := true
  else
    snapshotIsolationWriteAction t k
}

-- `HelperWriteConflictsWithXLock(txn, key)`, with deadlock detection abstracted:
-- the cycle test may go either way, and the victim is some active transaction
-- (every node of a wait cycle is active).
procedure helperWriteConflictsWithXLock (t : txn) (k : key) {
  let hasCycle : Bool :| True
  if hasCycle then
    let toAbort :| gActive toAbort
    if toAbort = t then
      locks := releaseLocks locks t
    else
      locks := releaseLocks locks toAbort
      waits := setWait waits t k
      waits := clearWait waits toAbort
    inConflict toAbort := false
    outConflict toAbort := false
    holdingSIREADlocks toAbort K := false
    abd toAbort := true
    clk := clk + 1
  else
    waits := setWait waits t k
}

-- `Begin(txn)`
action Begin (t : txn) {
  require bt t = 0
  bt t := clk + 1
  clk := clk + 1
}

-- `Commit(txn)`: AbortOpSeq has a fixed recursive CHOOSE interpretation.
action Commit (t : txn) {
  require gCanOp t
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
    ct t := clk + 1
    abd T := if FinSet.mem T losers then true else abd T
    clk := clk + 1 + TSeq.len aborts
}

-- `ChooseToAbort(txn)`
action ChooseToAbort (t : txn) {
  require gCanOp t
  internalAbort t AbortReason.voluntary
}

-- `Read(txn, key)`. `readVerSet` has at most one element; `ver` is
-- `CHOOSE ver \in readVerSet : TRUE`.
action Read (t : txn) (k : key) {
  require gCanOp t
  require ¬ rd t k
  let ver : txn :| gVersion t k ver
  let mustAbort : Bool :| mustAbort = true ↔
    (∃ x : txn, gNewer k ver x ∧ ct x ≠ 0 ∧ outConflict x)
  if mustAbort then
    internalAbort t AbortReason.readSSI
  else
    holdingSIREADlocks t k := true
    inConflict T := if gNewer k ver T ∨ (T ≠ t ∧ holdingXLocks T k) then true else inConflict T
    let conflictsOut : Bool :| conflictsOut = true ↔
      ((∃ x : txn, gNewer k ver x) ∨ (∃ o : txn, o ≠ t ∧ holdingXLocks o k))
    if conflictsOut then
      outConflict t := true
    rd t k := true
    clk := clk + 1
}

-- `StartWriteMayBlock(txn, key)`
action StartWriteMayBlock (t : txn) (k : key) {
  require gCanOp t
  require ¬ holdingXLocks t k
  let terminatedWriter : Bool :| terminatedWriter = true ↔
    (∃ w : txn, wt w k ≠ 0 ∧ ct w ≠ 0 ∧ bt t < ct w)
  if terminatedWriter then
    locks := releaseLocks locks t
    inConflict t := false
    outConflict t := false
    holdingSIREADlocks t K := false
    abd t := true
    clk := clk + 1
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

termination false

-- `CahillSerializableCorrect == Spec => []CahillSerializable(history)`
safety [CahillSerializable]
  ∀ t : txn, ¬ hasPath (π := txnPath) (fun x y => gEdge x y) t t

-- lemma module CycleLemma
section
theorem cycle_exists_min_aux {α π : Type} [TLA.TSeq α π] (c : α → Int) (p : π) :
    ∀ d : Nat, ∀ lo : Int, ∃ m : Int, lo ≤ m ∧ m ≤ lo + d ∧
      ∀ j : Int, lo ≤ j → j ≤ lo + d → c (TLA.TSeq.nth p m) ≤ c (TLA.TSeq.nth p j) := by
  intro d
  induction d with
  | zero =>
    intro lo
    refine ⟨lo, by omega, by omega, ?_⟩
    intro j h1 h2
    have : j = lo := by omega
    subst this
    exact Int.le_refl _
  | succ d ih =>
    intro lo
    obtain ⟨m', h1, h2, h3⟩ := ih (lo + 1)
    by_cases h : c (TLA.TSeq.nth p lo) ≤ c (TLA.TSeq.nth p m')
    · refine ⟨lo, by omega, by omega, ?_⟩
      intro j hj1 hj2
      by_cases hj : j = lo
      · subst hj; exact Int.le_refl _
      · have := h3 j (by omega) (by omega)
        omega
    · refine ⟨m', by omega, by omega, ?_⟩
      intro j hj1 hj2
      by_cases hj : j = lo
      · subst hj; omega
      · exact h3 j (by omega) (by omega)

theorem cycle_min_commit {α π : Type} [TLA.TSeq α π]
    (E R : α → α → Prop) (b c : α → Int)
    (hE : ∀ x y, E x y → x ≠ y ∧ b x < c x ∧ b y < c y ∧ (c x < b y ∨ R x y))
    (hR : ∀ x y, b x < c x → b y < c y → R x y → b x < c y ∧ b y < c x)
    (hinj : ∀ x y, b x < c x → b y < c y → c x = c y → x = y)
    (hDS : ∀ x y z, b x < c x → b y < c y → b z < c z → R x y → R y z → c z < c y → False)
    (p : π) (a : α)
    (hlen : 2 ≤ TLA.TSeq.len p) (h1 : TLA.TSeq.nth p 1 = a)
    (hn : TLA.TSeq.nth p (TLA.TSeq.len p) = a)
    (hstep : ∀ i : Int, 1 ≤ i → i < TLA.TSeq.len p → E (TLA.TSeq.nth p i) (TLA.TSeq.nth p (i + 1))) :
    False := by
  have hpred : ∀ i : Int, 1 ≤ i → i ≤ TLA.TSeq.len p - 1 →
      ∃ j : Int, 1 ≤ j ∧ j ≤ TLA.TSeq.len p - 1 ∧ E (TLA.TSeq.nth p j) (TLA.TSeq.nth p i) := by
    intro i hi1 hi2
    by_cases h : 2 ≤ i
    · refine ⟨i - 1, by omega, by omega, ?_⟩
      have := hstep (i - 1) (by omega) (by omega)
      have e : i - 1 + 1 = i := by omega
      rw [e] at this
      exact this
    · have hi : i = 1 := by omega
      subst hi
      refine ⟨TLA.TSeq.len p - 1, by omega, by omega, ?_⟩
      have := hstep (TLA.TSeq.len p - 1) (by omega) (by omega)
      have e : TLA.TSeq.len p - 1 + 1 = TLA.TSeq.len p := by omega
      rw [e, hn, ← h1] at this
      exact this
  obtain ⟨m, hm1, hm2, hmin⟩ := cycle_exists_min_aux c p (TLA.TSeq.len p - 2).toNat 1
  have hmS : 1 ≤ m ∧ m ≤ TLA.TSeq.len p - 1 := by omega
  have hmin' : ∀ j : Int, 1 ≤ j → j ≤ TLA.TSeq.len p - 1 →
      c (TLA.TSeq.nth p m) ≤ c (TLA.TSeq.nth p j) := by
    intro j hj1 hj2
    exact hmin j hj1 (by omega)
  obtain ⟨j, hj1, hj2, hjE⟩ := hpred m hmS.1 hmS.2
  obtain ⟨k, hk1, hk2, hkE⟩ := hpred j hj1 hj2
  have hyz := hE _ _ hjE
  have hxy := hE _ _ hkE
  obtain ⟨hne, hby, hbz, hyz'⟩ := hyz
  obtain ⟨_, hbx, _, hxy'⟩ := hxy
  have mj := hmin' j hj1 hj2
  have mk := hmin' k hk1 hk2
  have hRyz : R (TLA.TSeq.nth p j) (TLA.TSeq.nth p m) := by
    rcases hyz' with h | h
    · omega
    · exact h
  have hRxy : R (TLA.TSeq.nth p k) (TLA.TSeq.nth p j) := by
    rcases hxy' with h | h
    · have := hR _ _ hby hbz hRyz
      omega
    · exact h
  have hlt : c (TLA.TSeq.nth p m) < c (TLA.TSeq.nth p j) := by
    rcases Int.lt_or_eq_of_le mj with h | h
    · exact h
    · exact absurd (hinj _ _ hbz hby h).symm hne
  exact hDS _ _ _ hbx hby hbz hRxy hRyz hlt

theorem no_cycle_min_commit {α π : Type} [TLA.TSeq α π]
    (E R : α → α → Prop) (b c : α → Int)
    (hE : ∀ x y, E x y → x ≠ y ∧ b x < c x ∧ b y < c y ∧ (c x < b y ∨ R x y))
    (hR : ∀ x y, b x < c x → b y < c y → R x y → b x < c y ∧ b y < c x)
    (hinj : ∀ x y, b x < c x → b y < c y → c x = c y → x = y)
    (hDS : ∀ x y z, b x < c x → b y < c y → b z < c z → R x y → R y z → c z < c y → False)
    (a : α) : ¬ CahillEvents.hasPath (π := π) E a a := by
  rintro ⟨p, hlen, h1, hn, hstep⟩
  exact cycle_min_commit E R b c hE hR hinj hDS p a hlen h1 hn hstep
end

-- lemma module CahillCore
section
theorem cahill_core {txn key π : Type} [TLA.TSeq txn π] (bt ct : txn → Int) (wt : txn → key → Int) (rd : txn → key → Bool) (abd : txn → Bool)
    (h_bt : ∀ T, 0 ≤ bt T)
    (h_ct_after_bt : ∀ T, ¬ ct T = 0 → ¬ bt T = 0 ∧ bt T < ct T)
    (h_ct_inj : ∀ A B, ¬ ct A = 0 → ct A = ct B → A = B)
    (h_ct_ne_bt : ∀ A B, ¬ ct A = 0 → ¬ ct A = bt B)
    (h_commit_not_aborted : ∀ T, ¬ ct T = 0 → abd T = false)
    (h_fcw : ∀ (A B : txn) (K : key), ¬ A = B → ¬ wt A K = 0 → ¬ wt B K = 0 → wt A K < wt B K →
        abd A = false → abd B = false → ¬ ct A = 0 ∧ ct A < bt B)
    (h_no_dangerous : ∀ (T1 T2 T3 : txn) (K1 K2 : key), abd T1 = false → ¬ ct T2 = 0 → ¬ ct T3 = 0 →
        ct T3 < ct T2 → ¬ T1 = T2 → rd T1 K1 = true → ¬ wt T2 K1 = 0 → bt T1 ≤ ct T2 →
        (¬ ct T1 = 0 → bt T2 ≤ ct T1) → ¬ T2 = T3 → rd T2 K2 = true → ¬ wt T3 K2 = 0 → ct T3 < bt T2)
    (t : txn) :
    ¬ CahillEvents.hasPath (π := π)
      (fun x y => ct x ≠ 0 ∧ ct y ≠ 0 ∧ x ≠ y ∧ ∃ k, (wt x k ≠ 0 ∧ wt y k ≠ 0 ∧ wt x k < wt y k) ∨ (wt x k ≠ 0 ∧ rd y k = true ∧ ct x < bt y) ∨ (rd x k = true ∧ wt y k ≠ 0 ∧ bt x < ct y)) t t := by
  refine no_cycle_min_commit (α := txn) (π := π) _
    (fun x y => x ≠ y ∧ (∃ k, rd x k = true ∧ wt y k ≠ 0) ∧ ¬ (ct y < bt x) ∧ ¬ (ct x < bt y)) bt ct ?_ ?_ ?_ ?_ t
  · rintro x y ⟨hcx, hcy, hxy, k, h⟩
    have bx := h_ct_after_bt x hcx
    have by' := h_ct_after_bt y hcy
    refine ⟨hxy, bx.2, by'.2, ?_⟩
    rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · left
      exact (h_fcw x y k hxy a b c (h_commit_not_aborted x hcx) (h_commit_not_aborted y hcy)).2
    · left; exact c
    · by_cases hlt : ct x < bt y
      · left; exact hlt
      · right
        exact ⟨hxy, ⟨k, a, b⟩, by omega, hlt⟩
  · rintro x y bx by' ⟨hxy, _, n1, n2⟩
    have := h_bt x
    have := h_bt y
    have h1 := h_ct_ne_bt x y (by omega)
    have h2 := h_ct_ne_bt y x (by omega)
    omega
  · intro x y bx by' he
    exact h_ct_inj x y (by have := h_bt x; omega) he
  · rintro x y z bx by' bz ⟨hxy, ⟨k1, r1, w1⟩, n1, n2⟩ ⟨hyz, ⟨k2, r2, w2⟩, n3, n4⟩ hlt
    have := h_bt x
    have := h_bt y
    have := h_bt z
    have hh := h_no_dangerous x y z k1 k2 (h_commit_not_aborted x (by omega)) (by omega) (by omega) hlt hxy r1 w1
      (by omega) (fun _ => by omega) hyz r2 w2
    omega
end

-- The build's draft invariant
-- Draft clauses for the head (ghost record: clk, bt, ct, wt, rd, abd; locks, waits, flags).
-- Times are event positions: 0 means "no such event"; every assigned time is clk+1 when made.

-- components: time
invariant [clk_nonneg] (0 : Int) ≤ clk
-- components: time
invariant [bt_range] ∀ T, (0 : Int) ≤ bt T ∧ bt T ≤ clk
-- components: time
invariant [ct_range] ∀ T, (0 : Int) ≤ ct T ∧ ct T ≤ clk
-- components: time
invariant [wt_range] ∀ T K, (0 : Int) ≤ wt T K ∧ wt T K ≤ clk
-- components: time
invariant [ct_after_bt] ∀ T, ct T ≠ 0 → bt T ≠ 0 ∧ bt T < ct T
-- components: time
invariant [wt_after_bt] ∀ T K, wt T K ≠ 0 → bt T ≠ 0 ∧ bt T < wt T K
-- components: time
invariant [wt_before_ct] ∀ T K, wt T K ≠ 0 → ct T ≠ 0 → wt T K < ct T
-- components: time
invariant [rd_began] ∀ T K, rd T K → bt T ≠ 0
-- components: time
invariant [abd_began] ∀ T, abd T → bt T ≠ 0
-- components: time
invariant [commit_not_aborted] ∀ T, ct T ≠ 0 → ¬ abd T
-- Distinct events have distinct times.
-- components: time
invariant [bt_inj] ∀ A B, bt A ≠ 0 → bt A = bt B → A = B
-- components: time
invariant [ct_inj] ∀ A B, ct A ≠ 0 → ct A = ct B → A = B
-- components: time
invariant [wt_inj] ∀ A B K, wt A K ≠ 0 → wt A K = wt B K → A = B
-- components: time
invariant [ct_ne_bt] ∀ A B, ct A ≠ 0 → ct A ≠ bt B
-- components: time
invariant [wt_ne_bt] ∀ A B K, wt A K ≠ 0 → wt A K ≠ bt B
-- components: time
invariant [wt_ne_ct] ∀ A B K, wt A K ≠ 0 → wt A K ≠ ct B

-- Exclusive locks: held by active writers, one holder per key.
-- components: locks
invariant [lock_active] ∀ T K, locksHold locks T K → bt T ≠ 0 ∧ ct T = 0 ∧ ¬ abd T
-- components: locks
invariant [lock_written] ∀ T K, locksHold locks T K → wt T K ≠ 0
-- components: locks
invariant [written_locked] ∀ T K, bt T ≠ 0 → ct T = 0 → ¬ abd T → wt T K ≠ 0 → locksHold locks T K
-- components: locks
invariant [lock_excl] ∀ A B K, locksHold locks A K → locksHold locks B K → A = B

-- Waiting transactions are active; no writer of the awaited key committed after the waiter began.
-- components: waits
invariant [wait_active] ∀ T, hasWait waits T → bt T ≠ 0 ∧ ct T = 0 ∧ ¬ abd T
-- components: waits
invariant [wait_fcw] ∀ T W, hasWait waits T → wt W (waitKey waits T) ≠ 0 → ct W ≠ 0 → ct W < bt T

-- First committer wins: of two non-aborted writers of a key, the earlier committed before the later began.
-- components: fcw
invariant [fcw] ∀ A B K, A ≠ B → wt A K ≠ 0 → wt B K ≠ 0 → wt A K < wt B K → ¬ abd A → ¬ abd B →
  ct A ≠ 0 ∧ ct A < bt B

-- Reads leave SIREAD locks until the reader aborts.
-- components: flags
invariant [siread_of_read] ∀ T K, rd T K → ¬ abd T → holdingSIREADlocks T K

-- A concurrent rw-antidependency A -rw-> B (A read K, B wrote K, neither committed before the
-- other began, neither aborted) has set A's outConflict and B's inConflict.
-- components: flags
invariant [rw_out] ∀ A B K, A ≠ B → rd A K → wt B K ≠ 0 → ¬ abd A → ¬ abd B →
  ¬ (ct B ≠ 0 ∧ ct B < bt A) → ¬ (ct A ≠ 0 ∧ ct A < bt B) → outConflict A
-- components: flags
invariant [rw_in] ∀ A B K, A ≠ B → rd A K → wt B K ≠ 0 → ¬ abd A → ¬ abd B →
  ¬ (ct B ≠ 0 ∧ ct B < bt A) → ¬ (ct A ≠ 0 ∧ ct A < bt B) → inConflict B

-- No dangerous structure: T1 -rw-> T2 -rw-> T3 (concurrent), T2 and T3 committed, T3 first.
-- components: flags
invariant [no_dangerous] ∀ T1 T2 T3 K1 K2, ¬ abd T1 → ct T2 ≠ 0 → ct T3 ≠ 0 → ct T3 < ct T2 →
  T1 ≠ T2 → rd T1 K1 → wt T2 K1 ≠ 0 → ¬ (ct T2 < bt T1) → ¬ (ct T1 ≠ 0 ∧ ct T1 < bt T2) →
  T2 ≠ T3 → rd T2 K2 → wt T3 K2 ≠ 0 → ¬ (ct T3 < bt T2) → False

-- The safety property follows in one state: along a gEdge cycle take the node with the least
-- commit time; its incoming edge and the one before are concurrent rw edges (any other edge
-- kind commits before the successor begins), which no_dangerous excludes.
derive [CahillSerializable] from [bt_range, ct_range, ct_after_bt, commit_not_aborted, ct_inj, ct_ne_bt, fcw, no_dangerous]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem CahillSerializable_derived (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn)) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI_v5.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI_v5.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq lockMap_inhabited waitMap
          waitMap_dec_eq waitMap_inhabited (List txn) (@_root_.CahillSSI_v5.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnPath_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.paths txn txn_inhabited) ρ_sub th) →
        (@bt_range ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
            (List event) (@_root_.CahillSSI_v5.proof_inst.historySeq_dec_eq event event_dec_eq)
            (@_root_.CahillSSI_v5.proof_inst.historySeq_inhabited event)
            (@_root_.CahillSSI_v5.proof_inst.histories event event_inhabited) (Finset txn)
            (@_root_.CahillSSI_v5.proof_inst.txnSet_dec_eq txn txn_dec_eq)
            (@_root_.CahillSSI_v5.proof_inst.txnSet_inhabited txn)
            (@_root_.CahillSSI_v5.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq lockMap_inhabited
            waitMap waitMap_dec_eq waitMap_inhabited (List txn)
            (@_root_.CahillSSI_v5.proof_inst.txnPath_dec_eq txn txn_dec_eq)
            (@_root_.CahillSSI_v5.proof_inst.txnPath_inhabited txn)
            (@_root_.CahillSSI_v5.proof_inst.paths txn txn_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@ct_range ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
              (List event) (@_root_.CahillSSI_v5.proof_inst.historySeq_dec_eq event event_dec_eq)
              (@_root_.CahillSSI_v5.proof_inst.historySeq_inhabited event)
              (@_root_.CahillSSI_v5.proof_inst.histories event event_inhabited) (Finset txn)
              (@_root_.CahillSSI_v5.proof_inst.txnSet_dec_eq txn txn_dec_eq)
              (@_root_.CahillSSI_v5.proof_inst.txnSet_inhabited txn)
              (@_root_.CahillSSI_v5.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq lockMap_inhabited
              waitMap waitMap_dec_eq waitMap_inhabited (List txn)
              (@_root_.CahillSSI_v5.proof_inst.txnPath_dec_eq txn txn_dec_eq)
              (@_root_.CahillSSI_v5.proof_inst.txnPath_inhabited txn)
              (@_root_.CahillSSI_v5.proof_inst.paths txn txn_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@ct_after_bt ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
                event_inhabited (List event) (@_root_.CahillSSI_v5.proof_inst.historySeq_dec_eq event event_dec_eq)
                (@_root_.CahillSSI_v5.proof_inst.historySeq_inhabited event)
                (@_root_.CahillSSI_v5.proof_inst.histories event event_inhabited) (Finset txn)
                (@_root_.CahillSSI_v5.proof_inst.txnSet_dec_eq txn txn_dec_eq)
                (@_root_.CahillSSI_v5.proof_inst.txnSet_inhabited txn)
                (@_root_.CahillSSI_v5.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq lockMap_inhabited
                waitMap waitMap_dec_eq waitMap_inhabited (List txn)
                (@_root_.CahillSSI_v5.proof_inst.txnPath_dec_eq txn txn_dec_eq)
                (@_root_.CahillSSI_v5.proof_inst.txnPath_inhabited txn)
                (@_root_.CahillSSI_v5.proof_inst.paths txn txn_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
              (@commit_not_aborted ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
                  event_inhabited (List event) (@_root_.CahillSSI_v5.proof_inst.historySeq_dec_eq event event_dec_eq)
                  (@_root_.CahillSSI_v5.proof_inst.historySeq_inhabited event)
                  (@_root_.CahillSSI_v5.proof_inst.histories event event_inhabited) (Finset txn)
                  (@_root_.CahillSSI_v5.proof_inst.txnSet_dec_eq txn txn_dec_eq)
                  (@_root_.CahillSSI_v5.proof_inst.txnSet_inhabited txn)
                  (@_root_.CahillSSI_v5.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq lockMap_inhabited
                  waitMap waitMap_dec_eq waitMap_inhabited (List txn)
                  (@_root_.CahillSSI_v5.proof_inst.txnPath_dec_eq txn txn_dec_eq)
                  (@_root_.CahillSSI_v5.proof_inst.txnPath_inhabited txn)
                  (@_root_.CahillSSI_v5.proof_inst.paths txn txn_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                (@ct_inj ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
                    event_inhabited (List event) (@_root_.CahillSSI_v5.proof_inst.historySeq_dec_eq event event_dec_eq)
                    (@_root_.CahillSSI_v5.proof_inst.historySeq_inhabited event)
                    (@_root_.CahillSSI_v5.proof_inst.histories event event_inhabited) (Finset txn)
                    (@_root_.CahillSSI_v5.proof_inst.txnSet_dec_eq txn txn_dec_eq)
                    (@_root_.CahillSSI_v5.proof_inst.txnSet_inhabited txn)
                    (@_root_.CahillSSI_v5.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq
                    lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
                    (@_root_.CahillSSI_v5.proof_inst.txnPath_dec_eq txn txn_dec_eq)
                    (@_root_.CahillSSI_v5.proof_inst.txnPath_inhabited txn)
                    (@_root_.CahillSSI_v5.proof_inst.paths txn txn_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                  (@ct_ne_bt ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
                      event_inhabited (List event)
                      (@_root_.CahillSSI_v5.proof_inst.historySeq_dec_eq event event_dec_eq)
                      (@_root_.CahillSSI_v5.proof_inst.historySeq_inhabited event)
                      (@_root_.CahillSSI_v5.proof_inst.histories event event_inhabited) (Finset txn)
                      (@_root_.CahillSSI_v5.proof_inst.txnSet_dec_eq txn txn_dec_eq)
                      (@_root_.CahillSSI_v5.proof_inst.txnSet_inhabited txn)
                      (@_root_.CahillSSI_v5.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq
                      lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
                      (@_root_.CahillSSI_v5.proof_inst.txnPath_dec_eq txn txn_dec_eq)
                      (@_root_.CahillSSI_v5.proof_inst.txnPath_inhabited txn)
                      (@_root_.CahillSSI_v5.proof_inst.paths txn txn_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub th
                      st) →
                    (@fcw ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
                        event_inhabited (List event)
                        (@_root_.CahillSSI_v5.proof_inst.historySeq_dec_eq event event_dec_eq)
                        (@_root_.CahillSSI_v5.proof_inst.historySeq_inhabited event)
                        (@_root_.CahillSSI_v5.proof_inst.histories event event_inhabited) (Finset txn)
                        (@_root_.CahillSSI_v5.proof_inst.txnSet_dec_eq txn txn_dec_eq)
                        (@_root_.CahillSSI_v5.proof_inst.txnSet_inhabited txn)
                        (@_root_.CahillSSI_v5.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq
                        lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
                        (@_root_.CahillSSI_v5.proof_inst.txnPath_dec_eq txn txn_dec_eq)
                        (@_root_.CahillSSI_v5.proof_inst.txnPath_inhabited txn)
                        (@_root_.CahillSSI_v5.proof_inst.paths txn txn_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub th
                        st) →
                      (@no_dangerous ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq
                          event_inhabited (List event)
                          (@_root_.CahillSSI_v5.proof_inst.historySeq_dec_eq event event_dec_eq)
                          (@_root_.CahillSSI_v5.proof_inst.historySeq_inhabited event)
                          (@_root_.CahillSSI_v5.proof_inst.histories event event_inhabited) (Finset txn)
                          (@_root_.CahillSSI_v5.proof_inst.txnSet_dec_eq txn txn_dec_eq)
                          (@_root_.CahillSSI_v5.proof_inst.txnSet_inhabited txn)
                          (@_root_.CahillSSI_v5.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq
                          lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
                          (@_root_.CahillSSI_v5.proof_inst.txnPath_dec_eq txn txn_dec_eq)
                          (@_root_.CahillSSI_v5.proof_inst.txnPath_inhabited txn)
                          (@_root_.CahillSSI_v5.proof_inst.paths txn txn_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub th
                          st) →
                        (@CahillSerializable ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event
                          event_dec_eq event_inhabited (List event)
                          (@_root_.CahillSSI_v5.proof_inst.historySeq_dec_eq event event_dec_eq)
                          (@_root_.CahillSSI_v5.proof_inst.historySeq_inhabited event)
                          (@_root_.CahillSSI_v5.proof_inst.histories event event_inhabited) (Finset txn)
                          (@_root_.CahillSSI_v5.proof_inst.txnSet_dec_eq txn txn_dec_eq)
                          (@_root_.CahillSSI_v5.proof_inst.txnSet_inhabited txn)
                          (@_root_.CahillSSI_v5.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq
                          lockMap_inhabited waitMap waitMap_dec_eq waitMap_inhabited (List txn)
                          (@_root_.CahillSSI_v5.proof_inst.txnPath_dec_eq txn txn_dec_eq)
                          (@_root_.CahillSSI_v5.proof_inst.txnPath_inhabited txn)
                          (@_root_.CahillSSI_v5.proof_inst.paths txn txn_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub th
                          st) := by
  unveil_named
  have hc := cahill_core (π := List txn) _ _ _ _ _ (fun T => (h_bt_range T).1) h_ct_after_bt h_ct_inj h_ct_ne_bt h_commit_not_aborted h_fcw h_no_dangerous t
  clear has h_bt_range h_ct_range h_ct_after_bt h_ct_inj h_ct_ne_bt h_commit_not_aborted h_fcw h_no_dangerous
  intro p h2 h1 hn
  by_contra hne
  apply hc
  unfold CahillEvents.hasPath
  refine ⟨p, h2, h1, hn, fun i hi1 hi2 => ?_⟩
  by_contra hE'
  apply hne
  refine ⟨i, hi1, hi2, ?_⟩
  intro a b c k
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    by_contra hz
    exact hE' ⟨a, b, c, k, Or.inl ⟨x, y, lt_of_not_ge hz⟩⟩
  · intro x y
    by_contra hz
    exact hE' ⟨a, b, c, k, Or.inr (Or.inl ⟨x, y, lt_of_not_ge hz⟩)⟩
  · intro x y
    by_contra hz
    exact hE' ⟨a, b, c, k, Or.inr (Or.inr ⟨x, y, lt_of_not_ge hz⟩)⟩

@[veil]
theorem Begin_bt_inj (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn)) ρ] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Begin.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI_v5.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI_v5.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq lockMap_inhabited waitMap
          waitMap_dec_eq waitMap_inhabited (List txn) (@_root_.CahillSSI_v5.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnPath_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.paths txn txn_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI_v5.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI_v5.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq lockMap_inhabited waitMap
          waitMap_dec_eq waitMap_inhabited (List txn) (@_root_.CahillSSI_v5.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnPath_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.paths txn txn_inhabited) ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI_v5.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI_v5.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq lockMap_inhabited waitMap
          waitMap_dec_eq waitMap_inhabited (List txn) (@_root_.CahillSSI_v5.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnPath_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.paths txn txn_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@bt_inj ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI_v5.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI_v5.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq lockMap_inhabited waitMap
          waitMap_dec_eq waitMap_inhabited (List txn) (@_root_.CahillSSI_v5.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnPath_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.paths txn txn_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [bt_inj, bt_range, clk_nonneg]
  intro ht A B hA hAB
  have hrA := h_bt_range A
  have hrB := h_bt_range B
  split_ifs at hA hAB <;> first | (exfalso; omega) | (subst_vars; rfl) | exact h_bt_inj A B hA hAB

@[veil]
theorem Begin_rw_out (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn)) ρ] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Begin.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI_v5.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI_v5.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq lockMap_inhabited waitMap
          waitMap_dec_eq waitMap_inhabited (List txn) (@_root_.CahillSSI_v5.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnPath_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.paths txn txn_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI_v5.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI_v5.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq lockMap_inhabited waitMap
          waitMap_dec_eq waitMap_inhabited (List txn) (@_root_.CahillSSI_v5.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnPath_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.paths txn txn_inhabited) ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI_v5.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI_v5.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq lockMap_inhabited waitMap
          waitMap_dec_eq waitMap_inhabited (List txn) (@_root_.CahillSSI_v5.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnPath_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.paths txn txn_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rw_out ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI_v5.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI_v5.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq lockMap_inhabited waitMap
          waitMap_dec_eq waitMap_inhabited (List txn) (@_root_.CahillSSI_v5.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnPath_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.paths txn txn_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rw_out, rd_began, wt_after_bt]
  intro ht A B K hAB hr hw ha hb hc1 hc2
  have hA : t ≠ A := by
    intro e; subst e; exact h_rd_began _ _ hr ht
  have hB : t ≠ B := by
    intro e; subst e; exact (h_wt_after_bt _ _ hw).1 ht
  simp only [hA, hB, if_false] at hc1 hc2
  exact h_rw_out A B K hAB hr hw ha hb hc1 hc2

@[veil]
theorem Begin_rw_in (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn)) ρ] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Begin.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI_v5.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI_v5.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq lockMap_inhabited waitMap
          waitMap_dec_eq waitMap_inhabited (List txn) (@_root_.CahillSSI_v5.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnPath_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.paths txn txn_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI_v5.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI_v5.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq lockMap_inhabited waitMap
          waitMap_dec_eq waitMap_inhabited (List txn) (@_root_.CahillSSI_v5.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnPath_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.paths txn txn_inhabited) ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI_v5.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI_v5.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq lockMap_inhabited waitMap
          waitMap_dec_eq waitMap_inhabited (List txn) (@_root_.CahillSSI_v5.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnPath_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.paths txn txn_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@rw_in ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI_v5.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI_v5.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq lockMap_inhabited waitMap
          waitMap_dec_eq waitMap_inhabited (List txn) (@_root_.CahillSSI_v5.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnPath_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.paths txn txn_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [rw_in, rd_began, wt_after_bt]
  intro ht A B K hAB hr hw ha hb hc1 hc2
  have hA : t ≠ A := by
    intro e; subst e; exact h_rd_began _ _ hr ht
  have hB : t ≠ B := by
    intro e; subst e; exact (h_wt_after_bt _ _ hw).1 ht
  simp only [hA, hB, if_false] at hc1 hc2
  exact h_rw_in A B K hAB hr hw ha hb hc1 hc2

@[veil]
theorem Begin_no_dangerous (ρ : Type) (σ : Type) (txn : Type) [txn_dec_eq : DecidableEq.{1} txn]
    [txn_inhabited : Inhabited.{1} txn] (key : Type) [key_dec_eq : DecidableEq.{1} key]
    [key_inhabited : Inhabited.{1} key] (event : Type) [event_dec_eq : DecidableEq.{1} event]
    [event_inhabited : Inhabited.{1} event] (lockMap : Type) [lockMap_dec_eq : DecidableEq.{1} lockMap]
    [lockMap_inhabited : Inhabited.{1} lockMap] (waitMap : Type) [waitMap_dec_eq : DecidableEq.{1} waitMap]
    [waitMap_inhabited : Inhabited.{1} waitMap] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) __veil_f)
          (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation
          (State.Label.toDomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) __veil_f)
          (State.Label.toCodomain txn key event (List event) (Finset txn) lockMap waitMap (List txn) __veil_f)
          (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ]
    [ρ_sub : IsSubReaderOf (@Theory txn key event (List event) (Finset txn) lockMap waitMap (List txn)) ρ] :
    ∀ (t : txn),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Begin.ext ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI_v5.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI_v5.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq lockMap_inhabited waitMap
          waitMap_dec_eq waitMap_inhabited (List txn) (@_root_.CahillSSI_v5.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnPath_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.paths txn txn_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub t)
        (@Assumptions ρ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI_v5.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI_v5.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq lockMap_inhabited waitMap
          waitMap_dec_eq waitMap_inhabited (List txn) (@_root_.CahillSSI_v5.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnPath_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.paths txn txn_inhabited) ρ_sub)
        (@Invariants ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI_v5.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI_v5.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq lockMap_inhabited waitMap
          waitMap_dec_eq waitMap_inhabited (List txn) (@_root_.CahillSSI_v5.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnPath_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.paths txn txn_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@no_dangerous ρ σ txn txn_dec_eq txn_inhabited key key_dec_eq key_inhabited event event_dec_eq event_inhabited
          (List event) (@_root_.CahillSSI_v5.proof_inst.historySeq_dec_eq event event_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.historySeq_inhabited event)
          (@_root_.CahillSSI_v5.proof_inst.histories event event_inhabited) (Finset txn)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnSet_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.transactions txn txn_dec_eq) lockMap lockMap_dec_eq lockMap_inhabited waitMap
          waitMap_dec_eq waitMap_inhabited (List txn) (@_root_.CahillSSI_v5.proof_inst.txnPath_dec_eq txn txn_dec_eq)
          (@_root_.CahillSSI_v5.proof_inst.txnPath_inhabited txn)
          (@_root_.CahillSSI_v5.proof_inst.paths txn txn_inhabited) χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [no_dangerous, rd_began, wt_after_bt, ct_after_bt]
  intro ht T1 T2 T3 K1 K2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  have e1 : t ≠ T1 := by
    intro e; subst e; exact h_rd_began _ _ h6 ht
  have e2 : t ≠ T2 := by
    intro e; subst e; exact h_rd_began _ _ h11 ht
  simp only [e1, e2, if_false] at h8 h9 ⊢
  exact h_no_dangerous T1 T2 T3 K1 K2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12

prove_veil_invariant_goals Commit [commit_not_aborted, ct_inj, written_locked, rw_out, rw_in, no_dangerous] using wp by
  unveil_named [commit_not_aborted, wait_active, clk_nonneg, ct_inj, ct_range, written_locked, rw_out, rw_in, bt_range, no_dangerous]
  case commit_not_aborted =>
    have hlos := has.1
    intro hbt hct habd hw
    by_cases hc : st.inConflict t = true ∧ st.outConflict t = true
    · rw [if_pos hc]
      intro T hT
      exact ⟨fun h => hT (h ▸ hct), h_commit_not_aborted T hT⟩
    · rw [if_neg hc]
      intro T hT
      by_cases htT : t = T
      · subst htT
        refine ⟨fun hm => ?_, habd⟩
        have := ((hlos _ _ _ _).1 hm).1
        rw [hw] at this
        exact absurd this (by simp)
      · rw [if_neg htT] at hT
        refine ⟨fun hm => ?_, h_commit_not_aborted T hT⟩
        have := ((hlos _ _ _ _).1 hm).1
        exact hT (h_wait_active T this).2.1
  case ct_inj =>
    intro hbt hct habd hw
    by_cases hc : st.inConflict t = true ∧ st.outConflict t = true
    · rw [if_pos hc]
      intro _
      exact h_ct_inj
    · rw [if_neg hc]
      intro _ A B hA hAB
      have hrA := h_ct_range A
      have hrB := h_ct_range B
      by_cases hA' : t = A <;> by_cases hB' : t = B
      · exact hA'.symm.trans hB'
      · rw [if_pos hA', if_neg hB'] at hAB; omega
      · rw [if_neg hA', if_pos hB'] at hAB; omega
      · rw [if_neg hA'] at hA hAB
        rw [if_neg hB'] at hAB
        exact h_ct_inj A B hA hAB
  case written_locked =>
    have hrel := has.2.2.2.1
    have hrelc := has.2.2.2.2.1
    intro hbt hct habd hw
    by_cases hc : st.inConflict t = true ∧ st.outConflict t = true
    · rw [if_pos hc]
      intro _ _ T K hbt' hct' htT habd' hwt
      exact (hrel _ _ _ _).2 ⟨h_written_locked T K hbt' hct' habd' hwt, fun h => htT h.symm⟩
    · rw [if_neg hc]
      intro _ _ T K hbt' hct' hnl habd' hwt
      by_cases htT : t = T
      · rw [if_pos htT] at hct'; omega
      · rw [if_neg htT] at hct'
        exact (hrelc _ _ _ _ _).2 ⟨h_written_locked T K hbt' hct' habd' hwt, fun h => htT h.symm, hnl⟩
  case rw_out =>
    intro hbt hct habd hw
    by_cases hc : st.inConflict t = true ∧ st.outConflict t = true
    · rw [if_pos hc]
      intro _ _ _ A B K hAB hr hw' htA habdA htB habdB h1 h2
      exact ⟨htA, h_rw_out A B K hAB hr hw' habdA habdB h1 h2⟩
    · rw [if_neg hc]
      intro _ _ _ A B K hAB hr hw' hAl habdA hBl habdB h1 h2
      refine ⟨hAl, h_rw_out A B K hAB hr hw' habdA habdB ?_ ?_⟩
      · intro hB
        by_cases hB' : t = B
        · exact absurd (by rw [← hB']; exact hct) hB
        · have := h1 (by rw [if_neg hB']; exact hB)
          rwa [if_neg hB'] at this
      · intro hA
        by_cases hA' : t = A
        · exact absurd (by rw [← hA']; exact hct) hA
        · have := h2 (by rw [if_neg hA']; exact hA)
          rwa [if_neg hA'] at this
  case rw_in =>
    intro hbt hct habd hw
    by_cases hc : st.inConflict t = true ∧ st.outConflict t = true
    · rw [if_pos hc]
      intro _ _ _ _ A B K hAB hr hw' htA habdA htB habdB h1 h2
      exact ⟨htB, h_rw_in A B K hAB hr hw' habdA habdB h1 h2⟩
    · rw [if_neg hc]
      intro _ _ _ _ A B K hAB hr hw' hAl habdA hBl habdB h1 h2
      refine ⟨hBl, h_rw_in A B K hAB hr hw' habdA habdB ?_ ?_⟩
      · intro hB
        by_cases hB' : t = B
        · exact absurd (by rw [← hB']; exact hct) hB
        · have := h1 (by rw [if_neg hB']; exact hB)
          rwa [if_neg hB'] at this
      · intro hA
        by_cases hA' : t = A
        · exact absurd (by rw [← hA']; exact hct) hA
        · have := h2 (by rw [if_neg hA']; exact hA)
          rwa [if_neg hA'] at this
  case no_dangerous =>
    intro hbt hct habd hw
    by_cases hc : st.inConflict t = true ∧ st.outConflict t = true
    · rw [if_pos hc]
      intro _ _ _ _ _ T1 T2 T3 K1 K2 ht1 hab1 h2 h3 h32 h12 hr1 hw1 hb1 hb2 h23 hr2 hw2
      exact h_no_dangerous T1 T2 T3 K1 K2 hab1 h2 h3 h32 h12 hr1 hw1 hb1 hb2 h23 hr2 hw2
    · rw [if_neg hc]
      intro _ _ _ _ _ T1 T2 T3 K1 K2 hl1 hab1 h2 h3 h32 h12 hr1 hw1 hb1 hb2 h23 hr2 hw2
      by_cases e2 : t = T2
      · have e3 : ¬ t = T3 := fun e3 => h23 (e2.symm.trans e3)
        have hT1t : ¬ t = T1 := fun h => h12 (h.symm.trans e2)
        rw [if_neg e3] at h3 h32 ⊢
        by_contra hneg
        have hneg' : st.bt T2 ≤ st.ct T3 := not_lt.1 hneg
        have hT3ab := h_commit_not_aborted T3 h3
        have hab2 : st.abd T2 = false := by rw [← e2]; exact habd
        have ct2 : st.ct T2 = 0 := by rw [← e2]; exact hct
        have outc := h_rw_out T2 T3 K2 h23 hr2 hw2 hab2 hT3ab (fun _ => hneg') (fun h => absurd ct2 h)
        have hb2' : ¬st.ct T1 = 0 → st.bt T2 ≤ st.ct T1 := by
          intro h
          have := hb2 (by rw [if_neg hT1t]; exact h)
          rwa [if_neg hT1t] at this
        have inc := h_rw_in T1 T2 K1 h12 hr1 hw1 hab1 hab2 (fun h => absurd ct2 h) hb2'
        exact hc ⟨by rw [e2]; exact inc, by rw [e2]; exact outc⟩
      · by_cases e3 : t = T3
        · rw [if_pos e3, if_neg e2] at h32
          have := h_ct_range T2
          exfalso
          omega
        · rw [if_neg e2] at h2 hb1
          rw [if_neg e3] at h3 h32 ⊢
          rw [if_neg e2] at h32
          have hb2' : ¬st.ct T1 = 0 → st.bt T2 ≤ st.ct T1 := by
            intro h
            by_cases e1 : t = T1
            · exact absurd (by rw [← e1]; exact hct) h
            · have := hb2 (by rw [if_neg e1]; exact h)
              rwa [if_neg e1] at this
          exact h_no_dangerous T1 T2 T3 K1 K2 hab1 h2 h3 h32 h12 hr1 hw1 hb1 hb2' h23 hr2 hw2
end InVeilProofs

#shrink_vc_premises "results/TLAPS-Bench/proofs/cahills-serializable-snapshot-isolation-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end CahillSSI_v5
