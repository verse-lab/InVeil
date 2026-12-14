namespace CahillReach

/-- Paths of positive length using only the listed vertices as intermediate vertices. -/
private def through (r : α → α → Prop) : List α → α → α → Prop
  | [], a, b => r a b
  | k :: ks, a, b => through r ks a b ∨ (through r ks a k ∧ through r ks k b)

private abbrev decThrough (r : α → α → Prop) [DecidableRel r] :
    (ks : List α) → DecidableRel (through r ks)
  | [], a, b => inferInstanceAs (Decidable (r a b))
  | k :: ks, a, b =>
    letI := decThrough r ks
    inferInstanceAs (Decidable (through r ks a b ∨ (through r ks a k ∧ through r ks k b)))

private theorem each_edge (r : α → α → Prop) (ks : List α) (h : r a b) :
    through r ks a b := by
  induction ks with
  | nil => exact h
  | cons _ _ ih => exact Or.inl ih

private theorem trans_through (r : α → α → Prop) (ks : List α) {a b c : α}
    (hm : b ∈ ks) (hab : through r ks a b) (hbc : through r ks b c) :
    through r ks a c := by
  induction ks generalizing a b c with
  | nil => simp at hm
  | cons k ks ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact Or.inr ⟨hab.elim id And.left, hbc.elim id And.right⟩
    · rcases hab with hab | ⟨hak, hkb⟩
      · rcases hbc with hbc | ⟨hbk, hkc⟩
        · exact Or.inl (ih hm hab hbc)
        · exact Or.inr ⟨ih hm hab hbk, hkc⟩
      · rcases hbc with hbc | ⟨_, hkc⟩
        · exact Or.inr ⟨hak, ih hm hkb hbc⟩
        · exact Or.inr ⟨hak, hkc⟩

private theorem through_transGen (r : α → α → Prop) (ks : List α) (h : through r ks a b) :
    Relation.TransGen r a b := by
  induction ks generalizing a b with
  | nil => exact .single h
  | cons k ks ih =>
    rcases h with h | ⟨hak, hkb⟩
    · exact ih h
    · exact (ih hak).trans (ih hkb)

private theorem transGen_through [FinEnum α] {r : α → α → Prop} {a b : α}
    (h : Relation.TransGen r a b) : through r (FinEnum.toList α) a b := by
  induction h with
  | single h => exact each_edge _ _ h
  | tail _ hbc ih =>
    exact trans_through _ _ (by simp) ih (each_edge _ _ hbc)

private theorem paths_iff_transGen {α : Type} [Inhabited α] {r : α → α → Prop} {a b : α} :
    (∃ p : List α, 2 ≤ TLA.TSeq.len p ∧ TLA.TSeq.nth p 1 = a ∧
      TLA.TSeq.nth p (TLA.TSeq.len p) = b ∧
      ∀ i : Int, 1 ≤ i → i < TLA.TSeq.len p → r (TLA.TSeq.nth p i) (TLA.TSeq.nth p (i + 1))) ↔
      Relation.TransGen r a b := by
  constructor
  · rintro ⟨p, hlen, ha, hb, edges⟩
    have reachableAt (n : Nat) (h1 : 2 ≤ n) (hn : (n : Int) ≤ TLA.TSeq.len p) :
        Relation.TransGen r a (TLA.TSeq.nth p (n : Int)) := by
      induction n with
      | zero => omega
      | succ n ih =>
        by_cases hbase : n = 1
        · subst n
          have h := edges 1 (by omega) (by omega)
          rw [ha] at h
          exact .single h
        · have before := ih (by omega) (by omega)
          have edge := edges (n : Int) (by omega) (by omega)
          exact before.tail edge
    have hsize : TLA.TSeq.len p = (p.length : Int) := rfl
    rw [hsize] at hlen hb
    rw [← hb]
    exact reachableAt p.length (by omega) (by omega)
  · intro h
    induction h with
    | @single y h =>
      refine ⟨[a, y], by change (2 : Int) ≤ 2; decide, rfl, rfl, ?_⟩
      intro i hlo hhi
      change i < (2 : Int) at hhi
      have : i = 1 := by omega
      subst i
      exact h
    | @tail y z _ edge ih =>
      obtain ⟨p, hlen, ha, hb, edges⟩ := ih
      refine ⟨TLA.TSeq.append p z, ?_, ?_, ?_, ?_⟩
      · rw [TLA.LawfulTSeq.len_append]; omega
      · rw [TLA.LawfulTSeq.nth_append_lt _ _ _ (by omega) (by omega), ha]
      · rw [TLA.LawfulTSeq.len_append, TLA.LawfulTSeq.nth_append_last]
      · intro i hlo hhi
        rw [TLA.LawfulTSeq.len_append] at hhi
        rw [TLA.LawfulTSeq.nth_append_lt _ _ _ hlo (by omega)]
        by_cases hending : i = TLA.TSeq.len p
        · rw [hending, hb, TLA.LawfulTSeq.nth_append_last]
          exact edge
        · rw [TLA.LawfulTSeq.nth_append_lt _ _ _ (by omega) (by omega)]
          exact edges _ hlo (by omega)

def decidePath [Inhabited α] [FinEnum α] (r : α → α → Prop) [DecidableRel r] (a b : α) :
    Decidable (CahillEvents.hasPath (π := List α) r a b) :=
  letI := decThrough r (FinEnum.toList α)
  decidable_of_iff (through r (FinEnum.toList α) a b)
    ⟨fun h => paths_iff_transGen.mpr (through_transGen _ _ h),
      fun h => transGen_through (paths_iff_transGen.mp h)⟩

end CahillReach

namespace CahillExecution

open Std TLA CahillEvents
open scoped CahillSSI

inductive Event (T K : Type) where
  | begin (t : T)
  | commit (t : T)
  | abort (t : T) (reason : AbortReason)
  | read (t : T) (k : K) (ver : T)
  | write (t : T) (k : K)
  deriving DecidableEq, Hashable, Repr

/-- `e.txnid`; every record has this field. -/
def Event.txnid {T K : Type} : Event T K → T
  | .begin t | .commit t | .abort t _ | .read t _ _ | .write t _ => t

abbrev txn := Fin 3
abbrev key := Fin 1
abbrev event := Event txn key
abbrev historySeq := List event

instance : Inhabited event := ⟨Event.begin 0⟩
instance : BEq event := ⟨fun a b => decide (a = b)⟩
instance : LawfulBEq event where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

abbrev kind := EventKind_IndT
def eventKind : event → kind
  | .begin _ => .ebegin
  | .commit _ => .ecommit
  | .abort _ _ => .eabort
  | .read _ _ _ => .eread
  | .write _ _ => .ewrite
def eventTxn : event → txn := Event.txnid
def eventReason : event → AbortReason
  | .abort _ reason => reason
  | _ => .voluntary
def eventKey : event → key
  | .read _ k _ | .write _ k => k
  | _ => 0
def eventVersion : event → txn
  | .read _ _ version => version
  | _ => 0

abbrev beginEvent : txn → event := Event.begin
abbrev commitEvent : txn → event := Event.commit
abbrev abortEvent : txn → AbortReason → event := Event.abort
abbrev readEvent : txn → key → txn → event := Event.read
abbrev writeEvent : txn → key → event := Event.write

abbrev txnSet := OrdList txn
instance : TLA.FinSet txn txnSet := TLA.FinSet.ofLawfulTSet
abbrev lockMap := OrdList (txn × key)
abbrev waitMap := Vector (Option key) 3
abbrev txnPath := List txn

instance : Hashable waitMap where
  hash w := hash w.toArray

def containsEvent (h : historySeq) (e : event) : Bool :=
  h.contains e

def chooseIndex (h : historySeq) (e : event) : Int :=
  match h.findIdx? (· == e) with
  | some i => (i : Int) + 1
  | none => 0

def activeOrFinalized (h : historySeq) (t : txn) : Bool :=
  h.any fun e => eventTxn e == t

def aborted (h : historySeq) (t : txn) : Bool :=
  h.any fun e => eventKind e == .eabort && eventTxn e == t

def readKeys (h : historySeq) (t : txn) (k : key) : Bool :=
  h.any fun e => eventKind e == .eread && eventTxn e == t && eventKey e == k

def keeps (h : historySeq) (m : HistoryFilter_IndT) (k : key) (e : event) : Bool :=
  match m with
  | .byCommit => containsEvent h (commitEvent (eventTxn e))
  | .byWrite => eventKind e == .ewrite && eventKey e == k
  | .byCommittedWrite =>
    eventKind e == .ewrite && eventKey e == k && containsEvent h (commitEvent (eventTxn e))

def selectHistory (h : historySeq) (m : HistoryFilter_IndT) (k : key) : historySeq :=
  h.filter (keeps h m k)

def historyRank (h : historySeq) (m : HistoryFilter_IndT) (k : key) (i : Int) : Int :=
  ((h.take i.toNat).filter (keeps h m k)).length

def locksEmpty : lockMap := OrdList.empty
def locksHold (l : lockMap) (t : txn) (k : key) : Bool := TSet.contains (t, k) l
def grantLock (l : lockMap) (t : txn) (k : key) : lockMap := TSet.insert (t, k) l
def releaseLocks (l : lockMap) (t : txn) : lockMap :=
  OrdList.ofList (l.val.filter fun entry => entry.1 != t)
def releaseCommitLocks (l : lockMap) (t : txn) (losers : txnSet) : lockMap :=
  OrdList.ofList (l.val.filter fun entry => entry.1 != t && !TSet.contains entry.1 losers)

def waitsEmpty : waitMap := Vector.replicate 3 none
def hasWait (w : waitMap) (t : txn) : Bool := w[t].isSome
def waitKey (w : waitMap) (t : txn) : key := w[t].getD 0
def setWait (w : waitMap) (t : txn) (k : key) : waitMap := w.set t (some k)
def clearWait (w : waitMap) (t : txn) : waitMap := w.set t none
def clearLoserWaits (w : waitMap) (losers : txnSet) : waitMap :=
  Vector.ofFn fun t => if TSet.contains t losers then none else w[t]

def chooseTxn (s : txnSet) : txn := s.val.headD 0
def activeOwners (h : historySeq) (l : lockMap) (k : key) : txnSet :=
  OrdList.ofList ((List.finRange 3).filter fun t =>
    activeOrFinalized h t && !containsEvent h (commitEvent t) && !aborted h t && locksHold l t k)
def abortLosers (l : lockMap) (w : waitMap) (t : txn) : txnSet :=
  OrdList.ofList ((List.finRange 3).filter fun b => hasWait w b && locksHold l t (waitKey w b))
def abortSeq (s : txnSet) : historySeq :=
  s.val.map fun t => abortEvent t .firstCommitterWins

private theorem nth_getElem {α : Type} [Inhabited α] (xs : List α) {i : Int}
    (lo : 1 ≤ i) (hi : i ≤ TSeq.len xs) :
    TSeq.nth xs i = xs[(i - 1).toNat]'(by rw [TLA.list_len] at hi; omega) := by
  rw [TLA.list_nth, TLA.listNth_of_pos xs lo, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by rw [TLA.list_len] at hi; omega)]
  rfl

private theorem nth_succ {α : Type} [Inhabited α] (xs : List α) {n : Nat}
    (hn : n < xs.length) : TSeq.nth xs ((n : Int) + 1) = xs[n] := by
  rw [TLA.list_nth, TLA.listNth_of_pos _ (by omega), List.getD_eq_getElem?_getD]
  simp [hn]

private theorem any_indices {α : Type} [Inhabited α] (xs : List α) (p : α → Bool) :
    xs.any p ↔ ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len xs ∧ p (TSeq.nth xs i) := by
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨x, hm, hx⟩
    obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hm
    have le : (n : Int) + 1 ≤ TSeq.len xs := by rw [TLA.list_len]; omega
    refine ⟨(n : Int) + 1, by omega, le, ?_⟩
    simpa only [nth_succ xs hn] using hx
  · rintro ⟨i, lo, hi, hx⟩
    rw [nth_getElem xs lo hi] at hx
    exact ⟨_, List.getElem_mem _, hx⟩

private theorem contains_event (h : historySeq) (e : event) :
    containsEvent h e ↔ ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len h ∧ TSeq.nth h i = e := by
  unfold containsEvent
  simpa using any_indices h (· == e)

private theorem active_or_finalized (h : historySeq) (t : txn) :
    activeOrFinalized h t ↔ ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len h ∧ eventTxn (TSeq.nth h i) = t := by
  unfold activeOrFinalized
  simpa using any_indices h (fun e => eventTxn e == t)

private theorem aborted_exact (h : historySeq) (t : txn) :
    aborted h t ↔ ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len h ∧
      eventKind (TSeq.nth h i) = .eabort ∧ eventTxn (TSeq.nth h i) = t := by
  unfold aborted
  simpa using any_indices h (fun e => eventKind e == .eabort && eventTxn e == t)

private theorem read_keys (h : historySeq) (t : txn) (k : key) :
    readKeys h t k ↔ ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len h ∧
      eventKind (TSeq.nth h i) = .eread ∧ eventTxn (TSeq.nth h i) = t ∧ eventKey (TSeq.nth h i) = k := by
  unfold readKeys
  simpa [and_assoc] using any_indices h
    (fun e => eventKind e == .eread && eventTxn e == t && eventKey e == k)

private def atEvent (h : historySeq) (e : event) (i : Int) : Prop :=
  1 ≤ i ∧ i ≤ TSeq.len h ∧ TSeq.nth h i = e

private theorem choose_index_min (h : historySeq) (e : event) (existsAt : ∃ i, atEvent h e i) :
    atEvent h e (chooseIndex h e) ∧ ∀ i, atEvent h e i → chooseIndex h e ≤ i := by
  cases found : h.findIdx? (· == e) with
  | none =>
    obtain ⟨i, lo, hi, hx⟩ := existsAt
    have hm := List.findIdx?_eq_none_iff.mp found
    rw [nth_getElem h lo hi] at hx
    have hn : (i - 1).toNat < h.length := by rw [TLA.list_len] at hi; omega
    have hnone := hm h[(i - 1).toNat] (List.getElem_mem hn)
    rw [hx] at hnone
    simp only [beq_self_eq_true, Bool.true_eq_false] at hnone
  | some n =>
    rcases List.findIdx?_eq_some_iff_getElem.mp found with ⟨hn, he, prior⟩
    simp only [chooseIndex, found]
    have lo : 1 ≤ (n : Int) + 1 := by omega
    have hi : (n : Int) + 1 ≤ TSeq.len h := by rw [TLA.list_len]; omega
    constructor
    · refine ⟨lo, hi, ?_⟩
      simpa only [nth_succ h hn] using (LawfulBEq.eq_of_beq he)
    · rintro i ⟨il, ih, hx⟩
      by_contra hnle
      have earlier : (i - 1).toNat < n := by omega
      rw [nth_getElem h il ih] at hx
      exact prior _ earlier (by rw [hx]; exact beq_self_eq_true _)

private theorem choose_index_ext (s t : historySeq) (e f : event)
    (agree : ∀ i, atEvent s e i ↔ atEvent t f i) :
    chooseIndex s e = chooseIndex t f := by
  by_cases hs : ∃ i, atEvent s e i
  · obtain ⟨i, hi⟩ := hs
    have hs' := choose_index_min s e ⟨i, hi⟩
    have ht' := choose_index_min t f ⟨i, (agree i).mp hi⟩
    exact _root_.le_antisymm (hs'.2 _ ((agree _).mpr ht'.1)) (ht'.2 _ ((agree _).mp hs'.1))
  · have absent (h : historySeq) (x : event) (hn : ¬ ∃ i, atEvent h x i) :
        chooseIndex h x = 0 := by
      cases hi : h.findIdx? (· == x) with
      | none => simp [chooseIndex, hi]
      | some n =>
        obtain ⟨hn', he, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
        have hlo : 1 ≤ (n : Int) + 1 := by omega
        have hhi : (n : Int) + 1 ≤ TSeq.len h := by rw [TLA.list_len]; omega
        refine (hn ⟨(n : Int) + 1, hlo, hhi, ?_⟩).elim
        simpa only [nth_succ h hn'] using (LawfulBEq.eq_of_beq he)
    rw [absent s e hs, absent t f (fun ⟨i, hi⟩ => hs ⟨i, (agree i).mpr hi⟩)]



private abbrev seqLen (s : historySeq) : Int := TSeq.len s
private abbrev seqAt (s : historySeq) (i : Int) : event := TSeq.nth s i
private def seqSelect (s : historySeq) (p : event → Bool) := s.filter p
private def seqRank (s : historySeq) (p : event → Bool) (i : Int) : Int :=
  ((s.take i.toNat).filter p).length

private theorem keeps_iff (h : historySeq) (m : HistoryFilter_IndT) (k : key) (e : event) :
    keeps h m k e ↔
      (m = .byCommit ∧ containsEvent h (commitEvent (eventTxn e))) ∨
      (m = .byWrite ∧ eventKind e = .ewrite ∧ eventKey e = k) ∨
      (m = .byCommittedWrite ∧ eventKind e = .ewrite ∧ eventKey e = k ∧
        containsEvent h (commitEvent (eventTxn e))) := by
  cases m <;> simp [keeps, and_assoc]

theorem seq_rank_zero (s : historySeq) (p : Event txn key → Bool) :
    seqRank s p 0 = 0 := by simp [seqRank]

theorem seq_rank_step (s : historySeq) (p : Event txn key → Bool) (i : Int)
    (h₁ : 1 ≤ i) (h₂ : i ≤ seqLen s) :
    seqRank s p i = seqRank s p (i - 1) + (if p (seqAt s i) then 1 else 0) := by
  have hn : (i - 1).toNat < s.length := by simp [seqLen, TLA.list_len] at h₂; omega
  have he : i.toNat = (i - 1).toNat + 1 := by omega
  simp only [seqAt, nth_getElem s h₁ h₂]
  simp only [seqRank, he, List.take_succ_eq_append_getElem hn,
    List.filter_append, List.length_append, Int.natCast_add]
  cases hp : p s[(i - 1).toNat] <;> simp only [List.filter_cons, List.filter_nil, hp] <;> simp

theorem seq_select_length (s : historySeq) (p : Event txn key → Bool) :
    seqLen (seqSelect s p) = seqRank s p (seqLen s) := by
  simp [seqLen, TLA.list_len, seqSelect, seqRank]

private theorem filter_at_prefix (s : historySeq) (p : Event txn key → Bool) (n : Nat)
    (hn : n < s.length) (hp : p s[n] = true) :
    (s.filter p)[((s.take n).filter p).length]? = s[n]? := by
  induction s generalizing n with
  | nil => simp at hn
  | cons a s ih =>
    cases n with
    | zero => simp_all
    | succ n =>
      have ht : n < s.length := by simpa using hn
      have hx : p s[n] = true := by simpa using hp
      have hi := ih n ht hx
      cases ha : p a <;> simpa [ha] using hi

theorem seq_select_entry (s : historySeq) (p : Event txn key → Bool) (i : Int)
    (h₁ : 1 ≤ i) (h₂ : i ≤ seqLen s) (hp : p (seqAt s i)) :
    seqAt (seqSelect s p) (seqRank s p i) = seqAt s i := by
  have hn : (i - 1).toNat < s.length := by simp [seqLen, TLA.list_len] at h₂; omega
  have hx : p s[(i - 1).toNat] = true := by
    rw [← nth_getElem s h₁ h₂]; exact hp
  have hs := seq_rank_step s p i h₁ h₂
  rw [ite_eq_left hp] at hs
  have hr : (seqRank s p i - 1).toNat = ((s.take (i - 1).toNat).filter p).length := by
    simp only [seqRank] at hs ⊢; omega
  have hnrank : 0 ≤ seqRank s p (i - 1) := Int.natCast_nonneg _
  change TSeq.nth (seqSelect s p) (seqRank s p i) = TSeq.nth s i
  rw [TLA.list_nth, TLA.listNth_of_pos _ (by omega), List.getD_eq_getElem?_getD]
  rw [hr, show seqSelect s p = s.filter p from rfl, filter_at_prefix s p _ hn hx]
  rw [nth_getElem s h₁ h₂, List.getElem?_eq_getElem hn]
  rfl


private theorem ofList_contains {α : Type} [Ord α] [TransOrd α] [LawfulEqOrd α]
    [DecidableEq α] (xs : List α) (x : α) :
    TSet.contains x (OrdList.ofList xs) ↔ x ∈ xs := by
  rw [TSet.toList_contains_iff]
  exact (OrdList.ofList.inner_spec xs).2 x

private theorem choose_txn (s : txnSet) (h : ∃ x : txn, FinSet.mem x s) :
    FinSet.mem (chooseTxn s) s := by
  change TSet.contains (chooseTxn s) s = true
  rw [TSet.toList_contains_iff]
  change chooseTxn s ∈ s.val
  cases hs : s.val with
  | nil =>
    obtain ⟨t, ht⟩ := h
    change TSet.contains t s = true at ht
    rw [TSet.toList_contains_iff] at ht
    change t ∈ s.val at ht
    simp [hs] at ht
  | cons t rest => simp [chooseTxn, hs]

private theorem choose_txn_empty (s : txnSet) (h : ¬ ∃ x : txn, FinSet.mem x s) :
    chooseTxn s = 0 := by
  cases hs : s.val with
  | nil => simp [chooseTxn, hs]
  | cons t rest =>
    exfalso
    apply h
    refine ⟨t, ?_⟩
    change TSet.contains t s = true
    rw [TSet.toList_contains_iff]
    change t ∈ s.val
    simp [hs]

private theorem active_owners (h : historySeq) (l : lockMap) (k : key) (t : txn) :
    FinSet.mem t (activeOwners h l k) ↔
      (activeOrFinalized h t ∧ ¬ (containsEvent h (commitEvent t) ∨ aborted h t)) ∧ locksHold l t k := by
  change TSet.contains t (activeOwners h l k) = true ↔ _
  rw [activeOwners, ofList_contains]
  simp [Bool.and_eq_true, and_assoc, not_or]

private theorem abort_losers (l : lockMap) (w : waitMap) (t b : txn) :
    FinSet.mem b (abortLosers l w t) ↔ hasWait w b ∧ locksHold l t (waitKey w b) := by
  change TSet.contains b (abortLosers l w t) = true ↔ _
  rw [abortLosers, ofList_contains]
  simp

private theorem abort_seq_empty (s : txnSet) (h : ∀ t : txn, ¬ FinSet.mem t s) :
    TSeq.len (abortSeq s) = 0 := by
  cases hs : s.val with
  | nil => simp [abortSeq, hs]
  | cons t rest =>
    exfalso
    apply h t
    change TSet.contains t s = true
    rw [TSet.toList_contains_iff]
    change t ∈ s.val
    simp [hs]

private theorem abort_seq_step (s : txnSet) (h : ∃ t : txn, FinSet.mem t s) :
    abortSeq s = TSeq.concat
      (TSeq.append (TSeq.empty : historySeq) (abortEvent (chooseTxn s) .firstCommitterWins))
      (abortSeq (FinSet.remove (chooseTxn s) s)) := by
  cases hs : s.val with
  | nil =>
    obtain ⟨t, ht⟩ := h
    change TSet.contains t s = true at ht
    rw [TSet.toList_contains_iff] at ht
    change t ∈ s.val at ht
    simp [hs] at ht
  | cons t rest =>
    have choose : chooseTxn s = t := by simp [chooseTxn, hs]
    have removed : (FinSet.remove t s : txnSet).val = rest := by
      change OrdList.sortedRemove t s.val = rest
      simp [hs, OrdList.sortedRemove]
    rw [choose]
    simp [abortSeq, hs, removed]

private theorem abort_seq_members (s : txnSet) (t : txn) :
    containsEvent (abortSeq s) (abortEvent t .firstCommitterWins) ↔ FinSet.mem t s := by
  change ((abortSeq s).contains (abortEvent t .firstCommitterWins) = true) ↔ TSet.contains t s = true
  rw [TSet.toList_contains_iff]
  change _ ↔ t ∈ s.val
  simp [abortSeq]

private theorem abort_seq_entry (s : txnSet) (i : Int)
    (lo : 1 ≤ i) (hi : i ≤ TSeq.len (abortSeq s)) :
    ∃ t, FinSet.mem t s ∧ TSeq.nth (abortSeq s) i = abortEvent t .firstCommitterWins := by
  rw [nth_getElem _ lo hi]
  have hmem : (abortSeq s)[(i - 1).toNat]'(by rw [TLA.list_len] at hi; omega) ∈ abortSeq s :=
    List.getElem_mem _
  change _ ∈ s.val.map (fun t => abortEvent t .firstCommitterWins) at hmem
  rw [List.mem_map] at hmem
  obtain ⟨t, hm, he⟩ := hmem
  refine ⟨t, ?_, he.symm⟩
  change TSet.contains t s = true
  rw [TSet.toList_contains_iff]
  exact hm

private theorem abort_seq_nodup (s : txnSet) (i j : Int) (lo : 1 ≤ i)
    (hi : i ≤ TSeq.len (abortSeq s)) (lo' : 1 ≤ j) (hi' : j ≤ TSeq.len (abortSeq s))
    (eq : TSeq.nth (abortSeq s) i = TSeq.nth (abortSeq s) j) : i = j := by
  have hnodup : (abortSeq s).Nodup := by
    apply List.Nodup.map (f := fun t => abortEvent t .firstCommitterWins)
    · intro t u he; cases he; rfl
    · exact OrdList.sorted_nodup s.property
  rw [nth_getElem _ lo hi, nth_getElem _ lo' hi'] at eq
  have distinct := List.Nodup.getElem_inj_iff hnodup |>.mp eq
  omega

private theorem locks_ext (l m : lockMap) (h : ∀ t k, locksHold l t k ↔ locksHold m t k) :
    l = m := by
  apply TLA.LawfulTSet.ext
  rintro ⟨t, k⟩
  exact Bool.eq_iff_iff.mpr (h t k)

private theorem grant_lock (l : lockMap) (t u : txn) (k j : key) :
    locksHold (grantLock l t k) u j ↔ locksHold l u j ∨ (u = t ∧ j = k) := by

  change TSet.contains (u, j) (TSet.insert (t, k) l) = true ↔
    TSet.contains (u, j) l = true ∨ (u = t ∧ j = k)
  by_cases h : (u, j) = (t, k)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [TSet.contains_insert_self]
  · rw [TSet.contains_insert_other _ _ _ h]
    have distinct : ¬ (u = t ∧ j = k) := by simpa only [Prod.mk.injEq] using h
    simp only [distinct, or_false]

private theorem release_locks (l : lockMap) (t u : txn) (k : key) :
    locksHold (releaseLocks l t) u k ↔ locksHold l u k ∧ u ≠ t := by
  simp only [locksHold, releaseLocks, ofList_contains, List.mem_filter, bne_iff_ne]
  rw [TSet.toList_contains_iff]
  rfl

private theorem release_commit_locks (l : lockMap) (t u : txn) (k : key) (s : txnSet) :
    locksHold (releaseCommitLocks l t s) u k ↔ locksHold l u k ∧ u ≠ t ∧ ¬ FinSet.mem u s := by
  simp only [locksHold, releaseCommitLocks, ofList_contains, List.mem_filter]
  rw [TSet.toList_contains_iff]
  change (u, k) ∈ l.val ∧ (u != t && !TSet.contains u s) = true ↔
    (u, k) ∈ l.val ∧ u ≠ t ∧ ¬ TSet.contains u s = true
  simp

private theorem waits_ext (w v : waitMap) (domains : ∀ t, hasWait w t ↔ hasWait v t)
    (keys : ∀ t, hasWait w t → waitKey w t = waitKey v t) : w = v := by
  apply Vector.ext
  intro i hi
  let t : txn := ⟨i, hi⟩
  specialize domains t
  specialize keys t
  unfold hasWait waitKey at *
  change w[t] = v[t]
  cases hw : w[t] <;> cases hv : v[t] <;> simp_all


private theorem wait_at_other (w : waitMap) (t u : txn) (v : Option key) (h : u ≠ t) :
    (w.set t v)[u] = w[u] :=
  Vector.getElem_set_ne t.isLt u.isLt (fun keys => h (Fin.ext keys.symm))

private def waitEdge (h : historySeq) (l : lockMap) (w : waitMap)
    (t : txn) (k : key) (a b : txn) : Prop :=
  (activeOrFinalized h a ∧ ¬ (containsEvent h (commitEvent a) ∨ aborted h a)) ∧
    (if a = t then
      FinSet.mem b (activeOwners h l k) ∧ b = chooseTxn (activeOwners h l k)
    else
      hasWait w a ∧ FinSet.mem b (activeOwners h l (waitKey w a)) ∧
        b = chooseTxn (activeOwners h l (waitKey w a)))

private instance (h : historySeq) (l : lockMap) (w : waitMap) (t : txn) (k : key) :
    DecidableRel (waitEdge h l w t k) := fun a b => by
  unfold waitEdge
  infer_instance

private def reachesInWaitGraph (h : historySeq) (l : lockMap) (w : waitMap)
    (t : txn) (k : key) (a b : txn) : Bool :=
  @decide _ (CahillReach.decidePath (waitEdge h l w t k) a b)

private def eventIndex (h : historySeq) (e : event) : Int :=
  if containsEvent h e then chooseIndex h e else -1

private def serializationEdge (h : historySeq) (t1 t2 : txn) : Prop :=
  containsEvent h (commitEvent t1) ∧ containsEvent h (commitEvent t2) ∧ t1 ≠ t2 ∧
    ∃ x : key,
      let ch := selectHistory h HistoryFilter_IndT.byCommit x
      let iT1w := eventIndex ch (writeEvent t1 x)
      let iT2w := eventIndex ch (writeEvent t2 x)
      (iT1w ≠ -1 ∧ iT2w ≠ -1 ∧ iT1w < iT2w) ∨
      (let iT1c := eventIndex ch (commitEvent t1)
       let iT2b := eventIndex ch (beginEvent t2)
       iT1w ≠ -1 ∧ readKeys ch t2 x ∧ iT1c < iT2b) ∨
      (let iT1b := eventIndex ch (beginEvent t1)
       let iT2c := eventIndex ch (commitEvent t2)
       readKeys h t1 x ∧ iT2w ≠ -1 ∧ iT1b < iT2c)

private instance (h : historySeq) : DecidableRel (serializationEdge h) := fun a b => by
  unfold serializationEdge
  infer_instance

private def reachesInSerializationGraph (h : historySeq) (a b : txn) : Bool :=
  @decide _ (CahillReach.decidePath (serializationEdge h) a b)

abbrev ConfiguredTheory :=
  Theory txn key event historySeq txnSet lockMap waitMap txnPath HistoryFilter_IndT EventKind_IndT

def configuredTheory : ConfiguredTheory where
  beginEvent := beginEvent
  commitEvent := commitEvent
  abortEvent := abortEvent
  readEvent := readEvent
  writeEvent := writeEvent
  eventKind := eventKind
  eventTxn := eventTxn
  eventReason := eventReason
  eventKey := eventKey
  eventVersion := eventVersion
  selectHistory := selectHistory
  historyRank := historyRank
  chooseIndex := chooseIndex
  containsEvent := containsEvent
  activeOrFinalized := activeOrFinalized
  aborted := aborted
  readKeys := readKeys
  noTxnChoice := 0
  chooseTxn := chooseTxn
  activeOwners := activeOwners
  abortLosers := abortLosers
  abortSeq := abortSeq
  locksEmpty := locksEmpty
  locksHold := locksHold
  grantLock := grantLock
  releaseLocks := releaseLocks
  releaseCommitLocks := releaseCommitLocks
  waitsEmpty := waitsEmpty
  hasWait := hasWait
  waitKey := waitKey
  setWait := setWait
  clearWait := clearWait
  clearLoserWaits := clearLoserWaits
  reachesInWaitGraph := reachesInWaitGraph
  reachesInSerializationGraph := reachesInSerializationGraph

abbrev configuredSorts : Instantiation where
  txn := CahillExecution.txn
  key := CahillExecution.key
  event := CahillExecution.event
  historySeq := CahillExecution.historySeq
  txnSet := CahillExecution.txnSet
  lockMap := CahillExecution.lockMap
  waitMap := CahillExecution.waitMap
  txnPath := CahillExecution.txnPath

set_option maxHeartbeats 3000000 in
theorem configuredAssumptions :
    Assumptions (ρ := ConfiguredTheory) txn key event historySeq txnSet lockMap waitMap txnPath
      HistoryFilter_IndT EventKind_IndT configuredTheory :=
  ⟨(fun _ => ⟨rfl, rfl⟩),
   (fun _ => ⟨rfl, rfl⟩),
   (fun _ _ => ⟨rfl, rfl, rfl⟩),
   (fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩),
   (fun _ _ => ⟨rfl, rfl, rfl⟩),
   by intro e; cases e <;> simp [eventKind, eventTxn, eventReason, eventKey, eventVersion, Event.txnid],
   TLA.LawfulTSeq.len_nonneg,
   TLA.LawfulTSeq.len_empty,
   TLA.LawfulTSeq.ext,
   TLA.LawfulTSeq.len_append,
   TLA.LawfulTSeq.nth_append_lt,
   TLA.LawfulTSeq.nth_append_last,
   TLA.LawfulTSeq.len_concat,
   TLA.LawfulTSeq.nth_concat_left,
   TLA.LawfulTSeq.nth_concat_right,
   (fun s lo hi => by
      by_cases h : hi < lo
      · rw [ite_eq_left h]
        by_cases heq : hi - lo + 1 = 0
        · rw [TLA.LawfulTSeq.len_subSeq s lo hi (by omega), heq]
        · exact TLA.LawfulTSeq.len_subSeq_empty s lo hi (by omega)
      · rw [ite_eq_right h]
        exact TLA.LawfulTSeq.len_subSeq s lo hi (by omega)),
   fun s lo hi k h1 h2 _ _ => TLA.LawfulTSeq.nth_subSeq s lo hi k h1 h2,
   TLA.LawfulTSeq.nth_subSeq,
   fun h e he => (choose_index_min h e he).1,
   choose_index_ext,
   contains_event,
   active_or_finalized,
   aborted_exact,
   read_keys,
   fun h m k => seq_rank_zero h (keeps h m k),
   by
      intro h m k i hlo hhi hkeep
      have he := (keeps_iff h m k (TSeq.nth h i)).mpr hkeep
      simpa only [historyRank, seqRank, ite_eq_left he]
        using seq_rank_step h (keeps h m k) i hlo hhi,
   by
      intro h m k i hlo hhi hkeep
      have he := fun hp => hkeep ((keeps_iff h m k (TSeq.nth h i)).mp hp)
      simpa only [historyRank, seqRank, ite_eq_right he, Int.add_zero]
        using seq_rank_step h (keeps h m k) i hlo hhi,
   fun h m k => seq_select_length h (keeps h m k),
   fun h m k i hlo hhi hk => seq_select_entry h (keeps h m k) i hlo hhi ((keeps_iff h m k _).mpr hk),
   fun s t h => TLA.FinSet.ofLawfulTSet_lawful.ext s t (fun x => Bool.eq_iff_iff.mpr (h x)),
   fun s x y => by simpa only [and_comm] using TLA.FinSet.ofLawfulTSet_lawful.mem_remove y x s,
   choose_txn,
   choose_txn_empty,
   active_owners,
   abort_losers,
   abort_seq_empty,
   fun s _ h => abort_seq_step s h,
   fun s t _ => abort_seq_members s t,
   fun s i _ hlo hhi => abort_seq_entry s i hlo hhi,
   fun s i j _ hlo hhi hlo2 hhi2 eq => abort_seq_nodup s i j hlo hhi hlo2 hhi2 eq,
   locks_ext,
   (fun _ _ => Bool.noConfusion),
   grant_lock,
   release_locks,
   release_commit_locks,
   waits_ext,
   by intro t; simp [hasWait, waitsEmpty],
   by
     intro w t u k
     by_cases h : u = t
     · subst u; simp [hasWait, setWait]
     · simp only [hasWait, setWait, wait_at_other w t u (some k) h, h, false_or],
   by intro w t k; simp [waitKey, setWait],
   by
     intro w t u k h _
     simp only [waitKey, setWait, wait_at_other w t u (some k) h],
   by
     intro w t u
     by_cases h : u = t
     · subst u; simp [hasWait, clearWait]
     · simp only [hasWait, clearWait, wait_at_other w t u none h]
       exact ⟨fun hwait => ⟨hwait, h⟩, And.left⟩,
   by
     intro w t u _ h
     simp only [waitKey, clearWait, wait_at_other w t u none h],
   by intro w s t; change _ ↔ _ ∧ ¬ TSet.contains t s = true; cases h : TSet.contains t s <;> simp [hasWait, clearLoserWaits, h],
   by intro w s t _ h; change ¬ TSet.contains t s = true at h; simp [waitKey, clearLoserWaits, h],
   TLA.LawfulTSeq.len_nonneg,
   TLA.LawfulTSeq.len_empty,
   TLA.LawfulTSeq.len_append,
   TLA.LawfulTSeq.nth_append_lt,
   TLA.LawfulTSeq.nth_append_last,
   fun h l w t k a b => (Iff.of_eq (@decide_eq_true_eq _ (CahillReach.decidePath (waitEdge h l w t k) a b))),
   fun h a b => (Iff.of_eq (@decide_eq_true_eq _ (CahillReach.decidePath (serializationEdge h) a b)))⟩

end CahillExecution

open scoped CahillExecution
instance : Veil.ModelChecker.Refinement.ConfiguredAssumptions
    (Assumptions (ρ := CahillExecution.ConfiguredTheory) CahillExecution.txn CahillExecution.key
      CahillExecution.event CahillExecution.historySeq CahillExecution.txnSet CahillExecution.lockMap
      CahillExecution.waitMap CahillExecution.txnPath HistoryFilter_IndT EventKind_IndT
      CahillExecution.configuredTheory) := ⟨CahillExecution.configuredAssumptions⟩
