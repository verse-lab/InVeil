import VeilRefinement.Frontend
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

/-! Translation of alternating-bit protocol model and its
    ReceiverValuesFromSender and DataDelivery properties. -/
veil module IvyAlternatingBit

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000
type value
type index
immutable individual Bot : value
immutable individual DataExample : value

-- The index carrier is a copy of the source model's natural numbers.
immutable function indexRank : index → Nat
immutable function indexAt : Nat → index

@[veil_decl] structure DataMessage (α : Type) where
  value : α
  bit : Bool

function senderArray : index → value
function receiverArray : index → value
individual senderI : Nat
individual senderGenI : Nat
individual receiverI : Nat
individual senderBit : Bool
individual receiverBit : Bool
individual dataChan : List (DataMessage value)
individual ackChan : List Bool

#gen_state

assumption [nonempty_data_value] DataExample ≠ Bot
assumption [index_inverse] ∀ k, indexAt (indexRank k) = k
assumption [index_complete] ∀ n : Nat, indexRank (indexAt n) = n

ghost function senderValue (i : Nat) : value :=
  senderArray (indexAt i)

after_init {
  senderArray I := Bot
  receiverArray I := Bot
  senderI := 0
  senderGenI := 0
  receiverI := 0
  senderBit := false
  receiverBit := false
  dataChan := []
  ackChan := []
}

action GenerateData (v : value) {
  require v ≠ Bot
  senderArray (indexAt senderGenI) := v
  senderGenI := senderGenI + 1
}

action SenderSendData {
  require senderValue senderI ≠ Bot
  dataChan := dataChan ++ [DataMessage.mk (senderValue senderI) senderBit]
}

action SenderReceiveAck {
  require ackChan ≠ []
  let ack := ackChan.head!
  ackChan := ackChan.tail
  if ack = senderBit then
    senderBit := !senderBit
    senderI := senderI + 1
}

action ReceiverReceiveData {
  require dataChan ≠ []
  let msg := dataChan.head!
  dataChan := dataChan.tail
  if msg.bit = receiverBit then
    receiverBit := !receiverBit
    receiverArray (indexAt receiverI) := msg.value
    receiverI := receiverI + 1
}

action ReceiverSendAck {
  ackChan := ackChan ++ [!receiverBit]
}

-- TLA+ RemoveAt uses a one-based position; eraseIdx uses a zero-based one.
action DataMsgDrop {
  let i :| i < dataChan.length
  dataChan := dataChan.eraseIdx i
}

action AckMsgDrop {
  let i :| i < ackChan.length
  ackChan := ackChan.eraseIdx i
}

safety [ReceiverValuesFromSender]
  receiverArray I ≠ Bot → receiverArray I = senderArray I

-- The source allows unchanged vars in every state.
action stutter { pure () }

-- Each fair action changes its queue, so occurrences are non-stuttering.
temporal [DataDelivery]
  (𝒲ℱ SenderSendData ∧ 𝒲ℱ ReceiverSendAck ∧
    𝒮ℱ ReceiverReceiveData ∧ 𝒮ℱ SenderReceiveAck) →
  ∀ i : index, (⌜ senderArray i ≠ Bot ⌝ ↝ ⌜ receiverArray i ≠ Bot ⌝)

-- lemma module ABPListLemmas
section
theorem abp_head!_eq_getD {α : Type} [Inhabited α] (l : List α) : l.head! = l[0]?.getD default := by
  cases l with
  | nil => rfl
  | cons a t => rfl

theorem abp_head!_eq_getD_bool (l : List Bool) : l.head! = l[0]?.getD false := by
  cases l with
  | nil => rfl
  | cons a t => rfl

theorem abp_length_pos {α : Type} (l : List α) (h : l ≠ []) : 0 < l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => simp
end

-- lemma module ABPTemporalRules
section
/-- Well-founded induction for leads-to: the rank `r` decreases (along `R`) or `Q` is reached. -/
theorem abp_leads_to_wf {σ α : Type} {R : α → α → Prop} (hwf : WellFounded R)
    {r : σ → α} {P Q : Lentil.pred σ} :
    (∀ c, ((P ∧ ⌜ fun s => r s = c ⌝) ↝ (Q ∨ (P ∧ ⌜ fun s => R (r s) c ⌝)))) |-tl- (P ↝ Q) := by
  intro e i h
  simp only [Lentil.tl_forall, Lentil.leads_to, Lentil.always, Lentil.tl_implies, Lentil.tl_and,
    Lentil.tl_or, Lentil.eventually, Lentil.state_pred] at h ⊢
  have key : ∀ c j, i ≤ j → P e j → r (e j) = c → ∃ m, Q e (j + m) := by
    intro c
    induction c using hwf.induction with
    | h c ih =>
      intro j hij hPj hrc
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      obtain ⟨m, hm⟩ := h c d ⟨hPj, hrc⟩
      rcases hm with hQ | ⟨hP', hR⟩
      · exact ⟨m, hQ⟩
      · obtain ⟨m', hm'⟩ := ih _ hR (i + d + m) (by omega) hP' rfl
        exact ⟨m + m', by rw [← Nat.add_assoc]; exact hm'⟩
  intro k hP
  exact key _ (i + k) (Nat.le_add_right _ _) hP rfl

/-- SF1 with a weakly fair helper action `B` that, taken from `P`, enables `A`. -/
theorem abp_sf1_chain {σ : Type} {N A B : Lentil.action σ} {P Q : Lentil.pred σ} :
    (□ ⟨N⟩ ∧ 𝒮ℱ A ∧ 𝒲ℱ B ∧ □ ((P ∧ ⟨N⟩) → (◯ P ∨ ◯ Q)) ∧ □ ((P ∧ ⟨A⟩) → ◯ Q) ∧
      □ (P → Enabled B) ∧ □ ((P ∧ ⟨B⟩) → (◯ (Enabled A) ∨ ◯ Q))) |-tl- (P ↝ Q) := by
  intro e i h
  simp only [Lentil.tl_and] at h
  obtain ⟨hN, hSF, hWF, h1, h2, h3, h4⟩ := h
  simp only [Lentil.strong_fairness, Lentil.weak_fairness, Lentil.leads_to, Lentil.always,
    Lentil.tl_implies, Lentil.tl_and, Lentil.tl_or, Lentil.eventually, Lentil.later,
    Lentil.action_pred, Lentil.tl_enabled, Lentil.state_pred] at hN hSF hWF h1 h2 h3 h4 ⊢
  intro k hP
  have aN : ∀ j, i ≤ j → N (e j) (e (j + 1)) := by
    intro j hj; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj; exact hN d
  have a1 : ∀ j, i ≤ j → P e j → N (e j) (e (j + 1)) → P e (j + 1) ∨ Q e (j + 1) := by
    intro j hj; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj; exact fun a b => h1 d ⟨a, b⟩
  have a2 : ∀ j, i ≤ j → P e j → A (e j) (e (j + 1)) → Q e (j + 1) := by
    intro j hj; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj; exact fun a b => h2 d ⟨a, b⟩
  have a3 : ∀ j, i ≤ j → P e j → Lentil.enabled B (e j) := by
    intro j hj; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj; exact h3 d
  have a4 : ∀ j, i ≤ j → P e j → B (e j) (e (j + 1)) →
      Lentil.enabled A (e (j + 1)) ∨ Q e (j + 1) := by
    intro j hj; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj; exact fun a b => h4 d ⟨a, b⟩
  have aWF : ∀ j, i ≤ j → (∀ t, j ≤ t → Lentil.enabled B (e t)) →
      ∃ m, j ≤ m ∧ B (e m) (e (m + 1)) := by
    intro j hj hen
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    obtain ⟨m, hm⟩ := hWF d (fun t => hen _ (Nat.le_add_right _ _))
    exact ⟨i + d + m, Nat.le_add_right _ _, hm⟩
  have aSF : ∀ j, i ≤ j → (∀ t, j ≤ t → ∃ m, t ≤ m ∧ Lentil.enabled A (e m)) →
      ∃ m, j ≤ m ∧ A (e m) (e (m + 1)) := by
    intro j hj hen
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    obtain ⟨m, hm⟩ := hSF d (fun t => by
      obtain ⟨m', hm', hen'⟩ := hen (i + d + t) (Nat.le_add_right _ _)
      obtain ⟨m'', rfl⟩ := Nat.exists_eq_add_of_le hm'
      exact ⟨m'', hen'⟩)
    exact ⟨i + d + m, Nat.le_add_right _ _, hm⟩
  by_contra hnQ
  have nQ : ∀ j, i + k ≤ j → ¬ Q e j := by
    intro j hj hq
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact hnQ ⟨d, hq⟩
  have Pall : ∀ d, P e (i + k + d) := by
    intro d
    induction d with
    | zero => simpa using hP
    | succ d ih =>
      rcases a1 (i + k + d) (by omega) ih (aN _ (by omega)) with h | h
      · exact h
      · exact absurd h (nQ _ (by omega))
  have Pall' : ∀ j, i + k ≤ j → P e j := by
    intro j hj; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj; exact Pall d
  have EA : ∀ j, i + k ≤ j → ∃ m, j ≤ m ∧ Lentil.enabled A (e m) := by
    intro j hj
    obtain ⟨m, hjm, hB⟩ := aWF j (by omega) (fun t ht => a3 t (by omega) (Pall' t (by omega)))
    rcases a4 m (by omega) (Pall' m (by omega)) hB with h | h
    · exact ⟨m + 1, by omega, h⟩
    · exact absurd h (nQ _ (by omega))
  obtain ⟨m, hm, hA⟩ := aSF (i + k) (by omega) EA
  exact nQ (m + 1) (by omega) (a2 m (by omega) (Pall' m hm) hA)

/-- Leads-to by cases on a formula `X`. -/
theorem abp_leads_to_cases {σ : Type} {P X Q : Lentil.pred σ} :
    (((P ∧ X) ↝ Q) ∧ ((P ∧ ¬ X) ↝ Q)) |-tl- (P ↝ Q) := by
  intro e i h
  simp only [Lentil.tl_and, Lentil.leads_to, Lentil.always, Lentil.tl_implies, Lentil.tl_not,
    Lentil.eventually] at h ⊢
  obtain ⟨h1, h2⟩ := h
  intro k hP
  by_cases hX : X e (i + k)
  · exact h1 k ⟨hP, hX⟩
  · exact h2 k ⟨hP, hX⟩

/-- An implication that always holds is a leads-to. -/
theorem abp_leads_to_of_imp {σ : Type} {P Q : Lentil.pred σ} :
    (□ (P → Q)) |-tl- (P ↝ Q) := by
  intro e i h
  simp only [Lentil.leads_to, Lentil.always, Lentil.tl_implies, Lentil.eventually] at h ⊢
  intro k hP
  exact ⟨0, by simpa using h k hP⟩

/-- Strengthen the premise and weaken the conclusion of a leads-to. -/
theorem abp_leads_to_weaken {σ : Type} {P P' Q Q' : Lentil.pred σ} :
    (□ (P → P') ∧ (P' ↝ Q') ∧ □ (Q' → Q)) |-tl- (P ↝ Q) := by
  intro e i h
  simp only [Lentil.tl_and, Lentil.leads_to, Lentil.always, Lentil.tl_implies,
    Lentil.eventually] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  intro k hP
  obtain ⟨m, hm⟩ := h2 k (h1 k hP)
  exact ⟨m, by have := h3 (k + m); rw [← Nat.add_assoc] at this; exact this hm⟩
end

-- lemma module ABPCountLemmas
section
theorem abp_countP_tail {α : Type} [Inhabited α] (p : α → Bool) (l : List α) (h : l ≠ []) :
    l.countP p = l.tail.countP p + (if p l.head! = true then 1 else 0) := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t =>
    by_cases hp : p a = true
    · simp [List.countP_cons, hp]
    · simp [List.countP_cons, hp]

theorem abp_countP_append_single {α : Type} (p : α → Bool) (l : List α) (a : α) :
    (l ++ [a]).countP p = l.countP p + (if p a = true then 1 else 0) := by
  by_cases hp : p a = true
  · simp [List.countP_append, hp]
  · simp [List.countP_append, hp]

theorem abp_countP_eraseIdx_le {α : Type} (p : α → Bool) (l : List α) (i : Nat) :
    (l.eraseIdx i).countP p ≤ l.countP p :=
  List.Sublist.countP_le (List.eraseIdx_sublist l i)
end

-- lemma module ABPTemporalCases
section
/-- Leads-to by three cases that cover `P`. -/
theorem abp_leads_to_cases3 {σ : Type} {P PA PB PD Q : Lentil.pred σ} :
    ((PA ↝ Q) ∧ (PB ↝ Q) ∧ (PD ↝ Q) ∧ □ (P → (PA ∨ PB ∨ PD))) |-tl- (P ↝ Q) := by
  intro e i h
  simp only [Lentil.tl_and, Lentil.tl_or, Lentil.leads_to, Lentil.always, Lentil.tl_implies,
    Lentil.eventually] at h ⊢
  obtain ⟨hA, hB, hD, hC⟩ := h
  intro k hP
  rcases hC k hP with h | h | h
  · exact hA k h
  · exact hB k h
  · exact hD k h
end

-- lemma module ABPAppendLemmas
section
theorem abp_append_eq {α : Type} (a b : List α) : Append.append a b = a ++ b := rfl

theorem abp_append_single_ne_nil {α : Type} (a : List α) (x : α) : a ++ [x] ≠ [] := by
  simp
end

-- lemma module ABPHeadLemmas
section
theorem abp_head!_eq_getElem! {α : Type} [Inhabited α] (l : List α) : l.head! = l[0]! := by
  cases l <;> rfl
end

-- lemma module ABPBoolLemmas
section
theorem abp_not_eq_of_ne {a b : Bool} (h : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> simp_all

theorem abp_not_eq_of_ne' {a b : Bool} (h : a ≠ b) : (!b) = a := by
  cases a <;> cases b <;> simp_all

theorem abp_ne_not_of_eq {a b : Bool} (h : a = b) : a ≠ !b := by
  cases a <;> cases b <;> simp_all
end

-- ABPInv (the passing fb2 solution's inductive invariant), in the model's encoding:
-- the source's arrays over Nat are the model's arrays over the `index` sort, whose
-- `indexRank` is a bijection with Nat (`index_inverse`, `index_complete`); the source's
-- one-based channel positions `1..Len(ch)` are the zero-based `i < ch.length`, with
-- `ch[i]!` for `ch[i+1]`. `sender_array[sender_i]` is `senderArray (indexAt senderI)`.

invariant [ABPSenderArr]
  ∀ j : index, senderArray j ≠ Bot ↔ indexRank j < senderGenI

invariant [ABPRecvArr]
  ∀ j : index, receiverArray j ≠ Bot ↔ indexRank j < receiverI

-- The source's ReceiverValuesFromSender conjunct (the model's safety property of that name).
invariant [ABPReceiverValues]
  ∀ j : index, receiverArray j ≠ Bot → receiverArray j = senderArray j

invariant [ABPDataNonBot]
  ∀ i : Nat, i < dataChan.length → (dataChan[i]!).value ≠ Bot

invariant [ABPDataCur]
  ∀ i : Nat, i < dataChan.length → (dataChan[i]!).bit = senderBit →
    (dataChan[i]!).value = senderArray (indexAt senderI)

-- ABPPhaseA, split: each clause below is one conjunct of the source clause.
invariant [ABPPhaseA_index]
  senderBit = receiverBit → receiverI = senderI

invariant [ABPPhaseA_dataOrd]
  senderBit = receiverBit →
    ∀ i : Nat, i < dataChan.length → ∀ j : Nat, j < dataChan.length →
      i ≤ j → (dataChan[i]!).bit = senderBit → (dataChan[j]!).bit = senderBit

invariant [ABPPhaseA_ackNoCur]
  senderBit = receiverBit → ∀ i : Nat, i < ackChan.length → ackChan[i]! ≠ senderBit

-- ABPPhaseB, split: each clause below is one conjunct of the source clause.
invariant [ABPPhaseB_index]
  senderBit ≠ receiverBit → receiverI = senderI + 1

invariant [ABPPhaseB_dataAllCur]
  senderBit ≠ receiverBit → ∀ i : Nat, i < dataChan.length → (dataChan[i]!).bit = senderBit

invariant [ABPPhaseB_ackOrd]
  senderBit ≠ receiverBit →
    ∀ i : Nat, i < ackChan.length → ∀ j : Nat, j < ackChan.length →
      i ≤ j → ackChan[i]! = senderBit → ackChan[j]! = senderBit

-- The model's safety property is the given ABPReceiverValues clause (single state).
derive [ReceiverValuesFromSender] from [ABPReceiverValues]
set_option synthInstance.maxHeartbeats 0
#gen_spec

-- lemma module ABPRank
section
/-- Messages in the data channel whose bit is not the sender's current bit. -/
def abpOldData {value : Type} (sb : Bool) (l : List (DataMessage value)) : Nat :=
  l.countP (fun m => m.bit != sb)

/-- Acks whose bit is not the sender's current bit. -/
def abpOldAcks (sb : Bool) (l : List Bool) : Nat :=
  l.countP (fun b => b != sb)

/-- Progress rank towards `n < receiverI`: phase A (bits equal) waits for the receiver,
phase B for the sender; within a phase, the stale messages of the channel it reads. -/
def abpRank {value : Type} (n rI : Nat) (sb rb : Bool) (dc : List (DataMessage value))
    (ac : List Bool) : Nat × Nat :=
  if sb = rb then (2 * (n + 1 - rI), abpOldData sb dc)
  else (2 * (n + 1 - rI) + 1, abpOldAcks sb ac)

def abpLex (a b : Nat × Nat) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

theorem abpLex_wf : WellFounded abpLex := by
  have h : WellFounded (Prod.Lex (α := Nat) (β := Nat) (· < ·) (· < ·)) :=
    (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  refine Subrelation.wf ?_ h
  intro a b hab
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [abpLex] at hab
  rcases hab with h1 | ⟨h1, h2⟩
  · exact Prod.Lex.left _ _ h1
  · subst h1
    exact Prod.Lex.right _ h2
end

-- lemma module ABPRankSteps
section
theorem abp_oldData_append_cur {value : Type} (sb : Bool) (l l' : List (DataMessage value))
    (m : DataMessage value) (h : Append.append l [m] = l') (hm : m.bit = sb) :
    abpOldData sb l' = abpOldData sb l := by
  subst h
  show (l ++ [m]).countP (fun m => m.bit != sb) = l.countP (fun m => m.bit != sb)
  simp [List.countP_append, hm]

theorem abp_oldData_tail {value : Type} {inst : Inhabited (DataMessage value)} (sb : Bool)
    (l : List (DataMessage value)) (hne : l ≠ []) :
    abpOldData sb l = abpOldData sb l.tail + (if (@List.head! _ inst l).bit = sb then 0 else 1) := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
    by_cases hb : a.bit = sb
    · simp [abpOldData, List.countP_cons, hb]
    · simp [abpOldData, List.countP_cons, hb]

theorem abp_oldData_eraseIdx {value : Type} (sb : Bool) (l l' : List (DataMessage value)) (x : Nat)
    (h : List.eraseIdx l x = l') : abpOldData sb l' ≤ abpOldData sb l := by
  subst h
  exact List.Sublist.countP_le (List.eraseIdx_sublist l x)

theorem abp_oldAcks_append_cur (sb : Bool) (l l' : List Bool) (b : Bool)
    (h : Append.append l [b] = l') (hb : b = sb) : abpOldAcks sb l' = abpOldAcks sb l := by
  subst h
  show (l ++ [b]).countP (fun b => b != sb) = l.countP (fun b => b != sb)
  simp [List.countP_append, hb]

theorem abp_oldAcks_tail (sb : Bool) (l : List Bool) (hne : l ≠ []) :
    abpOldAcks sb l = abpOldAcks sb l.tail + (if l.head! = sb then 0 else 1) := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
    by_cases hb : a = sb
    · simp [abpOldAcks, List.countP_cons, hb]
    · simp [abpOldAcks, List.countP_cons, hb]

theorem abp_oldAcks_eraseIdx (sb : Bool) (l l' : List Bool) (x : Nat)
    (h : List.eraseIdx l x = l') : abpOldAcks sb l' ≤ abpOldAcks sb l := by
  subst h
  exact List.Sublist.countP_le (List.eraseIdx_sublist l x)
end

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [DataDelivery]
  set_option veil.temporal.moduleAtoms true in
    trintro ⟨hWF1, hWF2, hSF1, hSF2⟩ i
    temporal_named_invariants [ABPSenderArr, ABPRecvArr, ABPPhaseA_index, ABPPhaseA_ackNoCur, ABPPhaseB_dataAllCur]
    thave hPre : □ (⌜ senderArray i ≠ Bot ⌝ → ⌜ indexRank i < senderGenI ⌝) by
      tclear * - h_ABPSenderArr
      tmonotone
      unveil_temporal
      grind
    thave hPost : □ (⌜ indexRank i < receiverI ⌝ → ⌜ receiverArray i ≠ Bot ⌝) by
      tclear * - h_ABPRecvArr
      tmonotone
      unveil_temporal
      grind
    thave hStep : ∀ c, ((⌜ indexRank i < senderGenI ⌝ ∧ ⌜ abpRank (indexRank i) receiverI senderBit receiverBit dataChan ackChan = c ⌝) ↝ (⌜ indexRank i < receiverI ⌝ ∨ (⌜ indexRank i < senderGenI ⌝ ∧ ⌜ abpLex (abpRank (indexRank i) receiverI senderBit receiverBit dataChan ackChan) c ⌝))) by
      tintro c
      thave hD : ⌜ indexRank i < receiverI ⌝ ↝ (⌜ indexRank i < receiverI ⌝ ∨ (⌜ indexRank i < senderGenI ⌝ ∧ ⌜ abpLex (abpRank (indexRank i) receiverI senderBit receiverBit dataChan ackChan) c ⌝)) by
        tapply abp_leads_to_of_imp
        tclear * -
        tmonotone
        unveil_temporal
        grind
      thave hCover : □ ((⌜ indexRank i < senderGenI ⌝ ∧ ⌜ abpRank (indexRank i) receiverI senderBit receiverBit dataChan ackChan = c ⌝) → (⌜ indexRank i < senderGenI ∧ abpRank (indexRank i) receiverI senderBit receiverBit dataChan ackChan = c ∧ ¬ indexRank i < receiverI ∧ senderBit = receiverBit ⌝ ∨ ⌜ indexRank i < senderGenI ∧ abpRank (indexRank i) receiverI senderBit receiverBit dataChan ackChan = c ∧ ¬ indexRank i < receiverI ∧ senderBit ≠ receiverBit ⌝ ∨ ⌜ indexRank i < receiverI ⌝)) by
        tclear * -
        tmonotone
        unveil_temporal
        grind
      thave hA1 : □ ((⌜ indexRank i < senderGenI ∧ abpRank (indexRank i) receiverI senderBit receiverBit dataChan ackChan = c ∧ ¬ indexRank i < receiverI ∧ senderBit = receiverBit ⌝ ∧ ⟨ NextStep ⟩) → (◯ ⌜ indexRank i < senderGenI ∧ abpRank (indexRank i) receiverI senderBit receiverBit dataChan ackChan = c ∧ ¬ indexRank i < receiverI ∧ senderBit = receiverBit ⌝ ∨ ◯ (⌜ indexRank i < receiverI ⌝ ∨ (⌜ indexRank i < senderGenI ⌝ ∧ ⌜ abpLex (abpRank (indexRank i) receiverI senderBit receiverBit dataChan ackChan) c ⌝)))) by
        tclear * - hNext h_ABPPhaseA_ackNoCur
        tmonotone
        unveil_temporal
        obtain ⟨hlt, hrk, hnlt, hph⟩ := h
        rcases hNext with ⟨v, hv, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | ⟨hg, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | ⟨hne, hif⟩ | ⟨hne, hif⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | ⟨x, hx, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | ⟨x, hx, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        · grind [abpRank, abpLex]
        · have hold := abp_oldData_append_cur s.senderBit _ _ _ h8 rfl
          grind [abpRank, abpLex]
        · have hh := abp_head!_eq_getElem! s.ackChan
          have hnc := h_ABPPhaseA_ackNoCur hph 0 (abp_length_pos _ hne)
          split at hif
          · exfalso
            grind
          · grind [abpRank, abpLex]
        · have hcnt := @abp_oldData_tail _ inferInstance s.senderBit s.dataChan hne
          split at hif
          · grind [abpRank, abpLex]
          · grind [abpRank, abpLex]
        · grind [abpRank, abpLex]
        · have hle := abp_oldData_eraseIdx s.senderBit _ _ x h8
          grind [abpRank, abpLex]
        · grind [abpRank, abpLex]
        · grind [abpRank, abpLex]
      thave hA2 : □ ((⌜ indexRank i < senderGenI ∧ abpRank (indexRank i) receiverI senderBit receiverBit dataChan ackChan = c ∧ ¬ indexRank i < receiverI ∧ senderBit = receiverBit ⌝ ∧ ⟨ ReceiverReceiveData ⟩) → ◯ (⌜ indexRank i < receiverI ⌝ ∨ (⌜ indexRank i < senderGenI ⌝ ∧ ⌜ abpLex (abpRank (indexRank i) receiverI senderBit receiverBit dataChan ackChan) c ⌝))) by
        tclear * -
        tmonotone
        unveil_temporal
        obtain ⟨hne, hstep⟩ := h_1
        have hcnt := abp_countP_tail (fun m => m.bit != s.senderBit) s.dataChan hne
        grind [abpRank, abpOldData, abpOldAcks, abpLex]
      thave hA3 : □ (⌜ indexRank i < senderGenI ∧ abpRank (indexRank i) receiverI senderBit receiverBit dataChan ackChan = c ∧ ¬ indexRank i < receiverI ∧ senderBit = receiverBit ⌝ → Enabled SenderSendData) by
        tclear * - h_ABPSenderArr h_ABPPhaseA_index
        tmonotone
        unveil_temporal
        have e1 := (h_ABPSenderArr (th.indexAt s.senderI)).2
        have e2 := hass.2.2 s.senderI
        have hg : ¬ s.senderArray (th.indexAt s.senderI) = th.Bot := by grind
        exact hg
      thave hA4 : □ ((⌜ indexRank i < senderGenI ∧ abpRank (indexRank i) receiverI senderBit receiverBit dataChan ackChan = c ∧ ¬ indexRank i < receiverI ∧ senderBit = receiverBit ⌝ ∧ ⟨ SenderSendData ⟩) → (◯ (Enabled ReceiverReceiveData) ∨ ◯ (⌜ indexRank i < receiverI ⌝ ∨ (⌜ indexRank i < senderGenI ⌝ ∧ ⌜ abpLex (abpRank (indexRank i) receiverI senderBit receiverBit dataChan ackChan) c ⌝)))) by
        tclear * -
        tmonotone
        unveil_temporal
        obtain ⟨_, _, _, _, _, _, _, _, hdc, _⟩ := h_1
        left
        intro hnil
        rw [hnil] at hdc
        exact abp_append_single_ne_nil _ _ hdc
      thave hA := abp_sf1_chain ⟨hNext, hSF1, hWF1, hA1, hA2, hA3, hA4⟩
      thave hB1 : □ ((⌜ indexRank i < senderGenI ∧ abpRank (indexRank i) receiverI senderBit receiverBit dataChan ackChan = c ∧ ¬ indexRank i < receiverI ∧ senderBit ≠ receiverBit ⌝ ∧ ⟨ NextStep ⟩) → (◯ ⌜ indexRank i < senderGenI ∧ abpRank (indexRank i) receiverI senderBit receiverBit dataChan ackChan = c ∧ ¬ indexRank i < receiverI ∧ senderBit ≠ receiverBit ⌝ ∨ ◯ (⌜ indexRank i < receiverI ⌝ ∨ (⌜ indexRank i < senderGenI ⌝ ∧ ⌜ abpLex (abpRank (indexRank i) receiverI senderBit receiverBit dataChan ackChan) c ⌝)))) by
        tclear * - hNext h_ABPPhaseB_dataAllCur
        tmonotone
        unveil_temporal
        obtain ⟨hlt, hrk, hnlt, hph⟩ := h
        have hnb := abp_not_eq_of_ne hph
        have hnb' := abp_not_eq_of_ne' hph
        rcases hNext with ⟨v, hv, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | ⟨hg, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | ⟨hne, hif⟩ | ⟨hne, hif⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | ⟨x, hx, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | ⟨x, hx, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        · grind [abpRank, abpLex]
        · grind [abpRank, abpLex]
        · have hcnt := abp_oldAcks_tail s.senderBit s.ackChan hne
          split at hif
          · grind [abpRank, abpLex]
          · grind [abpRank, abpLex]
        · have hh := abp_head!_eq_getElem! s.dataChan
          have hd0 := h_ABPPhaseB_dataAllCur hph 0 (abp_length_pos _ hne)
          split at hif
          · exfalso
            grind
          · grind [abpRank, abpLex]
        · have hold := abp_oldAcks_append_cur s.senderBit _ _ _ h9 hnb'
          grind [abpRank, abpLex]
        · grind [abpRank, abpLex]
        · have hle := abp_oldAcks_eraseIdx s.senderBit _ _ x h9
          grind [abpRank, abpLex]
        · grind [abpRank, abpLex]
      thave hB2 : □ ((⌜ indexRank i < senderGenI ∧ abpRank (indexRank i) receiverI senderBit receiverBit dataChan ackChan = c ∧ ¬ indexRank i < receiverI ∧ senderBit ≠ receiverBit ⌝ ∧ ⟨ SenderReceiveAck ⟩) → ◯ (⌜ indexRank i < receiverI ⌝ ∨ (⌜ indexRank i < senderGenI ⌝ ∧ ⌜ abpLex (abpRank (indexRank i) receiverI senderBit receiverBit dataChan ackChan) c ⌝))) by
        tclear * -
        tmonotone
        unveil_temporal
        obtain ⟨hne, hif⟩ := h_1
        have hcnt := abp_oldAcks_tail s.senderBit s.ackChan hne
        have hnb := abp_not_eq_of_ne h.2.2.2
        split at hif
        · grind [abpRank, abpLex]
        · grind [abpRank, abpLex]
      thave hB3 : □ (⌜ indexRank i < senderGenI ∧ abpRank (indexRank i) receiverI senderBit receiverBit dataChan ackChan = c ∧ ¬ indexRank i < receiverI ∧ senderBit ≠ receiverBit ⌝ → Enabled ReceiverSendAck) by
        tclear * -
        tmonotone
        unveil_temporal
      thave hB4 : □ ((⌜ indexRank i < senderGenI ∧ abpRank (indexRank i) receiverI senderBit receiverBit dataChan ackChan = c ∧ ¬ indexRank i < receiverI ∧ senderBit ≠ receiverBit ⌝ ∧ ⟨ ReceiverSendAck ⟩) → (◯ (Enabled SenderReceiveAck) ∨ ◯ (⌜ indexRank i < receiverI ⌝ ∨ (⌜ indexRank i < senderGenI ⌝ ∧ ⌜ abpLex (abpRank (indexRank i) receiverI senderBit receiverBit dataChan ackChan) c ⌝)))) by
        tclear * -
        tmonotone
        unveil_temporal
        obtain ⟨_, _, _, _, _, _, _, _, hac⟩ := h_1
        left
        intro hnil
        rw [hnil] at hac
        exact abp_append_single_ne_nil _ _ hac
      thave hB := abp_sf1_chain ⟨hNext, hSF2, hWF2, hB1, hB2, hB3, hB4⟩
      tapply abp_leads_to_cases3 ⟨hA, hB, hD, hCover⟩
    thave hMain := abp_leads_to_wf abpLex_wf hStep
    tapply abp_leads_to_weaken ⟨hPre, hMain, hPost⟩

end IvyAlternatingBit
