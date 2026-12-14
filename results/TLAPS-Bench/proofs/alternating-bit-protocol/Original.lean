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
import VeilChain
import ShrinkVCPremises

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

-- Baseline invariant for the alternating-bit protocol (direct inference).
--
-- Argument (A) vs. representation (R) clauses are labelled.
-- Protocol phases: senderBit = receiverBit means the receiver waits for item
-- senderI (= receiverI); senderBit ≠ receiverBit means it has it and acks it
-- (receiverI = senderI + 1). Channel messages carrying the sender's current bit
-- carry item senderI; the others are stale and precede the current ones.

-- (R) senderArray is written in order: positions at or past senderGenI are Bot.
-- Needed so GenerateData does not overwrite a value already sent/received.
-- components: sender
invariant [sender_unwritten_bot] ∀ I, senderGenI ≤ indexRank I → senderArray I = Bot

-- (R) positions below senderGenI hold data (SenderSendData enabledness, temporal).
-- components: sender
invariant [sender_written_nonbot] ∀ I, indexRank I < senderGenI → senderArray I ≠ Bot

-- (R) the receiver writes only below receiverI (GenerateData must not touch them).
-- components: receiver
invariant [receiver_written_below] ∀ I, receiverArray I ≠ Bot → indexRank I < receiverI

-- (R) positions below receiverI are filled (temporal target).
-- components: receiver
invariant [receiver_below_nonbot] ∀ I, indexRank I < receiverI → receiverArray I ≠ Bot

-- (A) the receiver never gets ahead of generated data.
-- components: sender, receiver
invariant [receiver_le_gen] receiverI ≤ senderGenI

-- (A) equal bits: the receiver waits for the sender's current item.
-- components: sender, receiver
invariant [bits_eq_same_index] senderBit = receiverBit → receiverI = senderI

-- (A) different bits: the receiver holds the sender's current item.
-- components: sender, receiver
invariant [bits_ne_next_index] senderBit ≠ receiverBit → receiverI = senderI + 1

-- (A) a data message with the sender's current bit carries the current item.
-- components: data
invariant [data_current_value] ∀ M, M ∈ dataChan → M.bit = senderBit → M.value = senderArray (indexAt senderI)

-- (R) data messages carry real data.
-- components: data
invariant [data_value_nonbot] ∀ M, M ∈ dataChan → M.value ≠ Bot

-- (A) once the receiver has the current item, no stale data message is left.
-- components: data
invariant [data_all_current_when_ne] senderBit ≠ receiverBit → ∀ M, M ∈ dataChan → M.bit = senderBit

-- (A) FIFO: stale data messages precede current ones.
-- components: data
invariant [data_stale_before_current] dataChan.Pairwise (fun a b => a.bit = senderBit → b.bit = senderBit)

-- (A) while the receiver waits, every ack in flight is stale.
-- components: ack
invariant [ack_stale_when_eq] senderBit = receiverBit → ∀ A, A ∈ ackChan → A ≠ senderBit

-- (A) FIFO: stale acks precede fresh ones.
-- components: ack
invariant [ack_stale_before_fresh] ackChan.Pairwise (fun a b => a = senderBit → b = senderBit)
set_option synthInstance.maxHeartbeats 0
#gen_spec

-- lemma module abp_measure
section
/-- Progress rank of the item with index `n`: two phases per item still to deliver. -/
def abpRank (n rI : Nat) (sb rb : Bool) : Nat :=
  2 * (n + 1 - rI) + (if sb = rb then 0 else 1)

/-- Stale messages left in the channel the current phase waits on. -/
def abpStale {α : Type} (sb rb : Bool) (dc : List (DataMessage α)) (ac : List Bool) : Nat :=
  if sb = rb then dc.countP (fun m => m.bit != sb) else ac.countP (fun a => a != sb)

/-- Lexicographic progress measure. -/
def abpMeasure {α : Type} (n rI : Nat) (sb rb : Bool) (dc : List (DataMessage α)) (ac : List Bool) : Nat × Nat :=
  (abpRank n rI sb rb, abpStale sb rb dc ac)

theorem abp_countP_eraseIdx_le {α : Type} (p : α → Bool) (l : List α) (i : Nat) :
    (l.eraseIdx i).countP p ≤ l.countP p :=
  (List.eraseIdx_sublist _ _).countP_le

theorem abpRank_same (n rI : Nat) (b : Bool) : abpRank n rI b b = 2 * (n + 1 - rI) := by
  simp [abpRank]

theorem abpRank_flip (n rI : Nat) (b : Bool) : abpRank n rI b (!b) = 2 * (n + 1 - rI) + 1 := by
  cases b <;> simp [abpRank]

theorem abpRank_flip' (n rI : Nat) (b : Bool) : abpRank n rI (!b) b = 2 * (n + 1 - rI) + 1 := by
  cases b <;> simp [abpRank]

theorem abpStale_same {α : Type} (b : Bool) (dc : List (DataMessage α)) (ac : List Bool) :
    abpStale b b dc ac = dc.countP (fun m => m.bit != b) := by
  simp [abpStale]

theorem abpStale_flip {α : Type} (b : Bool) (dc : List (DataMessage α)) (ac : List Bool) :
    abpStale b (!b) dc ac = ac.countP (fun a => a != b) := by
  cases b <;> simp [abpStale]

theorem abp_lex_intro {P : Prop} (m₁ m₂ : Nat × Nat)
    (hlex : Prod.Lex (fun x1 x2 : Nat => x1 < x2) (fun x1 x2 : Nat => x1 < x2) m₁ m₂) (hP : P) :
    ∃ a b, Prod.Lex (fun x1 x2 : Nat => x1 < x2) (fun x1 x2 : Nat => x1 < x2) (a, b) m₂ ∧ P ∧ m₁ = (a, b) :=
  ⟨m₁.1, m₁.2, by simpa using hlex, hP, rfl⟩

theorem abp_lex_of_rank_lt {α : Type} {n rI rI' : Nat} {sb rb sb' rb' : Bool}
    {dc dc' : List (DataMessage α)} {ac ac' : List Bool}
    (h : abpRank n rI' sb' rb' < abpRank n rI sb rb) :
    Prod.Lex (fun x1 x2 : Nat => x1 < x2) (fun x1 x2 : Nat => x1 < x2)
      (abpMeasure n rI' sb' rb' dc' ac') (abpMeasure n rI sb rb dc ac) := by
  unfold abpMeasure
  exact Prod.Lex.left _ _ h

theorem abp_lex_of_stale_lt {α : Type} {n rI rI' : Nat} {sb rb sb' rb' : Bool}
    {dc dc' : List (DataMessage α)} {ac ac' : List Bool}
    (h1 : abpRank n rI' sb' rb' = abpRank n rI sb rb)
    (h2 : abpStale sb' rb' dc' ac' < abpStale sb rb dc ac) :
    Prod.Lex (fun x1 x2 : Nat => x1 < x2) (fun x1 x2 : Nat => x1 < x2)
      (abpMeasure n rI' sb' rb' dc' ac') (abpMeasure n rI sb rb dc ac) := by
  unfold abpMeasure
  rw [h1]
  exact Prod.Lex.right _ h2
end

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
prove_veil_invariant_goals initializer [data_current_value, data_value_nonbot, data_stale_before_current, ack_stale_when_eq, ack_stale_before_fresh] using wp by
  unveil_named

prove_veil_invariant_goals SenderSendData [data_current_value, data_value_nonbot, data_all_current_when_ne, data_stale_before_current] using wp by
  unveil_named [data_current_value, data_value_nonbot, data_all_current_when_ne, data_stale_before_current]
  case data_current_value =>
    intros
    simp only [Append.append, List.append_eq, List.mem_append, List.mem_singleton] at *
    grind
  case data_value_nonbot =>
    intros
    simp only [Append.append, List.append_eq, List.mem_append, List.mem_singleton] at *
    grind
  case data_all_current_when_ne =>
    intros
    simp only [Append.append, List.append_eq, List.mem_append, List.mem_singleton] at *
    grind
  case data_stale_before_current =>
    intros
    simp only [Append.append, List.append_eq, List.pairwise_append, List.pairwise_singleton, List.mem_singleton, List.mem_append] at *
    grind

prove_veil_invariant_goals DataMsgDrop [data_current_value, data_value_nonbot, data_all_current_when_ne, data_stale_before_current] using wp by
  unveil_named [data_current_value, data_value_nonbot, data_all_current_when_ne, data_stale_before_current]
  case data_current_value =>
    intros M hi hM
    exact h_data_current_value M ((List.eraseIdx_sublist _ _).subset hM)
  case data_value_nonbot =>
    intros M hi hcur hM
    exact h_data_value_nonbot M ((List.eraseIdx_sublist _ _).subset hM)
  case data_all_current_when_ne =>
    intros M hi hcur hnb hne hM
    exact h_data_all_current_when_ne M hne ((List.eraseIdx_sublist _ _).subset hM)
  case data_stale_before_current =>
    intros
    exact h_data_stale_before_current.sublist (List.eraseIdx_sublist _ _)

prove_veil_invariant_goals ReceiverReceiveData [ReceiverValuesFromSender, receiver_below_nonbot, receiver_le_gen, bits_eq_same_index, data_current_value, data_value_nonbot, data_all_current_when_ne, data_stale_before_current, ack_stale_when_eq] using wp by
  unveil_named
  all_goals
    intro hne
    obtain ⟨msg, rest, hd⟩ := List.exists_cons_of_ne_nil hne
    simp only [hd, List.head!_cons, List.tail_cons] at *
    obtain ⟨_, h_inv, h_comp⟩ := has
    have F : msg.bit = st.receiverBit → (st.senderBit = st.receiverBit ∧ st.receiverI = st.senderI ∧ msg.value = st.senderArray (th.indexAt st.senderI) ∧ ¬ msg.value = th.Bot ∧ st.senderI < st.senderGenI ∧ ∀ m ∈ rest, m.bit = st.senderBit) := by
      intro hb
      have F1 : st.senderBit = st.receiverBit := by
        by_contra hc
        have := h_data_all_current_when_ne msg hc (by simp)
        exact hc (this.symm.trans hb)
      have F2 := h_bits_eq_same_index F1
      have F3 := h_data_current_value msg (by simp) (hb.trans F1.symm)
      have F4 := h_data_value_nonbot msg (by simp)
      have F5 : st.senderI < st.senderGenI := by
        by_contra hc
        apply F4
        rw [F3]
        exact h_sender_unwritten_bot _ (by rw [h_comp]; omega)
      have F6 : ∀ m ∈ rest, m.bit = st.senderBit := by
        intro m hm
        have := (List.pairwise_cons.mp h_data_stale_before_current).1 m hm
        exact this (hb.trans F1.symm)
      exact ⟨F1, F2, F3, F4, F5, F6⟩
    have hne' : ∀ I, ¬ th.indexAt st.receiverI = I → th.indexRank I ≠ st.receiverI := by
      intro I e h
      apply e
      rw [← h, h_inv]
    have F1' : st.senderBit = st.receiverBit → st.senderBit ≠ !st.receiverBit := by
      intro h
      rw [h]
      cases st.receiverBit <;> simp
  case ReceiverValuesFromSender =>
    by_cases hb : msg.bit = st.receiverBit
    · obtain ⟨F1, F2, F3, F4, F5, F6⟩ := F hb
      simp only [if_pos hb]
      intro I h
      by_cases e : th.indexAt st.receiverI = I
      · subst e
        simp only [if_true]
        rw [F3, F2]
      · rw [if_neg e] at h ⊢
        exact h_ReceiverValuesFromSender I h
    · simp only [if_neg hb]
      exact h_ReceiverValuesFromSender
  case receiver_below_nonbot =>
    by_cases hb : msg.bit = st.receiverBit
    · obtain ⟨F1, F2, F3, F4, F5, F6⟩ := F hb
      simp only [if_pos hb]
      intro _ I hI
      by_cases e : th.indexAt st.receiverI = I
      · rw [if_pos e]; exact F4
      · rw [if_neg e]
        have := hne' I e
        exact h_receiver_below_nonbot I (by omega)
    · simp only [if_neg hb]
      intro _ I hI
      exact h_receiver_below_nonbot I hI
  case receiver_le_gen =>
    by_cases hb : msg.bit = st.receiverBit
    · obtain ⟨F1, F2, F3, F4, F5, F6⟩ := F hb
      simp only [if_pos hb]
      intros
      omega
    · simp only [if_neg hb]
      intros
      omega
  case bits_eq_same_index =>
    by_cases hb : msg.bit = st.receiverBit
    · obtain ⟨F1, F2, F3, F4, F5, F6⟩ := F hb
      simp only [if_pos hb]
      intros
      exfalso
      exact F1' F1 (by assumption)
    · simp only [if_neg hb]
      intro _ _ _ h
      exact h_bits_eq_same_index h
  case data_current_value =>
    by_cases hb : msg.bit = st.receiverBit
    · obtain ⟨F1, F2, F3, F4, F5, F6⟩ := F hb
      simp only [if_pos hb]
      intro M h1 h2 h3 h4 hM hbit
      exact h_data_current_value M (List.mem_cons_of_mem _ hM) hbit
    · simp only [if_neg hb]
      intro M h1 h2 h3 h4 hM hbit
      exact h_data_current_value M (List.mem_cons_of_mem _ hM) hbit
  case data_value_nonbot =>
    by_cases hb : msg.bit = st.receiverBit
    · obtain ⟨F1, F2, F3, F4, F5, F6⟩ := F hb
      simp only [if_pos hb]
      intro M h1 h2 h3 h4 h5 hM
      exact h_data_value_nonbot M (List.mem_cons_of_mem _ hM)
    · simp only [if_neg hb]
      intro M h1 h2 h3 h4 h5 hM
      exact h_data_value_nonbot M (List.mem_cons_of_mem _ hM)
  case data_all_current_when_ne =>
    by_cases hb : msg.bit = st.receiverBit
    · obtain ⟨F1, F2, F3, F4, F5, F6⟩ := F hb
      simp only [if_pos hb]
      intro M h1 h2 h3 h4 h5 h6 h7 hM
      exact F6 M hM
    · simp only [if_neg hb]
      intro M h1 h2 h3 h4 h5 h6 hc hM
      exact h_data_all_current_when_ne M hc (List.mem_cons_of_mem _ hM)
  case data_stale_before_current =>
    by_cases hb : msg.bit = st.receiverBit
    · obtain ⟨F1, F2, F3, F4, F5, F6⟩ := F hb
      simp only [if_pos hb]
      intros
      exact (List.pairwise_cons.mp h_data_stale_before_current).2
    · simp only [if_neg hb]
      intros
      exact (List.pairwise_cons.mp h_data_stale_before_current).2
  case ack_stale_when_eq =>
    by_cases hb : msg.bit = st.receiverBit
    · obtain ⟨F1, F2, F3, F4, F5, F6⟩ := F hb
      simp only [if_pos hb]
      intros
      exfalso
      exact F1' F1 (by assumption)
    · simp only [if_neg hb]
      intro h1 h2 h3 h4 h5 h6 h7 h8 hc
      first | exact h_ack_stale_when_eq hc | grind

prove_veil_invariant_goals SenderReceiveAck [ack_stale_before_fresh, ack_stale_when_eq, bits_ne_next_index, data_all_current_when_ne, data_current_value, data_stale_before_current] using wp by
  unveil_named
  case ack_stale_before_fresh =>
    intro hne
    obtain ⟨a, rest, hr⟩ : ∃ a rest, st.ackChan = a :: rest := by cases h : st.ackChan <;> simp_all
    rw [hr] at h_ack_stale_before_fresh ⊢
    simp only [List.head!_cons, List.tail_cons]
    rw [List.pairwise_cons] at h_ack_stale_before_fresh
    obtain ⟨h1, h2⟩ := h_ack_stale_before_fresh
    by_cases hab : a = st.senderBit
    · simp only [hab, ↓reduceIte]
      refine List.Pairwise.imp_of_mem ?_ h2
      intro x y hx hy _ hx'
      have := h1 x hx hab
      grind
    · simp only [hab, ↓reduceIte]; exact h2
  case ack_stale_when_eq =>
    intro hne
    obtain ⟨a, rest, hr⟩ : ∃ a rest, st.ackChan = a :: rest := by cases h : st.ackChan <;> simp_all
    rw [hr] at h_ack_stale_before_fresh h_ack_stale_when_eq ⊢
    simp only [List.head!_cons, List.tail_cons]
    rw [List.pairwise_cons] at h_ack_stale_before_fresh
    obtain ⟨h1, h2⟩ := h_ack_stale_before_fresh
    by_cases hab : a = st.senderBit
    · simp only [hab, ↓reduceIte]
      intro _ hsb
      have := h1
      grind
    · simp only [hab, ↓reduceIte]
      intro _ hsb
      grind
  case bits_ne_next_index =>
    intro hne
    obtain ⟨a, rest, hr⟩ : ∃ a rest, st.ackChan = a :: rest := by cases h : st.ackChan <;> simp_all
    rw [hr] at h_ack_stale_when_eq ⊢
    simp only [List.head!_cons, List.tail_cons]
    by_cases hab : a = st.senderBit
    · simp only [hab, ↓reduceIte]
      intro _ _ h3
      grind
    · simp only [hab, ↓reduceIte]
      intro _ _
      grind
  case data_all_current_when_ne =>
    intro hne
    obtain ⟨a, rest, hr⟩ : ∃ a rest, st.ackChan = a :: rest := by cases h : st.ackChan <;> simp_all
    rw [hr] at h_ack_stale_when_eq ⊢
    simp only [List.head!_cons, List.tail_cons]
    by_cases hab : a = st.senderBit
    · simp only [hab, ↓reduceIte]
      intro M _ _ _ heq hM
      grind
    · simp only [hab, ↓reduceIte]
      intro M _ _ _ hne' hM
      exact h_data_all_current_when_ne M hne' hM
  case data_current_value =>
    intro hne
    obtain ⟨a, rest, hr⟩ : ∃ a rest, st.ackChan = a :: rest := by cases h : st.ackChan <;> simp_all
    rw [hr] at h_ack_stale_when_eq ⊢
    simp only [List.head!_cons, List.tail_cons]
    by_cases hab : a = st.senderBit
    · simp only [hab, ↓reduceIte]
      intro M _ _ _ _ hM hbit
      have hne2 : ¬ st.senderBit = st.receiverBit := by grind
      have := h_data_all_current_when_ne M hne2 hM
      grind
    · simp only [hab, ↓reduceIte]
      intro M _ _ _ _ hM hbit
      exact h_data_current_value M hM hbit
  case data_stale_before_current =>
    intro hne
    obtain ⟨a, rest, hr⟩ : ∃ a rest, st.ackChan = a :: rest := by cases h : st.ackChan <;> simp_all
    rw [hr] at h_ack_stale_when_eq ⊢
    simp only [List.head!_cons, List.tail_cons]
    by_cases hab : a = st.senderBit
    · simp only [hab, ↓reduceIte]
      intro _ _ _ _ _
      have hne2 : ¬ st.senderBit = st.receiverBit := by grind
      refine List.Pairwise.imp_of_mem ?_ h_data_stale_before_current
      intro x y hx hy _ hx'
      have := h_data_all_current_when_ne x hne2 hx
      grind
    · simp only [hab, ↓reduceIte]
      intro _ _ _ _ _
      exact h_data_stale_before_current

prove_veil_invariant_goals ReceiverSendAck [ack_stale_before_fresh, ack_stale_when_eq] using wp by
  unveil_named
  case ack_stale_before_fresh =>
    show List.Pairwise (fun a b => a = st.senderBit → b = st.senderBit) (st.ackChan ++ [!st.receiverBit])
    rw [List.pairwise_append]
    refine ⟨h_ack_stale_before_fresh, by simp, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_singleton] at hb
    subst hb
    cases h : st.senderBit <;> cases h2 : st.receiverBit <;> simp_all
  case ack_stale_when_eq =>
    intro _ heq
    have := h_ack_stale_when_eq heq
    have e : ∀ x : Bool, x ∈ Append.append st.ackChan [!st.receiverBit] ↔ x ∈ st.ackChan ∨ x = !st.receiverBit := by
      intro x; exact List.mem_append.trans (or_congr_right List.mem_singleton)
    simp only [e]
    cases h : st.senderBit <;> cases h2 : st.receiverBit <;> simp_all

prove_veil_invariant_goals AckMsgDrop [ack_stale_before_fresh, ack_stale_when_eq] using wp by
  unveil_named
  case ack_stale_before_fresh =>
    intro hi
    exact h_ack_stale_before_fresh.sublist (List.eraseIdx_sublist _ _)
  case ack_stale_when_eq =>
    intro hi _ heq
    have := h_ack_stale_when_eq heq
    have hs := (List.eraseIdx_sublist st.ackChan i).subset
    exact ⟨fun h => this.1 (hs h), fun h => this.2 (hs h)⟩
end InVeilProofs

#shrink_vc_premises "results/TLAPS-Bench/proofs/alternating-bit-protocol/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end IvyAlternatingBit
