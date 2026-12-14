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

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [DataDelivery]
  set_option veil.temporal.moduleAtoms true in
    trintro ⟨hWFsend, hWFack, hSFrecv, hSFsack⟩
    tintro i
    temporal_named_invariants [sender_unwritten_bot, sender_written_nonbot, receiver_below_nonbot, bits_eq_same_index, data_all_current_when_ne, ack_stale_when_eq]
    tclear hInit
    thave hL : ⌜ senderArray i ≠ Bot ⌝ ⇒ ⌜ indexRank i < senderGenI ⌝ by
      tclear * - h_sender_unwritten_bot
      tmonotone
      unveil_temporal
      grind
    thave hR : ⌜ indexRank i < receiverI ⌝ ⇒ ⌜ receiverArray i ≠ Bot ⌝ by
      tclear * - h_receiver_below_nonbot
      tmonotone
      unveil_temporal
      grind
    tsuffices hMain : ⌜ indexRank i < senderGenI ⌝ ↝ ⌜ indexRank i < receiverI ⌝ by
      tapply Lentil.leads_to_conseq hL hR hMain
    thave hLat : ∀ rc : Nat × Nat, ⌜ indexRank i < senderGenI ∧ abpMeasure (indexRank i) receiverI senderBit receiverBit dataChan ackChan = rc ⌝ ↝ ⌜ indexRank i < receiverI ⌝ by
      tapply Lentil.leads_to_lattice (show WellFounded (Prod.Lex (· < ·) (· < ·)) from (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf)
      tintro rc
      thave hSplit : ⌜ indexRank i < senderGenI ∧ abpMeasure (indexRank i) receiverI senderBit receiverBit dataChan ackChan = rc ⌝ ⇒ (⌜ indexRank i < receiverI ⌝ ∨ (⌜ indexRank i < senderGenI ∧ abpMeasure (indexRank i) receiverI senderBit receiverBit dataChan ackChan = rc ∧ receiverI ≤ indexRank i ∧ senderBit = receiverBit ⌝ ∨ ⌜ indexRank i < senderGenI ∧ abpMeasure (indexRank i) receiverI senderBit receiverBit dataChan ackChan = rc ∧ receiverI ≤ indexRank i ∧ senderBit ≠ receiverBit ⌝)) by
        tclear * -
        tmonotone
        unveil_temporal
        grind
      tapply Lentil.leads_to_conseq_lhs hSplit
      tapply Lentil.leads_to_or_lhs'
      tsplit_ands
      · tapply Lentil.leads_to_of_always_implies
        tclear * -
        tmonotone
        tintro h
        tleft
        tassumption
      tapply Lentil.leads_to_or_lhs'
      tsplit_ands
      · tclear hSFsack hWFack hL hR hSplit
        trevert hNext hSFrecv
        tapply Lentil.sf1_original'
        tsplit_ands
        · tclear * - h_ack_stale_when_eq
          tmonotone
          unveil_temporal
          obtain ⟨hgen, hmeas, hle, hbits⟩ := h
          subst hmeas
          rcases h_1 with ⟨v, hv, hsa, hra, hsi, hgi, hri, hsb, hrb, hdc, hac⟩ | ⟨hguard, hsa, hra, hsi, hgi, hri, hsb, hrb, hdc, hac⟩ | ⟨hne, hif⟩ | ⟨hne, hif⟩ | ⟨hsa, hra, hsi, hgi, hri, hsb, hrb, hdc, hac⟩ | ⟨x, hx, hsa, hra, hsi, hgi, hri, hsb, hrb, hdc, hac⟩ | ⟨x, hx, hsa, hra, hsi, hgi, hri, hsb, hrb, hdc, hac⟩ | ⟨hsa, hra, hsi, hgi, hri, hsb, hrb, hdc, hac⟩
          · -- GenerateData
            left
            simp only [← hri, ← hsb, ← hrb, ← hdc, ← hac, ← hgi]
            exact ⟨by omega, trivial, hle, hbits⟩
          · -- SenderSendData
            left
            simp only [← hri, ← hsb, ← hrb, ← hdc, ← hac, ← hgi]
            refine ⟨hgen, ?_, hle, hbits⟩
            rw [hbits]
            simp only [Append.append, List.append_eq]
            simp [abpMeasure, abpStale_same, List.countP_append]
          · -- SenderReceiveAck
            obtain ⟨a, rest, hd⟩ := List.exists_cons_of_ne_nil hne
            have ha : a ≠ s.senderBit := h_ack_stale_when_eq hbits a (by simp [hd])
            rw [hd] at hif
            simp only [List.head!_cons, List.tail_cons, ha, ↓reduceIte] at hif
            obtain ⟨hsa, hra, hsi, hgi, hri, hsb, hrb, hdc, hac⟩ := hif
            left
            simp only [← hri, ← hsb, ← hrb, ← hdc, ← hac, ← hgi, hd]
            refine ⟨hgen, ?_, hle, hbits⟩
            rw [hbits]
            simp [abpMeasure, abpStale_same]
          · -- ReceiverReceiveData
            obtain ⟨m, rest, hd⟩ := List.exists_cons_of_ne_nil hne
            rw [hd] at hif
            simp only [List.head!_cons, List.tail_cons] at hif
            by_cases hb : m.bit = s.receiverBit
            · simp only [hb, ↓reduceIte] at hif
              obtain ⟨hsa, hra, hsi, hgi, hri, hsb, hrb, hdc, hac⟩ := hif
              right
              by_cases hn : th.indexRank i < s.receiverI + 1
              · left
                rw [← hri]
                exact hn
              · right
                simp only [← hri, ← hsb, ← hrb, ← hdc, ← hac, ← hgi]
                refine abp_lex_intro _ _ (abp_lex_of_rank_lt ?_) hgen
                rw [hbits, abpRank_same, abpRank_flip]
                omega
            · simp only [hb, ↓reduceIte] at hif
              obtain ⟨hsa, hra, hsi, hgi, hri, hsb, hrb, hdc, hac⟩ := hif
              right
              right
              simp only [← hri, ← hsb, ← hrb, ← hdc, ← hac, ← hgi, hd]
              refine abp_lex_intro _ _ (abp_lex_of_stale_lt rfl ?_) hgen
              rw [hbits, abpStale_same, abpStale_same]
              simp [List.countP_cons, hb]
          · -- ReceiverSendAck
            left
            simp only [← hri, ← hsb, ← hrb, ← hdc, ← hac, ← hgi]
            refine ⟨hgen, ?_, hle, hbits⟩
            rw [hbits]
            simp [abpMeasure, abpStale_same]
          · -- DataMsgDrop
            have hle' : (s.dataChan.eraseIdx x).countP (fun m => m.bit != s.senderBit) ≤ s.dataChan.countP (fun m => m.bit != s.senderBit) := abp_countP_eraseIdx_le _ _ _
            rcases Nat.lt_or_eq_of_le hle' with hlt | heq
            · right
              right
              simp only [← hri, ← hsb, ← hrb, ← hdc, ← hac, ← hgi]
              refine abp_lex_intro _ _ (abp_lex_of_stale_lt rfl ?_) hgen
              rw [hbits] at hlt ⊢
              simpa [abpStale_same] using hlt
            · left
              simp only [← hri, ← hsb, ← hrb, ← hdc, ← hac, ← hgi]
              refine ⟨hgen, ?_, hle, hbits⟩
              rw [hbits] at heq ⊢
              simp [abpMeasure, abpStale_same, heq]
          · -- AckMsgDrop
            left
            simp only [← hri, ← hsb, ← hrb, ← hdc, ← hac, ← hgi]
            refine ⟨hgen, ?_, hle, hbits⟩
            rw [hbits]
            simp [abpMeasure, abpStale_same]
          · -- stutter
            left
            simp only [← hri, ← hsb, ← hrb, ← hdc, ← hac, ← hgi]
            exact ⟨hgen, trivial, hle, hbits⟩
        · tclear * -
          tmonotone
          unveil_temporal
          obtain ⟨hgen, hmeas, hle, hbits⟩ := h
          subst hmeas
          obtain ⟨hne, hif⟩ := h_2
          obtain ⟨m, rest, hd⟩ := List.exists_cons_of_ne_nil hne
          rw [hd] at hif
          simp only [List.head!_cons, List.tail_cons] at hif
          by_cases hb : m.bit = s.receiverBit
          · simp only [hb, ↓reduceIte] at hif
            obtain ⟨hsa, hra, hsi, hgi, hri, hsb, hrb, hdc, hac⟩ := hif
            by_cases hn : th.indexRank i < s.receiverI + 1
            · left
              rw [← hri]
              exact hn
            · right
              simp only [← hri, ← hsb, ← hrb, ← hdc, ← hac, ← hgi]
              refine abp_lex_intro _ _ (abp_lex_of_rank_lt ?_) hgen
              rw [hbits, abpRank_same, abpRank_flip]
              omega
          · simp only [hb, ↓reduceIte] at hif
            obtain ⟨hsa, hra, hsi, hgi, hri, hsb, hrb, hdc, hac⟩ := hif
            right
            simp only [← hri, ← hsb, ← hrb, ← hdc, ← hac, ← hgi, hd]
            refine abp_lex_intro _ _ (abp_lex_of_stale_lt rfl ?_) hgen
            rw [hbits, abpStale_same, abpStale_same]
            simp [List.countP_cons, hb]
        · tclear * - hWFsend h_sender_written_nonbot h_bits_eq_same_index
          ttoggle_goal_under_always
          tintro hP
          thave hEn : □ Enabled SenderSendData by
            tclear hWFsend
            tmonotone
            unveil_temporal
            obtain ⟨hgen, -, hle, hbits⟩ := hP
            have hsi := h_bits_eq_same_index hbits
            obtain ⟨-, -, hcomp⟩ := hass
            simp only [senderValue, id]
            apply h_sender_written_nonbot
            rw [hcomp]
            omega
          thave hEv : ◇ ⟨ SenderSendData ⟩ by
            trewrite [Lentil.wf_as_leads_to] at hWFsend
            tunfold Lentil.leads_to at hWFsend
            treplace hWFsend := Lentil.always_weaken hWFsend
            tapply hWFsend hEn
          tclear hWFsend
          tadvance hEv
          tapply Lentil.later_weaken_to_eventually
          tclear * - hEv
          unveil_temporal
          obtain ⟨-, -, -, -, -, -, -, -, hdc, -⟩ := hEv
          rw [← hdc]
          simp only [Append.append, List.append_eq]
          simp
      · tclear hSFrecv hWFsend hL hR hSplit
        trevert hNext hSFsack
        tapply Lentil.sf1_original'
        tsplit_ands
        · tclear * - h_data_all_current_when_ne
          tmonotone
          unveil_temporal
          obtain ⟨hgen, hmeas, hle, hbits⟩ := h
          subst hmeas
          have hrbv : s.receiverBit = !s.senderBit := by
            revert hbits
            cases s.senderBit <;> cases s.receiverBit <;> decide
          rcases h_1 with ⟨v, hv, hsa, hra, hsi, hgi, hri, hsb, hrb, hdc, hac⟩ | ⟨hguard, hsa, hra, hsi, hgi, hri, hsb, hrb, hdc, hac⟩ | ⟨hne, hif⟩ | ⟨hne, hif⟩ | ⟨hsa, hra, hsi, hgi, hri, hsb, hrb, hdc, hac⟩ | ⟨x, hx, hsa, hra, hsi, hgi, hri, hsb, hrb, hdc, hac⟩ | ⟨x, hx, hsa, hra, hsi, hgi, hri, hsb, hrb, hdc, hac⟩ | ⟨hsa, hra, hsi, hgi, hri, hsb, hrb, hdc, hac⟩
          · -- GenerateData
            left
            simp only [← hri, ← hsb, ← hrb, ← hdc, ← hac, ← hgi]
            exact ⟨by omega, trivial, hle, hbits⟩
          · -- SenderSendData
            left
            simp only [← hri, ← hsb, ← hrb, ← hdc, ← hac, ← hgi]
            refine ⟨hgen, ?_, hle, hbits⟩
            rw [hrbv]
            simp [abpMeasure, abpStale_flip]
          · -- SenderReceiveAck
            obtain ⟨a, rest, hd⟩ := List.exists_cons_of_ne_nil hne
            rw [hd] at hif
            simp only [List.head!_cons, List.tail_cons] at hif
            by_cases ha : a = s.senderBit
            · simp only [ha, ↓reduceIte] at hif
              obtain ⟨hsa, hra, hsi, hgi, hri, hsb, hrb, hdc, hac⟩ := hif
              right
              right
              simp only [← hri, ← hsb, ← hrb, ← hdc, ← hac, ← hgi, hd]
              refine abp_lex_intro _ _ (abp_lex_of_rank_lt ?_) hgen
              rw [hrbv, abpRank_same, abpRank_flip]
              omega
            · simp only [ha, ↓reduceIte] at hif
              obtain ⟨hsa, hra, hsi, hgi, hri, hsb, hrb, hdc, hac⟩ := hif
              right
              right
              simp only [← hri, ← hsb, ← hrb, ← hdc, ← hac, ← hgi, hd]
              refine abp_lex_intro _ _ (abp_lex_of_stale_lt rfl ?_) hgen
              rw [hrbv, abpStale_flip, abpStale_flip]
              simp [List.countP_cons, ha]
          · -- ReceiverReceiveData
            obtain ⟨m, rest, hd⟩ := List.exists_cons_of_ne_nil hne
            have hm : m.bit = s.senderBit := h_data_all_current_when_ne hbits m (by simp [hd])
            have hb : ¬ m.bit = s.receiverBit := by
              rw [hm]
              exact hbits
            rw [hd] at hif
            simp only [List.head!_cons, List.tail_cons, hb, ↓reduceIte] at hif
            obtain ⟨hsa, hra, hsi, hgi, hri, hsb, hrb, hdc, hac⟩ := hif
            left
            simp only [← hri, ← hsb, ← hrb, ← hdc, ← hac, ← hgi, hd]
            refine ⟨hgen, ?_, hle, hbits⟩
            rw [hrbv]
            simp [abpMeasure, abpStale_flip]
          · -- ReceiverSendAck
            left
            simp only [← hri, ← hsb, ← hrb, ← hdc, ← hac, ← hgi]
            refine ⟨hgen, ?_, hle, hbits⟩
            rw [hrbv]
            simp only [Append.append, List.append_eq]
            simp [abpMeasure, abpStale_flip, List.countP_append]
          · -- DataMsgDrop
            left
            simp only [← hri, ← hsb, ← hrb, ← hdc, ← hac, ← hgi]
            refine ⟨hgen, ?_, hle, hbits⟩
            rw [hrbv]
            simp [abpMeasure, abpStale_flip]
          · -- AckMsgDrop
            have hle' : (s.ackChan.eraseIdx x).countP (fun a => a != s.senderBit) ≤ s.ackChan.countP (fun a => a != s.senderBit) := abp_countP_eraseIdx_le _ _ _
            rcases Nat.lt_or_eq_of_le hle' with hlt | heq
            · right
              right
              simp only [← hri, ← hsb, ← hrb, ← hdc, ← hac, ← hgi]
              refine abp_lex_intro _ _ (abp_lex_of_stale_lt rfl ?_) hgen
              rw [hrbv, abpStale_flip, abpStale_flip]
              exact hlt
            · left
              simp only [← hri, ← hsb, ← hrb, ← hdc, ← hac, ← hgi]
              refine ⟨hgen, ?_, hle, hbits⟩
              rw [hrbv]
              simp [abpMeasure, abpStale_flip, heq]
          · -- stutter
            left
            simp only [← hri, ← hsb, ← hrb, ← hdc, ← hac, ← hgi]
            exact ⟨hgen, trivial, hle, hbits⟩
        · tclear * -
          tmonotone
          unveil_temporal
          obtain ⟨hgen, hmeas, hle, hbits⟩ := h
          subst hmeas
          have hrbv : s.receiverBit = !s.senderBit := by
            revert hbits
            cases s.senderBit <;> cases s.receiverBit <;> decide
          obtain ⟨hne, hif⟩ := h_2
          obtain ⟨a, rest, hd⟩ := List.exists_cons_of_ne_nil hne
          rw [hd] at hif
          simp only [List.head!_cons, List.tail_cons] at hif
          by_cases ha : a = s.senderBit
          · simp only [ha, ↓reduceIte] at hif
            obtain ⟨hsa, hra, hsi, hgi, hri, hsb, hrb, hdc, hac⟩ := hif
            right
            simp only [← hri, ← hsb, ← hrb, ← hdc, ← hac, ← hgi, hd]
            refine abp_lex_intro _ _ (abp_lex_of_rank_lt ?_) hgen
            rw [hrbv, abpRank_same, abpRank_flip]
            omega
          · simp only [ha, ↓reduceIte] at hif
            obtain ⟨hsa, hra, hsi, hgi, hri, hsb, hrb, hdc, hac⟩ := hif
            right
            simp only [← hri, ← hsb, ← hrb, ← hdc, ← hac, ← hgi, hd]
            refine abp_lex_intro _ _ (abp_lex_of_stale_lt rfl ?_) hgen
            rw [hrbv, abpStale_flip, abpStale_flip]
            simp [List.countP_cons, ha]
        · tclear * - hWFack
          ttoggle_goal_under_always
          tintro hP
          thave hEn : □ Enabled ReceiverSendAck by
            tclear hWFack
            tmonotone
            unveil_temporal
          thave hEv : ◇ ⟨ ReceiverSendAck ⟩ by
            trewrite [Lentil.wf_as_leads_to] at hWFack
            tunfold Lentil.leads_to at hWFack
            treplace hWFack := Lentil.always_weaken hWFack
            tapply hWFack hEn
          tclear hWFack
          tadvance hEv
          tapply Lentil.later_weaken_to_eventually
          tclear * - hEv
          unveil_temporal
          obtain ⟨-, -, -, -, -, -, -, -, hac⟩ := hEv
          rw [← hac]
          simp only [Append.append, List.append_eq]
          simp
    thave hCover : ⌜ indexRank i < senderGenI ⌝ ⇒ ∃ rc : Nat × Nat, ⌜ indexRank i < senderGenI ∧ abpMeasure (indexRank i) receiverI senderBit receiverBit dataChan ackChan = rc ⌝ by
      tclear * -
      tmonotone
      unveil_temporal
      grind
    tapply Lentil.leads_to_conseq_lhs hCover
    tapply Lentil.leads_to_exists_lhs' hLat

end IvyAlternatingBit
