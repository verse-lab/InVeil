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

-- lemma module abp_generic
section
theorem abp_always_leads_to_eventually {σ : Type} {P R E : Lentil.pred σ} :
    ((P ↝ R) ∧ ((R ∧ P) ⇒ E)) |-tl- (□ P ⇒ ◇ E) := by
  tstart hPR hRE
  ttoggle_goal_under_always
  tintro hP
  thave hPR' := Lentil.always_weaken hPR
  thave hP0 := Lentil.always_weaken hP
  tspecialize hPR' hP0
  thave hRP := Lentil.always_and_eventually ⟨hPR', hP⟩
  tmap hRP using hRE
  tassumption

theorem abp_step_or_weaken {σ : Type} {P N Q R : Lentil.pred σ} :
    ((P ∧ N) ⇒ ◯ (P ∨ Q)) |-tl- ((P ∧ N) ⇒ ◯ (P ∨ (R ∨ Q))) := by
  tstart h
  tmonotone
  tintro hPN
  tspecialize h hPN
  tclear hPN
  tmonotone
  trcases h with (hp | hq)
  · tleft
    tassumption
  · tright
    tright
    tassumption

theorem abp_head!_eq {α : Type} [Inhabited α] (l : List α) (h : l ≠ []) : l.head! = l[0]! := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => simp

theorem abp_length_pos {α : Type} (l : List α) (h : l ≠ []) : 0 < l.length :=
  List.length_pos_iff.mpr h

theorem abp_append_eq {α : Type} (a b : List α) : Append.append a b = a ++ b := rfl

theorem abp_bool_of_ne {a b : Bool} (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

theorem abp_not_of_ne {a b : Bool} (h : a ≠ b) : (!a) = b := by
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

-- The model's safety property `ReceiverValuesFromSender` is the same formula as
-- ABPReceiverValues: proven once, in one state, from it.
derive [ReceiverValuesFromSender] from [ABPReceiverValues]
set_option synthInstance.maxHeartbeats 0
#gen_spec

-- lemma module abp_stale
section
def abpStaleData {value : Type} (l : List (DataMessage value)) (b : Bool) : Nat :=
  l.countP (fun m => m.bit != b)

def abpStaleAck (l : List Bool) (b : Bool) : Nat :=
  l.countP (fun x => x != b)

theorem abpStaleData_tail_stale {value : Type} [Inhabited (DataMessage value)]
    (l : List (DataMessage value)) (b : Bool)
    (hne : l ≠ []) (hb : l.head!.bit ≠ b) : abpStaleData l.tail b + 1 = abpStaleData l b := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
    simp only [List.head!_cons] at hb
    simp [abpStaleData, List.countP_cons, hb]

theorem abpStaleData_tail_cur {value : Type} [Inhabited (DataMessage value)]
    (l : List (DataMessage value)) (b : Bool)
    (hne : l ≠ []) (hb : l.head!.bit = b) : abpStaleData l.tail b = abpStaleData l b := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
    simp only [List.head!_cons] at hb
    simp [abpStaleData, List.countP_cons, hb]

theorem abpStaleData_eraseIdx {value : Type} (l : List (DataMessage value)) (b : Bool) (i : Nat) :
    abpStaleData (l.eraseIdx i) b ≤ abpStaleData l b :=
  (List.eraseIdx_sublist l i).countP_le

theorem abpStaleData_append_cur {value : Type} (l : List (DataMessage value)) (b : Bool)
    (m : DataMessage value) (hm : m.bit = b) :
    abpStaleData (Append.append l [m]) b = abpStaleData l b := by
  simp only [abpStaleData]
  rw [show Append.append l [m] = l ++ [m] from rfl]
  simp [hm]

theorem abpStaleAck_tail_stale (l : List Bool) (b : Bool) (hne : l ≠ []) (hb : l.head! ≠ b) :
    abpStaleAck l.tail b + 1 = abpStaleAck l b := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
    simp only [List.head!_cons] at hb
    simp [abpStaleAck, List.countP_cons, hb]

theorem abpStaleAck_tail_cur (l : List Bool) (b : Bool) (hne : l ≠ []) (hb : l.head! = b) :
    abpStaleAck l.tail b = abpStaleAck l b := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
    simp only [List.head!_cons] at hb
    simp [abpStaleAck, List.countP_cons, hb]

theorem abpStaleAck_eraseIdx (l : List Bool) (b : Bool) (i : Nat) :
    abpStaleAck (l.eraseIdx i) b ≤ abpStaleAck l b :=
  (List.eraseIdx_sublist l i).countP_le

theorem abpStaleAck_append_cur (l : List Bool) (b x : Bool) (hx : x = b) :
    abpStaleAck (Append.append l [x]) b = abpStaleAck l b := by
  simp only [abpStaleAck]
  rw [show Append.append l [x] = l ++ [x] from rfl]
  simp [hx]
end

set_option maxHeartbeats 100000000 in
set_option veil.smt.trust false in
prove_temporal_by [DataDelivery]
  set_option maxHeartbeats 100000000 in
  set_option veil.temporal.moduleAtoms true in
    tintro hFair i
    trcases hFair with ⟨hWS, hWA, hSR, hSA⟩
    -- Phase A (senderBit = receiverBit, receiverI = n): stale data messages (bit ≠ senderBit) are counted by k.
    thave hA1 : ∀ r n k : Nat, (⌜ senderBit = receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleData dataChan senderBit = k ⌝ ∧ ⟨ NextStep ⟩) ⇒ ◯ (⌜ senderBit = receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleData dataChan senderBit = k ⌝ ∨ (⌜ n < receiverI ∧ r < senderGenI ⌝ ∨ ∃ d, ⌞ d < k ⌟ ∧ ⌜ senderBit = receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleData dataChan senderBit = d ⌝)) by
      tclear * - hInv
      tintro r n k
      tmonotone
      unveil_temporal
      obtain ⟨-, hSA, hRA, -, hDNB, hDC, hAi, hAo, hAa, hBi, hBd, hBo⟩ := hInv
      clear hSA hRA hDNB hDC hAo hBi hBd hBo
      simp -failIfUnchanged only [ExistsAndEq.existsAndEq] at *
      rcases h_1 with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
      all_goals grind [abp_head!_eq, abp_length_pos, abpStaleData_append_cur, abpStaleData_tail_stale, abpStaleData_tail_cur, abpStaleData_eraseIdx]
    thave hA2 : ∀ r n k : Nat, (⌜ senderBit = receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleData dataChan senderBit = k ⌝ ∧ ⟨ NextStep ⟩ ∧ ⟨ ReceiverReceiveData ⟩) ⇒ ◯ (⌜ n < receiverI ∧ r < senderGenI ⌝ ∨ ∃ d, ⌞ d < k ⌟ ∧ ⌜ senderBit = receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleData dataChan senderBit = d ⌝) by
      tclear * -
      tintro r n k
      tmonotone
      unveil_temporal
      simp -failIfUnchanged only [ExistsAndEq.existsAndEq] at *
      grind [abpStaleData_tail_stale, abpStaleData_tail_cur]
    thave hA3 : ∀ r n k : Nat, (⌜ senderBit = receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleData dataChan senderBit = k ⌝ ∧ ⟨ NextStep ⟩ ∧ ⟨ SenderSendData ⟩) ⇒ ◯ (⌜ dataChan ≠ [] ⌝ ∨ (⌜ n < receiverI ∧ r < senderGenI ⌝ ∨ ∃ d, ⌞ d < k ⌟ ∧ ⌜ senderBit = receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleData dataChan senderBit = d ⌝)) by
      tclear * -
      tintro r n k
      tmonotone
      unveil_temporal
      simp -failIfUnchanged only [ExistsAndEq.existsAndEq] at *
      grind [abp_append_eq, List.concat_ne_nil]
    thave hA4 : ∀ r n k : Nat, ⌜ senderBit = receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleData dataChan senderBit = k ⌝ ⇒ Enabled SenderSendData by
      tclear * - hInv
      tintro r n k
      tmonotone
      unveil_temporal
      obtain ⟨hsb, hrI, hnr, hrg, hk⟩ := h
      obtain ⟨-, hSA, -, -, -, -, hAi, -⟩ := hInv
      have hsI := hAi hsb
      show ¬ s.senderArray (th.indexAt s.senderI) = th.Bot
      exact (hSA (th.indexAt s.senderI)).mpr (by rw [hass.2.2]; omega)
    thave hA5 : ∀ r n k : Nat, ((⌜ dataChan ≠ [] ⌝ ∨ (⌜ n < receiverI ∧ r < senderGenI ⌝ ∨ ∃ d, ⌞ d < k ⌟ ∧ ⌜ senderBit = receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleData dataChan senderBit = d ⌝)) ∧ ⌜ senderBit = receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleData dataChan senderBit = k ⌝) ⇒ Enabled ReceiverReceiveData by
      tclear * -
      tintro r n k
      tmonotone
      unveil_temporal
      simp -failIfUnchanged only [ExistsAndEq.existsAndEq] at *
      grind
    -- Phase A progress: SF1 on ReceiverReceiveData, its enabledness from WF1 on SenderSendData; descent on k.
    thave hProgA : ∀ r n k : Nat, ⌜ senderBit = receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleData dataChan senderBit = k ⌝ ↝ ⌜ n < receiverI ∧ r < senderGenI ⌝ by
      tintro r n
      tapply Lentil.leads_to_lattice (show WellFounded (· < ·) from Nat.lt_wfRel.wf)
      tintro k
      thave hE : ⌜ senderBit = receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleData dataChan senderBit = k ⌝ ↝ (⌜ dataChan ≠ [] ⌝ ∨ (⌜ n < receiverI ∧ r < senderGenI ⌝ ∨ ∃ d, ⌞ d < k ⌟ ∧ ⌜ senderBit = receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleData dataChan senderBit = d ⌝)) by
        trevert hNext hWS
        tapply Lentil.wf1_original'
        tsplit_ands
        · thave h := hA1 r n k
          tapply abp_step_or_weaken h
        · thave h := hA3 r n k
          tassumption
        · thave h := hA4 r n k
          tassumption
      thave h5 := hA5 r n k
      trevert hNext hSR
      tapply Lentil.sf1_original'
      tsplit_ands
      · thave h := hA1 r n k
        tassumption
      · thave h := hA2 r n k
        tassumption
      · tapply abp_always_leads_to_eventually ⟨hE, h5⟩
    -- Phase B (senderBit ≠ receiverBit, receiverI = n): stale acks (≠ senderBit) are counted by k.
    thave hB1 : ∀ r n k : Nat, (⌜ senderBit ≠ receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleAck ackChan senderBit = k ⌝ ∧ ⟨ NextStep ⟩) ⇒ ◯ (⌜ senderBit ≠ receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleAck ackChan senderBit = k ⌝ ∨ (⌜ senderBit = receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ⌝ ∨ ∃ d, ⌞ d < k ⌟ ∧ ⌜ senderBit ≠ receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleAck ackChan senderBit = d ⌝)) by
      tclear * - hInv
      tintro r n k
      tmonotone
      unveil_temporal
      obtain ⟨-, hSA, hRA, -, hDNB, hDC, hAi, hAo, hAa, hBi, hBd, hBo⟩ := hInv
      clear hSA hRA hDNB hDC hAi hAo hAa hBi hBo
      have hnb := abp_bool_of_ne h.1
      have hnb2 := abp_not_of_ne h.1
      simp -failIfUnchanged only [ExistsAndEq.existsAndEq] at *
      rcases h_1 with h1 | h1 | ⟨hne, hif⟩ | h1 | h1 | h1 | h1 | h1
      · grind [abp_head!_eq, abp_length_pos, abpStaleAck_append_cur, abpStaleAck_tail_stale, abpStaleAck_tail_cur, abpStaleAck_eraseIdx]
      · grind [abp_head!_eq, abp_length_pos, abpStaleAck_append_cur, abpStaleAck_tail_stale, abpStaleAck_tail_cur, abpStaleAck_eraseIdx]
      · by_cases hc : List.head! s.ackChan = s.senderBit
        · rw [if_pos hc] at hif
          grind [abp_head!_eq, abp_length_pos, abpStaleAck_append_cur, abpStaleAck_tail_stale, abpStaleAck_tail_cur, abpStaleAck_eraseIdx]
        · rw [if_neg hc] at hif
          grind [abp_head!_eq, abp_length_pos, abpStaleAck_append_cur, abpStaleAck_tail_stale, abpStaleAck_tail_cur, abpStaleAck_eraseIdx]
      · grind [abp_head!_eq, abp_length_pos, abpStaleAck_append_cur, abpStaleAck_tail_stale, abpStaleAck_tail_cur, abpStaleAck_eraseIdx]
      · grind [abp_head!_eq, abp_length_pos, abpStaleAck_append_cur, abpStaleAck_tail_stale, abpStaleAck_tail_cur, abpStaleAck_eraseIdx]
      · grind [abp_head!_eq, abp_length_pos, abpStaleAck_append_cur, abpStaleAck_tail_stale, abpStaleAck_tail_cur, abpStaleAck_eraseIdx]
      · grind [abp_head!_eq, abp_length_pos, abpStaleAck_append_cur, abpStaleAck_tail_stale, abpStaleAck_tail_cur, abpStaleAck_eraseIdx]
      · grind [abp_head!_eq, abp_length_pos, abpStaleAck_append_cur, abpStaleAck_tail_stale, abpStaleAck_tail_cur, abpStaleAck_eraseIdx]
    thave hB2 : ∀ r n k : Nat, (⌜ senderBit ≠ receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleAck ackChan senderBit = k ⌝ ∧ ⟨ NextStep ⟩ ∧ ⟨ SenderReceiveAck ⟩) ⇒ ◯ (⌜ senderBit = receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ⌝ ∨ ∃ d, ⌞ d < k ⌟ ∧ ⌜ senderBit ≠ receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleAck ackChan senderBit = d ⌝) by
      tclear * -
      tintro r n k
      tmonotone
      unveil_temporal
      have hnb := abp_bool_of_ne h.1
      have hnb2 := abp_not_of_ne h.1
      simp -failIfUnchanged only [ExistsAndEq.existsAndEq] at *
      grind [abpStaleAck_tail_stale, abpStaleAck_tail_cur]
    thave hB3 : ∀ r n k : Nat, (⌜ senderBit ≠ receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleAck ackChan senderBit = k ⌝ ∧ ⟨ NextStep ⟩ ∧ ⟨ ReceiverSendAck ⟩) ⇒ ◯ (⌜ ackChan ≠ [] ⌝ ∨ (⌜ senderBit = receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ⌝ ∨ ∃ d, ⌞ d < k ⌟ ∧ ⌜ senderBit ≠ receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleAck ackChan senderBit = d ⌝)) by
      tclear * -
      tintro r n k
      tmonotone
      unveil_temporal
      simp -failIfUnchanged only [ExistsAndEq.existsAndEq] at *
      grind [abp_append_eq, List.concat_ne_nil]
    thave hB4 : ∀ r n k : Nat, ⌜ senderBit ≠ receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleAck ackChan senderBit = k ⌝ ⇒ Enabled ReceiverSendAck by
      tclear * -
      tintro r n k
      tmonotone
      unveil_temporal
    thave hB5 : ∀ r n k : Nat, ((⌜ ackChan ≠ [] ⌝ ∨ (⌜ senderBit = receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ⌝ ∨ ∃ d, ⌞ d < k ⌟ ∧ ⌜ senderBit ≠ receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleAck ackChan senderBit = d ⌝)) ∧ ⌜ senderBit ≠ receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleAck ackChan senderBit = k ⌝) ⇒ Enabled SenderReceiveAck by
      tclear * -
      tintro r n k
      tmonotone
      unveil_temporal
      simp -failIfUnchanged only [ExistsAndEq.existsAndEq] at *
      grind
    -- Phase B progress: SF1 on SenderReceiveAck, its enabledness from WF1 on ReceiverSendAck; descent on k.
    thave hProgB : ∀ r n k : Nat, ⌜ senderBit ≠ receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleAck ackChan senderBit = k ⌝ ↝ ⌜ senderBit = receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ⌝ by
      tintro r n
      tapply Lentil.leads_to_lattice (show WellFounded (· < ·) from Nat.lt_wfRel.wf)
      tintro k
      thave hE : ⌜ senderBit ≠ receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleAck ackChan senderBit = k ⌝ ↝ (⌜ ackChan ≠ [] ⌝ ∨ (⌜ senderBit = receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ⌝ ∨ ∃ d, ⌞ d < k ⌟ ∧ ⌜ senderBit ≠ receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleAck ackChan senderBit = d ⌝)) by
        trevert hNext hWA
        tapply Lentil.wf1_original'
        tsplit_ands
        · thave h := hB1 r n k
          tapply abp_step_or_weaken h
        · thave h := hB3 r n k
          tassumption
        · thave h := hB4 r n k
          tassumption
      thave h5 := hB5 r n k
      trevert hNext hSA
      tapply Lentil.sf1_original'
      tsplit_ands
      · thave h := hB1 r n k
        tassumption
      · thave h := hB2 r n k
        tassumption
      · tapply abp_always_leads_to_eventually ⟨hE, h5⟩
    -- One receiver step: from receiverI = n ≤ r < senderGenI, receiverI grows.
    thave hStep : ∀ r n : Nat, ⌜ receiverI = n ∧ n ≤ r ∧ r < senderGenI ⌝ ↝ ⌜ n < receiverI ∧ r < senderGenI ⌝ by
      tintro r n
      thave hSplit : ⌜ receiverI = n ∧ n ≤ r ∧ r < senderGenI ⌝ ⇒ ((∃ k, ⌜ senderBit = receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleData dataChan senderBit = k ⌝) ∨ (∃ k, ⌜ senderBit ≠ receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleAck ackChan senderBit = k ⌝)) by
        tclear * -
        tmonotone
        unveil_temporal
        simp -failIfUnchanged only [ExistsAndEq.existsAndEq] at *
        grind
      thave hAex : (∃ k, ⌜ senderBit = receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleData dataChan senderBit = k ⌝) ↝ ⌜ n < receiverI ∧ r < senderGenI ⌝ by
        thave h := hProgA r n
        tapply Lentil.leads_to_exists_lhs' h
      thave hBex : (∃ k, ⌜ senderBit ≠ receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleAck ackChan senderBit = k ⌝) ↝ ⌜ senderBit = receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ⌝ by
        thave h := hProgB r n
        tapply Lentil.leads_to_exists_lhs' h
      thave hGB : ⌜ senderBit = receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ⌝ ⇒ (∃ k, ⌜ senderBit = receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleData dataChan senderBit = k ⌝) by
        tclear * -
        tmonotone
        unveil_temporal
        simp -failIfUnchanged only [ExistsAndEq.existsAndEq] at *
        grind
      thave hGBA : ⌜ senderBit = receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ⌝ ↝ ⌜ n < receiverI ∧ r < senderGenI ⌝ by
        tapply Lentil.leads_to_conseq_lhs hGB hAex
      thave hBA : (∃ k, ⌜ senderBit ≠ receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleAck ackChan senderBit = k ⌝) ↝ ⌜ n < receiverI ∧ r < senderGenI ⌝ by
        tapply Lentil.leads_to_trans hBex hGBA
      thave hOr : ((∃ k, ⌜ senderBit = receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleData dataChan senderBit = k ⌝) ∨ (∃ k, ⌜ senderBit ≠ receiverBit ∧ receiverI = n ∧ n ≤ r ∧ r < senderGenI ∧ abpStaleAck ackChan senderBit = k ⌝)) ↝ ⌜ n < receiverI ∧ r < senderGenI ⌝ by
        tapply Lentil.leads_to_or_lhs' hAex hBA
      tapply Lentil.leads_to_conseq_lhs hSplit hOr
    -- Descent on the distance c = r - receiverI.
    thave hOuter : ∀ r c : Nat, ⌜ receiverI + c = r ∧ r < senderGenI ⌝ ↝ ⌜ r < receiverI ⌝ by
      tintro r
      tapply Lentil.leads_to_lattice (show WellFounded (· < ·) from Nat.lt_wfRel.wf)
      tintro c
      thave h1 : ⌜ receiverI + c = r ∧ r < senderGenI ⌝ ⇒ ⌜ receiverI = r - c ∧ r - c ≤ r ∧ r < senderGenI ⌝ by
        tclear * -
        tmonotone
        unveil_temporal
        all_goals omega
      thave h2 : ⌜ r - c < receiverI ∧ r < senderGenI ⌝ ⇒ (⌜ r < receiverI ⌝ ∨ ∃ d, ⌞ d < c ⌟ ∧ ⌜ receiverI + d = r ∧ r < senderGenI ⌝) by
        tclear * -
        tmonotone
        unveil_temporal
        obtain ⟨hc1, hc2⟩ := h
        by_cases hlt : r < s.receiverI
        · exact Or.inl hlt
        · exact Or.inr ⟨r - s.receiverI, by omega, by omega, hc2⟩
      thave h3 := hStep r (r - c)
      tapply Lentil.leads_to_conseq h1 h2 h3
    -- From the premise (senderArray i ≠ Bot, i.e. indexRank i < senderGenI) to a stage of the descent.
    thave hFinal : ⌜ senderArray i ≠ Bot ⌝ ⇒ (⌜ indexRank i < receiverI ⌝ ∨ ∃ c, ⌜ receiverI + c = indexRank i ∧ indexRank i < senderGenI ⌝) by
      tclear * - hInv
      tmonotone
      unveil_temporal
      obtain ⟨-, hSA, -⟩ := hInv
      have hlt := (hSA i).mp h
      by_cases hc : th.indexRank i < s.receiverI
      · exact Or.inl hc
      · exact Or.inr ⟨th.indexRank i - s.receiverI, by omega, hlt⟩
    thave hTarget : ⌜ indexRank i < receiverI ⌝ ⇒ ⌜ receiverArray i ≠ Bot ⌝ by
      tclear * - hInv
      tmonotone
      unveil_temporal
      obtain ⟨-, -, hRA, -⟩ := hInv
      exact (hRA i).mpr h
    thave hO := hOuter ((readFrom th).indexRank i)
    thave hO2 : (∃ c, ⌜ receiverI + c = indexRank i ∧ indexRank i < senderGenI ⌝) ↝ ⌜ indexRank i < receiverI ⌝ by
      tapply Lentil.leads_to_exists_lhs' hO
    thave hRefl : ⌜ indexRank i < receiverI ⌝ ↝ ⌜ indexRank i < receiverI ⌝ by
      tapply Lentil.leads_to_refl
    thave hO3 : (⌜ indexRank i < receiverI ⌝ ∨ ∃ c, ⌜ receiverI + c = indexRank i ∧ indexRank i < senderGenI ⌝) ↝ ⌜ indexRank i < receiverI ⌝ by
      tapply Lentil.leads_to_or_lhs' hRefl hO2
    tapply Lentil.leads_to_conseq hFinal hTarget hO3

end IvyAlternatingBit
