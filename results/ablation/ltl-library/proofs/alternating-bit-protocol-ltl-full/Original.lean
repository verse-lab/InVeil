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

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem initializer_ABPDataCur (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (index : Type) [index_dec_eq : DecidableEq.{1} index]
    [index_inhabited : Inhabited.{1} index] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value index) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Assumptions ρ value value_dec_eq value_inhabited index index_dec_eq index_inhabited ρ_sub) (fun _ _ => True)
      (@ABPDataCur ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub) := by
  unveil_named []

@[veil]
theorem initializer_ABPDataNonBot (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (index : Type) [index_dec_eq : DecidableEq.{1} index]
    [index_inhabited : Inhabited.{1} index] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value index) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Assumptions ρ value value_dec_eq value_inhabited index index_dec_eq index_inhabited ρ_sub) (fun _ _ => True)
      (@ABPDataNonBot ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful
        σ_sub ρ_sub) := by
  unveil_named []

@[veil]
theorem initializer_ABPPhaseA_ackNoCur (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (index : Type) [index_dec_eq : DecidableEq.{1} index]
    [index_inhabited : Inhabited.{1} index] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value index) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Assumptions ρ value value_dec_eq value_inhabited index index_dec_eq index_inhabited ρ_sub) (fun _ _ => True)
      (@ABPPhaseA_ackNoCur ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named []

@[veil]
theorem SenderSendData_ABPDataNonBot (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (index : Type) [index_dec_eq : DecidableEq.{1} index]
    [index_inhabited : Inhabited.{1} index] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value index) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@SenderSendData.ext ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ value value_dec_eq value_inhabited index index_dec_eq index_inhabited ρ_sub)
      (@Invariants ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub)
      (@ABPDataNonBot ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful
        σ_sub ρ_sub) := by
  unveil_named [ABPDataNonBot]
  intro hg i hi
  rw [List.getElem?_append]
  split
  · exact h_ABPDataNonBot i ‹_›
  · have : i = st.dataChan.length := by omega
    subst this
    simpa using hg

@[veil]
theorem SenderSendData_ABPDataCur (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (index : Type) [index_dec_eq : DecidableEq.{1} index]
    [index_inhabited : Inhabited.{1} index] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value index) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@SenderSendData.ext ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ value value_dec_eq value_inhabited index index_dec_eq index_inhabited ρ_sub)
      (@Invariants ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub)
      (@ABPDataCur ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub) := by
  unveil_named [ABPDataCur]
  intro hg k hk
  by_cases h : k < st.dataChan.length
  · rw [List.getElem?_append_left h]
    exact h_ABPDataCur k h
  · have : k = st.dataChan.length := by omega
    subst this
    simp [List.getElem?_concat_length]

@[veil]
theorem SenderSendData_ABPPhaseA_dataOrd (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (index : Type) [index_dec_eq : DecidableEq.{1} index]
    [index_inhabited : Inhabited.{1} index] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value index) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@SenderSendData.ext ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ value value_dec_eq value_inhabited index index_dec_eq index_inhabited ρ_sub)
      (@Invariants ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub)
      (@ABPPhaseA_dataOrd ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful
        σ_sub ρ_sub) := by
  unveil_named [ABPPhaseA_dataOrd]
  intro hg hph p hp q hq hpq hbp
  by_cases h : q < st.dataChan.length
  · have hp' : p < st.dataChan.length := by omega
    rw [List.getElem?_append_left h]
    rw [List.getElem?_append_left hp'] at hbp
    exact h_ABPPhaseA_dataOrd hph p hp' q h hpq hbp
  · have : q = st.dataChan.length := by omega
    subst this
    simp [List.getElem?_concat_length]

@[veil]
theorem SenderSendData_ABPPhaseB_dataAllCur (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (index : Type) [index_dec_eq : DecidableEq.{1} index]
    [index_inhabited : Inhabited.{1} index] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value index) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@SenderSendData.ext ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ value value_dec_eq value_inhabited index index_dec_eq index_inhabited ρ_sub)
      (@Invariants ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub)
      (@ABPPhaseB_dataAllCur ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ABPPhaseB_dataAllCur]
  intro hg hph k hk
  by_cases h : k < st.dataChan.length
  · rw [List.getElem?_append_left h]
    exact h_ABPPhaseB_dataAllCur hph k h
  · have : k = st.dataChan.length := by omega
    subst this
    simp [List.getElem?_concat_length]

@[veil]
theorem ReceiverReceiveData_ABPDataNonBot (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (index : Type) [index_dec_eq : DecidableEq.{1} index]
    [index_inhabited : Inhabited.{1} index] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value index) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@ReceiverReceiveData.ext ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ value value_dec_eq value_inhabited index index_dec_eq index_inhabited ρ_sub)
      (@Invariants ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub)
      (@ABPDataNonBot ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful
        σ_sub ρ_sub) := by
  unveil_named [ABPDataNonBot]
  intro hne k hk
  exact h_ABPDataNonBot (k+1) (by omega)

@[veil]
theorem ReceiverReceiveData_ABPDataCur (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (index : Type) [index_dec_eq : DecidableEq.{1} index]
    [index_inhabited : Inhabited.{1} index] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value index) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@ReceiverReceiveData.ext ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ value value_dec_eq value_inhabited index index_dec_eq index_inhabited ρ_sub)
      (@Invariants ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub)
      (@ABPDataCur ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub) := by
  unveil_named [ABPDataCur]
  intro hne k hk hb
  exact h_ABPDataCur (k+1) (by omega) hb

@[veil]
theorem ReceiverSendAck_ABPPhaseA_ackNoCur (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (index : Type) [index_dec_eq : DecidableEq.{1} index]
    [index_inhabited : Inhabited.{1} index] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value index) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@ReceiverSendAck.ext ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ value value_dec_eq value_inhabited index index_dec_eq index_inhabited ρ_sub)
      (@Invariants ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub)
      (@ABPPhaseA_ackNoCur ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ABPPhaseA_ackNoCur]
  intro hph k hk
  by_cases h : k < st.ackChan.length
  · rw [List.getElem?_append_left h]
    exact h_ABPPhaseA_ackNoCur hph k h
  · have : k = st.ackChan.length := by omega
    subst this
    simp [List.getElem?_concat_length, hph]

@[veil]
theorem ReceiverSendAck_ABPPhaseB_ackOrd (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (index : Type) [index_dec_eq : DecidableEq.{1} index]
    [index_inhabited : Inhabited.{1} index] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value index) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@ReceiverSendAck.ext ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ value value_dec_eq value_inhabited index index_dec_eq index_inhabited ρ_sub)
      (@Invariants ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub)
      (@ABPPhaseB_ackOrd ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful
        σ_sub ρ_sub) := by
  unveil_named [ABPPhaseB_ackOrd]
  intro hph p hp q hq hpq hbp
  by_cases h : q < st.ackChan.length
  · have hp' : p < st.ackChan.length := by omega
    rw [List.getElem?_append_left h]
    rw [List.getElem?_append_left hp'] at hbp
    exact h_ABPPhaseB_ackOrd hph p hp' q h hpq hbp
  · have : q = st.ackChan.length := by omega
    subst this
    simp only [List.getElem?_concat_length, Option.getD_some]
    cases hs : st.senderBit <;> cases hr : st.receiverBit <;> simp_all

@[veil]
theorem DataMsgDrop_ABPDataNonBot (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (index : Type) [index_dec_eq : DecidableEq.{1} index]
    [index_inhabited : Inhabited.{1} index] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value index) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@DataMsgDrop.ext ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Assumptions ρ value value_dec_eq value_inhabited index index_dec_eq index_inhabited ρ_sub)
      (@Invariants ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub)
      (@ABPDataNonBot ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful
        σ_sub ρ_sub) := by
  unveil_named [ABPDataNonBot]
  intro hi0 k hk
  have hlen := List.length_eraseIdx_of_lt hi0
  by_cases hk' : k < i
  · rw [List.getElem?_eraseIdx_of_lt hk']
    exact h_ABPDataNonBot k (by omega)
  · rw [List.getElem?_eraseIdx_of_ge (by omega)]
    exact h_ABPDataNonBot (k+1) (by omega)

@[veil]
theorem DataMsgDrop_ABPDataCur (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (index : Type) [index_dec_eq : DecidableEq.{1} index]
    [index_inhabited : Inhabited.{1} index] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value index) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@DataMsgDrop.ext ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Assumptions ρ value value_dec_eq value_inhabited index index_dec_eq index_inhabited ρ_sub)
      (@Invariants ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub)
      (@ABPDataCur ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub) := by
  unveil_named [ABPDataCur]
  intro hi0 k hk hb
  have hlen := List.length_eraseIdx_of_lt hi0
  by_cases hk' : k < i
  · rw [List.getElem?_eraseIdx_of_lt hk'] at hb ⊢
    exact h_ABPDataCur k (by omega) hb
  · rw [List.getElem?_eraseIdx_of_ge (by omega)] at hb ⊢
    exact h_ABPDataCur (k+1) (by omega) hb

@[veil]
theorem DataMsgDrop_ABPPhaseA_dataOrd (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (index : Type) [index_dec_eq : DecidableEq.{1} index]
    [index_inhabited : Inhabited.{1} index] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value index) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@DataMsgDrop.ext ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Assumptions ρ value value_dec_eq value_inhabited index index_dec_eq index_inhabited ρ_sub)
      (@Invariants ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub)
      (@ABPPhaseA_dataOrd ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful
        σ_sub ρ_sub) := by
  unveil_named [ABPPhaseA_dataOrd]
  intro hi0 hph a ha b hb hab hba
  have hlen := List.length_eraseIdx_of_lt hi0
  by_cases ha' : a < i
  · rw [List.getElem?_eraseIdx_of_lt ha'] at hba
    by_cases hb' : b < i
    · rw [List.getElem?_eraseIdx_of_lt hb']
      exact h_ABPPhaseA_dataOrd hph a (by omega) b (by omega) hab hba
    · rw [List.getElem?_eraseIdx_of_ge (by omega)]
      exact h_ABPPhaseA_dataOrd hph a (by omega) (b+1) (by omega) (by omega) hba
  · rw [List.getElem?_eraseIdx_of_ge (by omega)] at hba
    rw [List.getElem?_eraseIdx_of_ge (by omega)]
    exact h_ABPPhaseA_dataOrd hph (a+1) (by omega) (b+1) (by omega) (by omega) hba

@[veil]
theorem DataMsgDrop_ABPPhaseB_dataAllCur (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (index : Type) [index_dec_eq : DecidableEq.{1} index]
    [index_inhabited : Inhabited.{1} index] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value index) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@DataMsgDrop.ext ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Assumptions ρ value value_dec_eq value_inhabited index index_dec_eq index_inhabited ρ_sub)
      (@Invariants ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub)
      (@ABPPhaseB_dataAllCur ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ABPPhaseB_dataAllCur]
  intro hi0 hph k hk
  have hlen := List.length_eraseIdx_of_lt hi0
  by_cases hk' : k < i
  · rw [List.getElem?_eraseIdx_of_lt hk']
    exact h_ABPPhaseB_dataAllCur hph k (by omega)
  · rw [List.getElem?_eraseIdx_of_ge (by omega)]
    exact h_ABPPhaseB_dataAllCur hph (k+1) (by omega)

@[veil]
theorem AckMsgDrop_ABPPhaseA_ackNoCur (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (index : Type) [index_dec_eq : DecidableEq.{1} index]
    [index_inhabited : Inhabited.{1} index] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value index) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@AckMsgDrop.ext ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Assumptions ρ value value_dec_eq value_inhabited index index_dec_eq index_inhabited ρ_sub)
      (@Invariants ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub)
      (@ABPPhaseA_ackNoCur ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ABPPhaseA_ackNoCur]
  intro hi0 hph k hk
  have hlen := List.length_eraseIdx_of_lt hi0
  by_cases hk' : k < i
  · rw [List.getElem?_eraseIdx_of_lt hk']
    exact h_ABPPhaseA_ackNoCur hph k (by omega)
  · rw [List.getElem?_eraseIdx_of_ge (by omega)]
    exact h_ABPPhaseA_ackNoCur hph (k+1) (by omega)

@[veil]
theorem AckMsgDrop_ABPPhaseB_ackOrd (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (index : Type) [index_dec_eq : DecidableEq.{1} index]
    [index_inhabited : Inhabited.{1} index] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value index) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@AckMsgDrop.ext ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful
        σ_sub ρ_sub)
      (@Assumptions ρ value value_dec_eq value_inhabited index index_dec_eq index_inhabited ρ_sub)
      (@Invariants ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub)
      (@ABPPhaseB_ackOrd ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful
        σ_sub ρ_sub) := by
  unveil_named [ABPPhaseB_ackOrd]
  intro hi0 hph a ha b hb hab hba
  have hlen := List.length_eraseIdx_of_lt hi0
  by_cases ha' : a < i
  · rw [List.getElem?_eraseIdx_of_lt ha'] at hba
    by_cases hb' : b < i
    · rw [List.getElem?_eraseIdx_of_lt hb']
      exact h_ABPPhaseB_ackOrd hph a (by omega) b (by omega) hab hba
    · rw [List.getElem?_eraseIdx_of_ge (by omega)]
      exact h_ABPPhaseB_ackOrd hph a (by omega) (b+1) (by omega) (by omega) hba
  · rw [List.getElem?_eraseIdx_of_ge (by omega)] at hba
    rw [List.getElem?_eraseIdx_of_ge (by omega)]
    exact h_ABPPhaseB_ackOrd hph (a+1) (by omega) (b+1) (by omega) (by omega) hba

@[veil]
theorem SenderReceiveAck_ABPPhaseB_index (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (index : Type) [index_dec_eq : DecidableEq.{1} index]
    [index_inhabited : Inhabited.{1} index] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value index) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@SenderReceiveAck.ext ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ value value_dec_eq value_inhabited index index_dec_eq index_inhabited ρ_sub)
      (@Invariants ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub)
      (@ABPPhaseB_index ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful
        σ_sub ρ_sub) := by
  unveil_named [ABPPhaseB_index, ABPPhaseA_ackNoCur]
  intro hne
  split
  · rename_i ha
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.head!_cons] at ha
    intro hA
    have := h_ABPPhaseA_ackNoCur hA 0 (by simp)
    simp [ha] at this
  · intro hB
    exact h_ABPPhaseB_index hB

@[veil]
theorem SenderReceiveAck_ABPDataCur (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (index : Type) [index_dec_eq : DecidableEq.{1} index]
    [index_inhabited : Inhabited.{1} index] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value index) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@SenderReceiveAck.ext ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ value value_dec_eq value_inhabited index index_dec_eq index_inhabited ρ_sub)
      (@Invariants ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub)
      (@ABPDataCur ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub) := by
  unveil_named [ABPDataCur, ABPPhaseA_ackNoCur, ABPPhaseB_dataAllCur]
  intro hne
  split
  · rename_i ha
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.head!_cons] at ha
    have hB : ¬ st.senderBit = st.receiverBit := by
      intro hA
      have := h_ABPPhaseA_ackNoCur hA 0 (by simp)
      simp [ha] at this
    intro k hk hb
    have := h_ABPPhaseB_dataAllCur hB k hk
    rw [this] at hb
    simp at hb
  · exact h_ABPDataCur

@[veil]
theorem SenderReceiveAck_ABPPhaseA_ackNoCur (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (index : Type) [index_dec_eq : DecidableEq.{1} index]
    [index_inhabited : Inhabited.{1} index] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value index) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@SenderReceiveAck.ext ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ value value_dec_eq value_inhabited index index_dec_eq index_inhabited ρ_sub)
      (@Invariants ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub)
      (@ABPPhaseA_ackNoCur ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ABPPhaseA_ackNoCur, ABPPhaseB_ackOrd]
  intro hne
  split
  · rename_i ha
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.head!_cons] at ha
    intro hph k hk
    have hB : ¬ st.senderBit = st.receiverBit := by
      intro hA
      have := h_ABPPhaseA_ackNoCur hA 0 (by simp)
      simp [ha] at this
    exact h_ABPPhaseB_ackOrd hB 0 (by simp) (k+1) (by simp only [List.length_cons] at hk ⊢; omega) (by omega) (by simp [ha])
  · intro hph k hk
    exact h_ABPPhaseA_ackNoCur hph (k+1) (by omega)

@[veil]
theorem SenderReceiveAck_ABPPhaseB_dataAllCur (ρ : Type) (σ : Type) (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (index : Type)
    [index_dec_eq : DecidableEq.{1} index] [index_inhabited : Inhabited.{1} index] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value index) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@SenderReceiveAck.ext ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ value value_dec_eq value_inhabited index index_dec_eq index_inhabited ρ_sub)
      (@Invariants ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub)
      (@ABPPhaseB_dataAllCur ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ABPPhaseB_dataAllCur, ABPPhaseA_ackNoCur]
  intro hne
  split
  · rename_i ha
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.head!_cons] at ha
    intro hA
    have := h_ABPPhaseA_ackNoCur hA 0 (by simp)
    simp [ha] at this
  · exact h_ABPPhaseB_dataAllCur

@[veil]
theorem ReceiverReceiveData_ABPRecvArr (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (index : Type) [index_dec_eq : DecidableEq.{1} index]
    [index_inhabited : Inhabited.{1} index] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value index) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@ReceiverReceiveData.ext ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ value value_dec_eq value_inhabited index index_dec_eq index_inhabited ρ_sub)
      (@Invariants ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub)
      (@ABPRecvArr ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub) := by
  unveil_named [ABPRecvArr, ABPDataNonBot]
  intro hne
  split
  · rename_i hm
    obtain ⟨m, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.head!_cons] at hm ⊢
    have hnb := h_ABPDataNonBot 0 (by simp)
    simp at hnb
    intro j
    by_cases hj : th.indexAt st.receiverI = j
    · rw [if_pos hj]
      subst hj
      rw [has.2.2 st.receiverI]
      simp [hnb]
    · rw [if_neg hj]
      rw [h_ABPRecvArr j]
      have : th.indexRank j ≠ st.receiverI := by
        intro h
        apply hj
        rw [← h, has.2.1 j]
      omega
  · exact h_ABPRecvArr

@[veil]
theorem SenderReceiveAck_ABPPhaseB_ackOrd (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (index : Type) [index_dec_eq : DecidableEq.{1} index]
    [index_inhabited : Inhabited.{1} index] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value index) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@SenderReceiveAck.ext ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ value value_dec_eq value_inhabited index index_dec_eq index_inhabited ρ_sub)
      (@Invariants ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub)
      (@ABPPhaseB_ackOrd ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful
        σ_sub ρ_sub) := by
  unveil_named [ABPPhaseB_ackOrd, ABPPhaseA_ackNoCur]
  intro hne
  split
  · rename_i ha
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.head!_cons] at ha
    intro hA
    have := h_ABPPhaseA_ackNoCur hA 0 (by simp)
    simp [ha] at this
  · intro hB p hp q hq hpq hbp
    exact h_ABPPhaseB_ackOrd hB (p+1) (by omega) (q+1) (by omega) (by omega) hbp

@[veil]
theorem ReceiverReceiveData_ABPReceiverValues (ρ : Type) (σ : Type) (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (index : Type)
    [index_dec_eq : DecidableEq.{1} index] [index_inhabited : Inhabited.{1} index] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value index) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@ReceiverReceiveData.ext ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ value value_dec_eq value_inhabited index index_dec_eq index_inhabited ρ_sub)
      (@Invariants ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub)
      (@ABPReceiverValues ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful
        σ_sub ρ_sub) := by
  unveil_named [ABPReceiverValues, ABPDataCur, ABPPhaseB_dataAllCur, ABPPhaseA_index]
  intro hne
  split
  · rename_i hm
    obtain ⟨m, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.head!_cons] at hm ⊢
    have hA : st.senderBit = st.receiverBit := by
      by_contra hB
      have := h_ABPPhaseB_dataAllCur hB 0 (by simp)
      simp at this
      exact hB (this.symm.trans hm)
    have hval := h_ABPDataCur 0 (by simp) (by simp [hm, hA])
    simp at hval
    have hidx := h_ABPPhaseA_index hA
    intro I
    by_cases hI : th.indexAt st.receiverI = I
    · rw [if_pos hI]
      intro _
      subst hI
      rw [hval, hidx]
    · rw [if_neg hI]
      exact h_ABPReceiverValues I
  · exact h_ABPReceiverValues

@[veil]
theorem ReceiverReceiveData_ReceiverValuesFromSender (ρ : Type) (σ : Type) (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (index : Type)
    [index_dec_eq : DecidableEq.{1} index] [index_inhabited : Inhabited.{1} index] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value index) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@ReceiverReceiveData.ext ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ value value_dec_eq value_inhabited index index_dec_eq index_inhabited ρ_sub)
      (@Invariants ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub)
      (@ReceiverValuesFromSender ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ReceiverValuesFromSender, ABPDataCur, ABPPhaseB_dataAllCur, ABPPhaseA_index]
  intro hne
  split
  · rename_i hm
    obtain ⟨m, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.head!_cons] at hm ⊢
    have hA : st.senderBit = st.receiverBit := by
      by_contra hB
      have := h_ABPPhaseB_dataAllCur hB 0 (by simp)
      simp at this
      exact hB (this.symm.trans hm)
    have hval := h_ABPDataCur 0 (by simp) (by simp [hm, hA])
    simp at hval
    have hidx := h_ABPPhaseA_index hA
    intro I
    by_cases hI : th.indexAt st.receiverI = I
    · rw [if_pos hI]
      intro _
      subst hI
      rw [hval, hidx]
    · rw [if_neg hI]
      exact h_ReceiverValuesFromSender I
  · exact h_ReceiverValuesFromSender

@[veil]
theorem ReceiverReceiveData_ABPPhaseA_index (ρ : Type) (σ : Type) (value : Type) [value_dec_eq : DecidableEq.{1} value]
    [value_inhabited : Inhabited.{1} value] (index : Type) [index_dec_eq : DecidableEq.{1} index]
    [index_inhabited : Inhabited.{1} index] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value index) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@ReceiverReceiveData.ext ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ value value_dec_eq value_inhabited index index_dec_eq index_inhabited ρ_sub)
      (@Invariants ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub)
      (@ABPPhaseA_index ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful
        σ_sub ρ_sub) := by
  unveil_named [ABPPhaseA_index, ABPPhaseB_dataAllCur]
  intro hne
  split
  · rename_i hm
    obtain ⟨m, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.head!_cons] at hm
    have hA : st.senderBit = st.receiverBit := by
      by_contra hB
      have := h_ABPPhaseB_dataAllCur hB 0 (by simp)
      simp at this
      exact hB (this.symm.trans hm)
    intro h
    first
      | (rw [hA] at h; simp at h)
      | exact absurd hA h
      | simp_all
  · exact h_ABPPhaseA_index

@[veil]
theorem ReceiverReceiveData_ABPPhaseA_ackNoCur (ρ : Type) (σ : Type) (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (index : Type)
    [index_dec_eq : DecidableEq.{1} index] [index_inhabited : Inhabited.{1} index] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value index) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@ReceiverReceiveData.ext ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ value value_dec_eq value_inhabited index index_dec_eq index_inhabited ρ_sub)
      (@Invariants ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub)
      (@ABPPhaseA_ackNoCur ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ABPPhaseA_ackNoCur, ABPPhaseB_dataAllCur]
  intro hne
  split
  · rename_i hm
    obtain ⟨m, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.head!_cons] at hm
    have hA : st.senderBit = st.receiverBit := by
      by_contra hB
      have := h_ABPPhaseB_dataAllCur hB 0 (by simp)
      simp at this
      exact hB (this.symm.trans hm)
    intro h
    first
      | (rw [hA] at h; simp at h)
      | exact absurd hA h
      | simp_all
  · exact h_ABPPhaseA_ackNoCur

@[veil]
theorem ReceiverReceiveData_ABPPhaseB_dataAllCur (ρ : Type) (σ : Type) (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (index : Type)
    [index_dec_eq : DecidableEq.{1} index] [index_inhabited : Inhabited.{1} index] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value index) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@ReceiverReceiveData.ext ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ value value_dec_eq value_inhabited index index_dec_eq index_inhabited ρ_sub)
      (@Invariants ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub)
      (@ABPPhaseB_dataAllCur ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [ABPPhaseB_dataAllCur, ABPPhaseA_dataOrd]
  intro hne
  split
  · rename_i hm
    obtain ⟨m, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.head!_cons] at hm
    intro hA k hk
    exact h_ABPPhaseA_dataOrd hA 0 (by simp) (k+1) (by simp only [List.length_cons] at hk ⊢; omega) (by omega) (by simp [hm, hA])
  · intro hB k hk
    exact h_ABPPhaseB_dataAllCur hB (k+1) (by omega)

@[veil]
theorem ReceiverReceiveData_ABPPhaseA_dataOrd (ρ : Type) (σ : Type) (value : Type)
    [value_dec_eq : DecidableEq.{1} value] [value_inhabited : Inhabited.{1} value] (index : Type)
    [index_dec_eq : DecidableEq.{1} index] [index_inhabited : Inhabited.{1} index] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain value index __veil_f)
          (State.Label.toCodomain value index __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory value index) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@ReceiverReceiveData.ext ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep
        χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ value value_dec_eq value_inhabited index index_dec_eq index_inhabited ρ_sub)
      (@Invariants ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful σ_sub
        ρ_sub)
      (@ABPPhaseA_dataOrd ρ σ value value_dec_eq value_inhabited index index_dec_eq index_inhabited χ χ_rep χ_rep_lawful
        σ_sub ρ_sub) := by
  unveil_named [ABPPhaseA_dataOrd, ABPPhaseB_dataAllCur]
  intro hne
  split
  · rename_i hm
    obtain ⟨m, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.head!_cons] at hm
    have hA : st.senderBit = st.receiverBit := by
      by_contra hB
      have := h_ABPPhaseB_dataAllCur hB 0 (by simp)
      simp at this
      exact hB (this.symm.trans hm)
    intro h
    first
      | (rw [hA] at h; simp at h)
      | exact absurd hA h
      | simp_all
  · intro hA p hp q hq hpq hbp
    exact h_ABPPhaseA_dataOrd hA (p+1) (by omega) (q+1) (by omega) (by omega) hbp
end InVeilProofs

#shrink_vc_premises "results/ablation/ltl-library/proofs/alternating-bit-protocol-ltl-full/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end IvyAlternatingBit
