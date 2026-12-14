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

-- lemma module ABPLiveCore
section
theorem abp_bad_contra (bad : ℕ → ℕ) (recv : ℕ → Prop)
    (frame : ∀ n, bad (n + 1) ≤ bad n)
    (dec : ∀ n, recv n → bad (n + 1) < bad n)
    (inf : ∀ n, ∃ d, recv (n + d)) : False := by
  have mono : ∀ n d, bad (n + d) ≤ bad n := by
    intro n d
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih => exact Nat.le_trans (frame (n + d)) ih
  have key : ∀ m n, bad n = m → False := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro n hn
      obtain ⟨d, hd⟩ := inf n
      have h1 := dec (n + d) hd
      have h2 := mono n d
      exact ih (bad (n + d + 1)) (by omega) (n + d + 1) rfl
  exact key (bad 0) 0 rfl

theorem abp_mono_of_step (f : ℕ → ℕ) (h : ∀ n, f n ≤ f (n + 1)) (k d : ℕ) : f k ≤ f (k + d) := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans ih (h (k + d))

theorem abp_const_of_step {β : Type} (f : ℕ → β) (c : ℕ → ℕ) (k : ℕ)
    (hc : ∀ d, c (k + d + 1) = c (k + d))
    (h : ∀ n, c (n + 1) = c n → f (n + 1) = f n) (d : ℕ) : f (k + d) = f k := by
  induction d with
  | zero => rfl
  | succ d ih => exact (h (k + d) (hc d)).trans ih

theorem abp_stuck {α : Type} (g : ℕ → α)
    (SI RI GI : α → ℕ) (SB RB : α → Bool) (BD BA : α → ℕ)
    (TSD TRD TSA TRA : α → α → Prop) (ESD ERD ESA ERA : α → Prop) (R : ℕ)
    (hS : ∀ n, SI (g n) ≤ SI (g (n + 1)))
    (hR : ∀ n, RI (g n) ≤ RI (g (n + 1)))
    (hG : ∀ n, GI (g n) ≤ GI (g (n + 1)))
    (hSB : ∀ n, SI (g (n + 1)) = SI (g n) → SB (g (n + 1)) = SB (g n))
    (hRB : ∀ n, RI (g (n + 1)) = RI (g n) → RB (g (n + 1)) = RB (g n))
    (hPA : ∀ n, SB (g n) = RB (g n) → RI (g n) = SI (g n))
    (hDF : ∀ n, SB (g n) = RB (g n) → SI (g (n + 1)) = SI (g n) → RI (g (n + 1)) = RI (g n) →
      BD (g (n + 1)) ≤ BD (g n))
    (hDR : ∀ n, SB (g n) = RB (g n) → TRD (g n) (g (n + 1)) → SI (g (n + 1)) = SI (g n) →
      RI (g (n + 1)) = RI (g n) → BD (g (n + 1)) < BD (g n))
    (hAF : ∀ n, SB (g n) ≠ RB (g n) → SI (g (n + 1)) = SI (g n) → RI (g (n + 1)) = RI (g n) →
      BA (g (n + 1)) ≤ BA (g n))
    (hAR : ∀ n, SB (g n) ≠ RB (g n) → TRA (g n) (g (n + 1)) → SI (g (n + 1)) = SI (g n) →
      RI (g (n + 1)) = RI (g n) → BA (g (n + 1)) < BA (g n))
    (hESD : ∀ n, SI (g n) < GI (g n) → ESD (g n))
    (hSDne : ∀ n, TSD (g n) (g (n + 1)) → ERD (g (n + 1)))
    (hESA : ∀ n, ESA (g n))
    (hSAne : ∀ n, TSA (g n) (g (n + 1)) → ERA (g (n + 1)))
    (wfSD : ∀ k, (∀ j, ESD (g (k + j))) → ∃ j, TSD (g (k + j)) (g (k + j + 1)))
    (wfSA : ∀ k, (∀ j, ESA (g (k + j))) → ∃ j, TSA (g (k + j)) (g (k + j + 1)))
    (sfRD : ∀ k, (∀ j, ∃ m, ERD (g (k + j + m))) → ∃ j, TRD (g (k + j)) (g (k + j + 1)))
    (sfRA : ∀ k, (∀ j, ∃ m, ERA (g (k + j + m))) → ∃ j, TRA (g (k + j)) (g (k + j + 1)))
    (k : ℕ) (hRk : R < GI (g k)) (hRI : RI (g k) ≤ R)
    (hst : ∀ d, SI (g (k + d)) + RI (g (k + d)) ≤ SI (g k) + RI (g k)) : False := by
  have mS : ∀ d, SI (g k) ≤ SI (g (k + d)) := abp_mono_of_step (fun n => SI (g n)) hS k
  have mR : ∀ d, RI (g k) ≤ RI (g (k + d)) := abp_mono_of_step (fun n => RI (g n)) hR k
  have mG : ∀ d, GI (g k) ≤ GI (g (k + d)) := abp_mono_of_step (fun n => GI (g n)) hG k
  have cS : ∀ d, SI (g (k + d)) = SI (g k) := fun d => by
    have := hst d; have := mS d; have := mR d; omega
  have cR : ∀ d, RI (g (k + d)) = RI (g k) := fun d => by
    have := hst d; have := mS d; have := mR d; omega
  have cS1 : ∀ d, SI (g (k + d + 1)) = SI (g (k + d)) := fun d => (cS (d + 1)).trans (cS d).symm
  have cR1 : ∀ d, RI (g (k + d + 1)) = RI (g (k + d)) := fun d => (cR (d + 1)).trans (cR d).symm
  have cSB : ∀ d, SB (g (k + d)) = SB (g k) :=
    abp_const_of_step (fun n => SB (g n)) (fun n => SI (g n)) k cS1 hSB
  have cRB : ∀ d, RB (g (k + d)) = RB (g k) :=
    abp_const_of_step (fun n => RB (g n)) (fun n => RI (g n)) k cR1 hRB
  by_cases hph : SB (g k) = RB (g k)
  · have phA : ∀ d, SB (g (k + d)) = RB (g (k + d)) := fun d => by rw [cSB d, cRB d]; exact hph
    have en : ∀ d, ESD (g (k + d)) := by
      intro d
      apply hESD
      have h1 := hPA (k + d) (phA d)
      have h2 := cR d
      have h3 := mG d
      omega
    have infRD : ∀ n, ∃ m, ERD (g (k + n + m)) := by
      intro n
      obtain ⟨j, hj⟩ := wfSD (k + n) (fun j => by rw [Nat.add_assoc]; exact en (n + j))
      exact ⟨j + 1, hSDne (k + n + j) hj⟩
    have infRecv : ∀ n, ∃ d, TRD (g (k + (n + d))) (g (k + (n + d) + 1)) := by
      intro n
      obtain ⟨j, hj⟩ := sfRD (k + n) (fun j => by
        obtain ⟨m, hm⟩ := infRD (n + j)
        exact ⟨m, by rw [Nat.add_assoc k n j]; exact hm⟩)
      exact ⟨j, by rw [← Nat.add_assoc k n j]; exact hj⟩
    exact abp_bad_contra (fun n => BD (g (k + n))) (fun n => TRD (g (k + n)) (g (k + n + 1)))
      (fun n => hDF (k + n) (phA n) (cS1 n) (cR1 n))
      (fun n h => hDR (k + n) (phA n) h (cS1 n) (cR1 n))
      infRecv
  · have phB : ∀ d, SB (g (k + d)) ≠ RB (g (k + d)) := fun d => by rw [cSB d, cRB d]; exact hph
    have infRA : ∀ n, ∃ m, ERA (g (k + n + m)) := by
      intro n
      obtain ⟨j, hj⟩ := wfSA (k + n) (fun j => hESA _)
      exact ⟨j + 1, hSAne (k + n + j) hj⟩
    have infRecv : ∀ n, ∃ d, TRA (g (k + (n + d))) (g (k + (n + d) + 1)) := by
      intro n
      obtain ⟨j, hj⟩ := sfRA (k + n) (fun j => by
        obtain ⟨m, hm⟩ := infRA (n + j)
        exact ⟨m, by rw [Nat.add_assoc k n j]; exact hm⟩)
      exact ⟨j, by rw [← Nat.add_assoc k n j]; exact hj⟩
    exact abp_bad_contra (fun n => BA (g (k + n))) (fun n => TRA (g (k + n)) (g (k + n + 1)))
      (fun n => hAF (k + n) (phB n) (cS1 n) (cR1 n))
      (fun n h => hAR (k + n) (phB n) h (cS1 n) (cR1 n))
      infRecv

theorem abp_live_seq {α : Type} (g : ℕ → α)
    (SI RI GI : α → ℕ) (SB RB : α → Bool) (BD BA : α → ℕ)
    (TSD TRD TSA TRA : α → α → Prop) (ESD ERD ESA ERA : α → Prop) (R : ℕ)
    (hS : ∀ n, SI (g n) ≤ SI (g (n + 1)))
    (hR : ∀ n, RI (g n) ≤ RI (g (n + 1)))
    (hG : ∀ n, GI (g n) ≤ GI (g (n + 1)))
    (hSB : ∀ n, SI (g (n + 1)) = SI (g n) → SB (g (n + 1)) = SB (g n))
    (hRB : ∀ n, RI (g (n + 1)) = RI (g n) → RB (g (n + 1)) = RB (g n))
    (hPA : ∀ n, SB (g n) = RB (g n) → RI (g n) = SI (g n))
    (hPB : ∀ n, SB (g n) ≠ RB (g n) → RI (g n) = SI (g n) + 1)
    (hDF : ∀ n, SB (g n) = RB (g n) → SI (g (n + 1)) = SI (g n) → RI (g (n + 1)) = RI (g n) →
      BD (g (n + 1)) ≤ BD (g n))
    (hDR : ∀ n, SB (g n) = RB (g n) → TRD (g n) (g (n + 1)) → SI (g (n + 1)) = SI (g n) →
      RI (g (n + 1)) = RI (g n) → BD (g (n + 1)) < BD (g n))
    (hAF : ∀ n, SB (g n) ≠ RB (g n) → SI (g (n + 1)) = SI (g n) → RI (g (n + 1)) = RI (g n) →
      BA (g (n + 1)) ≤ BA (g n))
    (hAR : ∀ n, SB (g n) ≠ RB (g n) → TRA (g n) (g (n + 1)) → SI (g (n + 1)) = SI (g n) →
      RI (g (n + 1)) = RI (g n) → BA (g (n + 1)) < BA (g n))
    (hESD : ∀ n, SI (g n) < GI (g n) → ESD (g n))
    (hSDne : ∀ n, TSD (g n) (g (n + 1)) → ERD (g (n + 1)))
    (hESA : ∀ n, ESA (g n))
    (hSAne : ∀ n, TSA (g n) (g (n + 1)) → ERA (g (n + 1)))
    (wfSD : ∀ k, (∀ j, ESD (g (k + j))) → ∃ j, TSD (g (k + j)) (g (k + j + 1)))
    (wfSA : ∀ k, (∀ j, ESA (g (k + j))) → ∃ j, TSA (g (k + j)) (g (k + j + 1)))
    (sfRD : ∀ k, (∀ j, ∃ m, ERD (g (k + j + m))) → ∃ j, TRD (g (k + j)) (g (k + j + 1)))
    (sfRA : ∀ k, (∀ j, ∃ m, ERA (g (k + j + m))) → ∃ j, TRA (g (k + j)) (g (k + j + 1)))
    (k : ℕ) (hRk : R < GI (g k)) :
    ∃ d, R < RI (g (k + d)) := by
  have mG : ∀ k d, GI (g k) ≤ GI (g (k + d)) := fun k => abp_mono_of_step (fun n => GI (g n)) hG k
  have le_SR : ∀ n, SI (g n) ≤ RI (g n) := by
    intro n
    by_cases h : SB (g n) = RB (g n)
    · have := hPA n h; omega
    · have := hPB n h; omega
  have key : ∀ M k, 2 * R + 2 - (SI (g k) + RI (g k)) = M → R < GI (g k) →
      ∃ d, R < RI (g (k + d)) := by
    intro M
    induction M using Nat.strongRecOn with
    | ind M ih =>
      intro k hM hRk
      by_cases hdone : R < RI (g k)
      · exact ⟨0, hdone⟩
      · have hRI : RI (g k) ≤ R := Nat.le_of_not_lt hdone
        have hprog : ¬ ∀ d, SI (g (k + d)) + RI (g (k + d)) ≤ SI (g k) + RI (g k) :=
          fun hst => abp_stuck g SI RI GI SB RB BD BA TSD TRD TSA TRA ESD ERD ESA ERA R
            hS hR hG hSB hRB hPA hDF hDR hAF hAR hESD hSDne hESA hSAne wfSD wfSA sfRD sfRA
            k hRk hRI hst
        obtain ⟨d, hd⟩ := Classical.not_forall.mp hprog
        have hlt : SI (g k) + RI (g k) < SI (g (k + d)) + RI (g (k + d)) := Nat.lt_of_not_le hd
        have h1 := le_SR k
        obtain ⟨d', hd'⟩ := ih (2 * R + 2 - (SI (g (k + d)) + RI (g (k + d)))) (by omega) (k + d) rfl
          (Nat.lt_of_lt_of_le hRk (mG k d))
        exact ⟨d + d', by rw [← Nat.add_assoc]; exact hd'⟩
  exact key _ k rfl hRk

/-- The same argument, stated on the shapes the unfolded temporal hypotheses take: states
`e (i + n)`, fairness at `e (i + k + j)`. `Q` is the goal's state predicate, which `hFin`
derives from `R < RI`. -/
theorem abp_live_core {α : Type} (e : ℕ → α) (i : ℕ)
    (SI RI GI : α → ℕ) (SB RB : α → Bool) (BD BA : α → ℕ)
    (TSD TRD TSA TRA : α → α → Prop) (ESD ERD ESA ERA : α → Prop) (R : ℕ) (Q : α → Prop)
    (hS : ∀ n, SI (e (i + n)) ≤ SI (e (i + n + 1)))
    (hR : ∀ n, RI (e (i + n)) ≤ RI (e (i + n + 1)))
    (hG : ∀ n, GI (e (i + n)) ≤ GI (e (i + n + 1)))
    (hSB : ∀ n, SI (e (i + n + 1)) = SI (e (i + n)) → SB (e (i + n + 1)) = SB (e (i + n)))
    (hRB : ∀ n, RI (e (i + n + 1)) = RI (e (i + n)) → RB (e (i + n + 1)) = RB (e (i + n)))
    (hPA : ∀ n, SB (e (i + n)) = RB (e (i + n)) → RI (e (i + n)) = SI (e (i + n)))
    (hPB : ∀ n, SB (e (i + n)) ≠ RB (e (i + n)) → RI (e (i + n)) = SI (e (i + n)) + 1)
    (hDF : ∀ n, SB (e (i + n)) = RB (e (i + n)) → SI (e (i + n + 1)) = SI (e (i + n)) →
      RI (e (i + n + 1)) = RI (e (i + n)) → BD (e (i + n + 1)) ≤ BD (e (i + n)))
    (hDR : ∀ n, SB (e (i + n)) = RB (e (i + n)) → TRD (e (i + n)) (e (i + n + 1)) →
      SI (e (i + n + 1)) = SI (e (i + n)) → RI (e (i + n + 1)) = RI (e (i + n)) →
      BD (e (i + n + 1)) < BD (e (i + n)))
    (hAF : ∀ n, SB (e (i + n)) ≠ RB (e (i + n)) → SI (e (i + n + 1)) = SI (e (i + n)) →
      RI (e (i + n + 1)) = RI (e (i + n)) → BA (e (i + n + 1)) ≤ BA (e (i + n)))
    (hAR : ∀ n, SB (e (i + n)) ≠ RB (e (i + n)) → TRA (e (i + n)) (e (i + n + 1)) →
      SI (e (i + n + 1)) = SI (e (i + n)) → RI (e (i + n + 1)) = RI (e (i + n)) →
      BA (e (i + n + 1)) < BA (e (i + n)))
    (hESD : ∀ n, SI (e (i + n)) < GI (e (i + n)) → ESD (e (i + n)))
    (hSDne : ∀ n, TSD (e (i + n)) (e (i + n + 1)) → ERD (e (i + n + 1)))
    (hESA : ∀ n, ESA (e (i + n)))
    (hSAne : ∀ n, TSA (e (i + n)) (e (i + n + 1)) → ERA (e (i + n + 1)))
    (wfSD : ∀ k, (∀ j, ESD (e (i + k + j))) → ∃ j, TSD (e (i + k + j)) (e (i + k + j + 1)))
    (wfSA : ∀ k, (∀ j, ESA (e (i + k + j))) → ∃ j, TSA (e (i + k + j)) (e (i + k + j + 1)))
    (sfRD : ∀ k, (∀ j, ∃ m, ERD (e (i + k + j + m))) →
      ∃ j, TRD (e (i + k + j)) (e (i + k + j + 1)))
    (sfRA : ∀ k, (∀ j, ∃ m, ERA (e (i + k + j + m))) →
      ∃ j, TRA (e (i + k + j)) (e (i + k + j + 1)))
    (hFin : ∀ n, R < RI (e (i + n)) → Q (e (i + n)))
    (k : ℕ) (hRk : R < GI (e (i + k))) :
    ∃ d, Q (e (i + k + d)) := by
  have wfSD' : ∀ k, (∀ j, ESD (e (i + (k + j)))) →
      ∃ j, TSD (e (i + (k + j))) (e (i + (k + j + 1))) := by
    intro k h
    obtain ⟨j, hj⟩ := wfSD k (fun j => by rw [Nat.add_assoc]; exact h j)
    exact ⟨j, by simp only [Nat.add_assoc] at hj ⊢; exact hj⟩
  have wfSA' : ∀ k, (∀ j, ESA (e (i + (k + j)))) →
      ∃ j, TSA (e (i + (k + j))) (e (i + (k + j + 1))) := by
    intro k h
    obtain ⟨j, hj⟩ := wfSA k (fun j => by rw [Nat.add_assoc]; exact h j)
    exact ⟨j, by simp only [Nat.add_assoc] at hj ⊢; exact hj⟩
  have sfRD' : ∀ k, (∀ j, ∃ m, ERD (e (i + (k + j + m)))) →
      ∃ j, TRD (e (i + (k + j))) (e (i + (k + j + 1))) := by
    intro k h
    obtain ⟨j, hj⟩ := sfRD k (fun j => by
      obtain ⟨m, hm⟩ := h j
      exact ⟨m, by simp only [Nat.add_assoc] at hm ⊢; exact hm⟩)
    exact ⟨j, by simp only [Nat.add_assoc] at hj ⊢; exact hj⟩
  have sfRA' : ∀ k, (∀ j, ∃ m, ERA (e (i + (k + j + m)))) →
      ∃ j, TRA (e (i + (k + j))) (e (i + (k + j + 1))) := by
    intro k h
    obtain ⟨j, hj⟩ := sfRA k (fun j => by
      obtain ⟨m, hm⟩ := h j
      exact ⟨m, by simp only [Nat.add_assoc] at hm ⊢; exact hm⟩)
    exact ⟨j, by simp only [Nat.add_assoc] at hj ⊢; exact hj⟩
  obtain ⟨d, hd⟩ := abp_live_seq (fun n => e (i + n)) SI RI GI SB RB BD BA TSD TRD TSA TRA
    ESD ERD ESA ERA R hS hR hG hSB hRB hPA hPB hDF hDR hAF hAR hESD hSDne hESA hSAne
    wfSD' wfSA' sfRD' sfRA' k hRk
  refine ⟨d, ?_⟩
  have := hFin (k + d) hd
  rw [← Nat.add_assoc] at this
  exact this

theorem abp_countP_tail_le {β : Type} (p : β → Bool) (l : List β) :
    l.tail.countP p ≤ l.countP p := by
  cases l with
  | nil => exact Nat.le_refl _
  | cons a l =>
    rw [List.tail_cons, List.countP_cons]
    exact Nat.le_add_right _ _

theorem abp_countP_tail_lt {β : Type} [Inhabited β] (p : β → Bool) (l : List β) (h : l ≠ [])
    (hp : p l.head! = true) : l.tail.countP p < l.countP p := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l =>
    change p a = true at hp
    rw [List.tail_cons, List.countP_cons, if_pos hp]
    exact Nat.lt_succ_self _

theorem abp_countP_eraseIdx_le {β : Type} (p : β → Bool) (l : List β) (n : ℕ) :
    (l.eraseIdx n).countP p ≤ l.countP p := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    cases n with
    | zero =>
      rw [List.eraseIdx_cons_zero, List.countP_cons]
      exact Nat.le_add_right _ _
    | succ n =>
      rw [List.eraseIdx_cons_succ, List.countP_cons, List.countP_cons]
      have := ih n
      split <;> omega

theorem abp_countP_append_false {β : Type} (p : β → Bool) (l : List β) (a : β) (hp : p a = false) :
    (Append.append l [a]).countP p = l.countP p := by
  show (l ++ [a]).countP p = l.countP p
  rw [List.countP_append]
  simp [hp]

theorem abp_append_single_ne_nil {β : Type} (l : List β) (a : β) : Append.append l [a] ≠ [] := by
  show l ++ [a] ≠ []
  simp

theorem abp_exists_ite {α : Type} (c : Prop) {inst : Decidable c} (P : Prop) (a b : α) (hP : P) :
    ∃ s, P ∧ (@ite Prop c inst (a = s) (b = s)) := by
  by_cases hc : c
  · exact ⟨a, hP, by rw [if_pos hc]⟩
  · exact ⟨b, hP, by rw [if_neg hc]⟩

theorem abp_bool_ne_not (a b : Bool) (h : a ≠ b) : ((!b) != a) = false := by
  cases a <;> cases b <;> simp_all

theorem abp_bool_bne_of_ne (a b : Bool) (h : a ≠ b) : (a != b) = true := by
  cases a <;> cases b <;> simp_all

theorem abp_bool_bne_of_ne_eq (a b c : Bool) (h : a ≠ b) (hc : c = b) : (a != c) = true := by
  subst hc
  cases a <;> cases c <;> simp_all

theorem abp_bne_self (a : Bool) : (a != a) = false := by
  cases a <;> rfl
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

-- The model's safety property is the given ABPReceiverValues verbatim.
derive [ReceiverValuesFromSender] from [ABPReceiverValues]
set_option synthInstance.maxHeartbeats 0
#gen_spec

set_option maxHeartbeats 4000000 in
set_option veil.smt.trust false in
prove_temporal_by [DataDelivery]
  set_option maxHeartbeats 4000000 in
    intro hfair x k hk
    obtain ⟨wf1, wf2, sf1, sf2⟩ := hfair
    simp only [Lentil.weak_fairness, Lentil.strong_fairness, Lentil.always, Lentil.tl_implies,
      Lentil.tl_enabled, Lentil.state_pred, Lentil.eventually, Lentil.action_pred] at wf1 wf2 sf1 sf2 hNext hInv hk ⊢
    let SI : σ → ℕ := fun s => (χ_rep State.Label.senderI).get (getFrom s : State χ).senderI
    let RI : σ → ℕ := fun s => (χ_rep State.Label.receiverI).get (getFrom s : State χ).receiverI
    let GI : σ → ℕ := fun s => (χ_rep State.Label.senderGenI).get (getFrom s : State χ).senderGenI
    let SB : σ → Bool := fun s => (χ_rep State.Label.senderBit).get (getFrom s : State χ).senderBit
    let RB : σ → Bool := fun s => (χ_rep State.Label.receiverBit).get (getFrom s : State χ).receiverBit
    let BD : σ → ℕ := fun s => List.countP (fun (m : DataMessage value) => m.bit != SB s)
      ((χ_rep State.Label.dataChan).get (getFrom s : State χ).dataChan)
    let BA : σ → ℕ := fun s => List.countP (fun (b : Bool) => b != SB s)
      ((χ_rep State.Label.ackChan).get (getFrom s : State χ).ackChan)
    have step : ∀ s s' : σ, (veil_term% NextStep) s s' →
        SI s ≤ SI s' ∧ RI s ≤ RI s' ∧ GI s ≤ GI s' ∧
        (SI s' = SI s → SB s' = SB s) ∧ (RI s' = RI s → RB s' = RB s) ∧
        (SB s = RB s → SI s' = SI s → RI s' = RI s → BD s' ≤ BD s) ∧
        (SB s ≠ RB s → SI s' = SI s → RI s' = RI s → BA s' ≤ BA s) := by
      intro s s' h
      obtain ⟨lbl, h⟩ := h
      cases lbl
      all_goals simp only [NextTr, nextSimp, substateSimp] at h
      all_goals first
        | (obtain ⟨-, rfl⟩ := h)
        | (obtain ⟨_, _, rfl⟩ := h)
        | (subst h)
        | (obtain ⟨-, h⟩ := h; split_ifs at h <;> subst h)
      all_goals refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (try simp only [SI, RI, GI, SB, RB, BD, BA, IsSubStateOf.getFrom_setIn_idempotent])
      all_goals (try (open Classical in veil_simp +instances only [
        (χ_rep_lawful .senderArray).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .receiverArray).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .senderI).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .senderGenI).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .receiverI).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .senderBit).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .receiverBit).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .dataChan).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .ackChan).get_setSingle (by infer_instance_for_iterated_prod)]))
      all_goals (try (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost,
        State.Label.toDomain, State.Label.toCodomain]))
      all_goals first
        | omega
        | exact fun _ => trivial
        | (intro h; omega)
        | (intro _ _ _; exact Nat.le_refl _)
        | (intro _ _ _; omega)
        | (intro _ _ _; exact abp_countP_tail_le _ _)
        | (intro _ _ _; exact abp_countP_eraseIdx_le _ _ _)
        | (intro hne _ _; exact Nat.le_of_eq (abp_countP_append_false _ _ _ (abp_bool_ne_not _ _ hne)))
        | (intro _ _ _; exact Nat.le_of_eq (abp_countP_append_false _ _ _ (abp_bne_self _)))
    have hDR : ∀ s s' : σ, SB s = RB s → (veil_tr% ReceiverReceiveData) s s' →
        SI s' = SI s → RI s' = RI s → BD s' < BD s := by
      intro s s' hph h hsi hri
      simp only [nextSimp, substateSimp] at h
      obtain ⟨hne, h⟩ := h
      split_ifs at h with hc
      all_goals subst h
      all_goals simp only [SI, RI, SB, RB, BD, IsSubStateOf.getFrom_setIn_idempotent] at hph hsi hri ⊢
      all_goals (try (open Classical in veil_simp +instances only [
        (χ_rep_lawful .senderArray).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .receiverArray).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .senderI).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .senderGenI).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .receiverI).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .senderBit).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .receiverBit).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .dataChan).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .ackChan).get_setSingle (by infer_instance_for_iterated_prod)] at hsi hri ⊢))
      all_goals (try (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost,
        State.Label.toDomain, State.Label.toCodomain] at hsi hri ⊢))
      all_goals first
        | omega
        | exact abp_countP_tail_lt _ _ hne (abp_bool_bne_of_ne_eq _ _ _ hc hph)
    have hAR : ∀ s s' : σ, SB s ≠ RB s → (veil_tr% SenderReceiveAck) s s' →
        SI s' = SI s → RI s' = RI s → BA s' < BA s := by
      intro s s' hph h hsi hri
      simp only [nextSimp, substateSimp] at h
      obtain ⟨hne, h⟩ := h
      split_ifs at h with hc
      all_goals subst h
      all_goals simp only [SI, RI, SB, RB, BA, IsSubStateOf.getFrom_setIn_idempotent] at hph hsi hri ⊢
      all_goals (try (open Classical in veil_simp +instances only [
        (χ_rep_lawful .senderArray).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .receiverArray).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .senderI).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .senderGenI).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .receiverI).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .senderBit).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .receiverBit).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .dataChan).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .ackChan).get_setSingle (by infer_instance_for_iterated_prod)] at hsi hri ⊢))
      all_goals (try (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost,
        State.Label.toDomain, State.Label.toCodomain] at hsi hri ⊢))
      all_goals first
        | omega
        | exact abp_countP_tail_lt _ _ hne (abp_bool_bne_of_ne _ _ hc)
    have hInvF : ∀ s : σ, (veil_term% Invariants) s →
        (SB s = RB s → RI s = SI s) ∧ (SB s ≠ RB s → RI s = SI s + 1) ∧
        (∀ j, (χ_rep State.Label.senderArray).get (getFrom s : State χ).senderArray j ≠ (readFrom th).Bot ↔
          (readFrom th).indexRank j < GI s) ∧
        (∀ j, (χ_rep State.Label.receiverArray).get (getFrom s : State χ).receiverArray j ≠ (readFrom th).Bot ↔
          (readFrom th).indexRank j < RI s) := by
      intro s hinv
      simp only [Invariants] at hinv
      obtain ⟨-, hSA, hRA, -, -, -, hPA, -, -, hPB, -, -⟩ := hinv
      simp only [ABPSenderArr] at hSA
      simp only [ABPRecvArr] at hRA
      simp only [ABPPhaseA_index] at hPA
      simp only [ABPPhaseB_index] at hPB
      exact ⟨hPA, hPB, hSA, hRA⟩
    have hESD : ∀ s : σ, (veil_term% Invariants) s → SI s < GI s →
        Lentil.enabled (veil_tr% SenderSendData) s := by
      intro s hinv hlt
      have hSA := (hInvF s hinv).2.2.1
      have hass1 := hass
      simp only [Assumptions] at hass1
      obtain ⟨-, -, hIC⟩ := hass1
      simp only [index_complete] at hIC
      simp only [SI, GI] at hlt hSA
      simp only [Lentil.enabled, nextSimp, substateSimp]
      refine ⟨_, ?_, rfl⟩
      simp only [senderValue, id_eq]
      exact (hSA _).mpr (by rw [hIC]; exact hlt)
    have hSDne : ∀ s s' : σ, (veil_tr% SenderSendData) s s' →
        Lentil.enabled (veil_tr% ReceiverReceiveData) s' := by
      intro s s' h
      simp only [nextSimp, substateSimp] at h
      obtain ⟨-, rfl⟩ := h
      simp only [Lentil.enabled, nextSimp, substateSimp]
      (try simp only [IsSubStateOf.getFrom_setIn_idempotent])
      (try (open Classical in veil_simp +instances only [
        (χ_rep_lawful .senderArray).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .receiverArray).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .senderI).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .senderGenI).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .receiverI).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .senderBit).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .receiverBit).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .dataChan).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .ackChan).get_setSingle (by infer_instance_for_iterated_prod)]))
      (try (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost,
        State.Label.toDomain, State.Label.toCodomain]))
      exact abp_exists_ite _ _ _ _ (abp_append_single_ne_nil _ _)
    have hSAen : ∀ s : σ, Lentil.enabled (veil_tr% ReceiverSendAck) s := by
      intro s
      simp only [Lentil.enabled, nextSimp, substateSimp]
      exact ⟨_, rfl⟩
    have hSAne : ∀ s s' : σ, (veil_tr% ReceiverSendAck) s s' →
        Lentil.enabled (veil_tr% SenderReceiveAck) s' := by
      intro s s' h
      simp only [nextSimp, substateSimp] at h
      subst h
      simp only [Lentil.enabled, nextSimp, substateSimp]
      (try simp only [IsSubStateOf.getFrom_setIn_idempotent])
      (try (open Classical in veil_simp +instances only [
        (χ_rep_lawful .senderArray).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .receiverArray).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .senderI).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .senderGenI).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .receiverI).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .senderBit).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .receiverBit).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .dataChan).get_setSingle (by infer_instance_for_iterated_prod),
        (χ_rep_lawful .ackChan).get_setSingle (by infer_instance_for_iterated_prod)]))
      (try (open Classical in veil_simp +instances only [fieldRepresentationSetSimpPost,
        State.Label.toDomain, State.Label.toCodomain]))
      exact abp_exists_ite _ _ _ _ (abp_append_single_ne_nil _ _)
    have hRk : (readFrom th).indexRank x < GI (e (i + k)) := ((hInvF _ (hInv k)).2.2.1 x).mp hk
    obtain ⟨d, hd⟩ := abp_live_core e i SI RI GI SB RB BD BA
      (veil_tr% SenderSendData) (veil_tr% ReceiverReceiveData) (veil_tr% ReceiverSendAck)
      (veil_tr% SenderReceiveAck)
      (Lentil.enabled (veil_tr% SenderSendData)) (Lentil.enabled (veil_tr% ReceiverReceiveData))
      (Lentil.enabled (veil_tr% ReceiverSendAck)) (Lentil.enabled (veil_tr% SenderReceiveAck))
      ((readFrom th).indexRank x)
      (fun s => (χ_rep State.Label.receiverArray).get (getFrom s : State χ).receiverArray x ≠ (readFrom th).Bot)
      (fun n => (step _ _ (hNext n)).1)
      (fun n => (step _ _ (hNext n)).2.1)
      (fun n => (step _ _ (hNext n)).2.2.1)
      (fun n => (step _ _ (hNext n)).2.2.2.1)
      (fun n => (step _ _ (hNext n)).2.2.2.2.1)
      (fun n => (hInvF _ (hInv n)).1)
      (fun n => (hInvF _ (hInv n)).2.1)
      (fun n => (step _ _ (hNext n)).2.2.2.2.2.1)
      (fun n => hDR _ _)
      (fun n => (step _ _ (hNext n)).2.2.2.2.2.2)
      (fun n => hAR _ _)
      (fun n => hESD _ (hInv n))
      (fun n => hSDne _ _)
      (fun n => hSAen _)
      (fun n => hSAne _ _)
      wf1 wf2 sf1 sf2
      (fun n h => ((hInvF _ (hInv n)).2.2.2 x).mpr h)
      k hRk
    exact ⟨d, hd⟩

end IvyAlternatingBit
