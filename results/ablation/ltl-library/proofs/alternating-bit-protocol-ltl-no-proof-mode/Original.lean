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

-- lemma module ABPCoreProgress
section
theorem abp_mono_from
    (pr cnt : Nat → Nat) (phA : Nat → Prop)
    (hmono : ∀ k, pr k ≤ pr (k+1) ∧ (pr (k+1) = pr k → ((phA (k+1) ↔ phA k) ∧ cnt (k+1) ≤ cnt k))) :
    ∀ k j, pr k ≤ pr (k+j) ∧ (pr (k+j) = pr k → ((phA (k+j) ↔ phA k) ∧ cnt (k+j) ≤ cnt k)) := by
  intro k j
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := hmono (k+j)
    rw [← Nat.add_assoc]
    refine ⟨Nat.le_trans h1 h3, fun heq => ?_⟩
    have e2 : pr (k+j+1) = pr (k+j) := by omega
    have e1 : pr (k+j) = pr k := by omega
    obtain ⟨h5, h6⟩ := h4 e2
    obtain ⟨h7, h8⟩ := h2 e1
    exact ⟨h5.trans h7, Nat.le_trans h6 h8⟩

theorem abp_progress_step
    (pr cnt : Nat → Nat) (phA dcNE acNE enSSD isSSD isRSA isRRD isSRA : Nat → Prop) (B : Nat)
    (hmono : ∀ k, pr k ≤ pr (k+1) ∧ (pr (k+1) = pr k → ((phA (k+1) ↔ phA k) ∧ cnt (k+1) ≤ cnt k)))
    (hRRD : ∀ k, isRRD k → phA k → pr k < pr (k+1) ∨ cnt (k+1) < cnt k)
    (hSRA : ∀ k, isSRA k → ¬ phA k → pr k < pr (k+1) ∨ cnt (k+1) < cnt k)
    (hSSD : ∀ k, isSSD k → dcNE (k+1))
    (hRSA : ∀ k, isRSA k → acNE (k+1))
    (hen : ∀ k, phA k → pr k < B → enSSD k)
    (wfSSD : ∀ k, (∀ j, enSSD (k+j)) → ∃ j, isSSD (k+j))
    (wfRSA : ∀ k, ∃ j, isRSA (k+j))
    (sfRRD : ∀ k, (∀ j, ∃ j', dcNE (k+j+j')) → ∃ j, isRRD (k+j))
    (sfSRA : ∀ k, (∀ j, ∃ j', acNE (k+j+j')) → ∃ j, isSRA (k+j))
    (k : Nat) (hk : pr k < B) :
    ∃ j, pr k < pr (k+j) ∨ (pr (k+j) = pr k ∧ cnt (k+j) < cnt k) := by
  have hA := abp_mono_from pr cnt phA hmono
  by_contra hcon
  have hc : ∀ j, ¬ (pr k < pr (k+j) ∨ (pr (k+j) = pr k ∧ cnt (k+j) < cnt k)) :=
    fun j h => hcon ⟨j, h⟩
  have hconst : ∀ j, pr (k+j) = pr k ∧ cnt (k+j) = cnt k ∧ (phA (k+j) ↔ phA k) := by
    intro j
    obtain ⟨h1, h2⟩ := hA k j
    have h3 := hc j
    have e : pr (k+j) = pr k := by omega
    obtain ⟨h5, h6⟩ := h2 e
    have e' : cnt (k+j) = cnt k := by omega
    exact ⟨e, e', h5⟩
  have hstuck : ∀ j, ¬ (pr (k+j) < pr (k+j+1) ∨ cnt (k+j+1) < cnt (k+j)) := by
    intro j h
    obtain ⟨a1, a2, -⟩ := hconst j
    obtain ⟨b1, b2, -⟩ := hconst (j+1)
    rw [← Nat.add_assoc] at b1 b2
    omega
  by_cases hph : phA k
  · have hdc : ∀ j, ∃ j', dcNE (k+j+j') := by
      intro j
      have henall : ∀ j', enSSD (k+j+j') := by
        intro j'
        obtain ⟨c1, -, c3⟩ := hconst (j+j')
        rw [← Nat.add_assoc] at c1 c3
        exact hen _ (c3.mpr hph) (by omega)
      obtain ⟨j', hj'⟩ := wfSSD (k+j) henall
      exact ⟨j'+1, by rw [← Nat.add_assoc]; exact hSSD _ hj'⟩
    obtain ⟨j, hj⟩ := sfRRD k hdc
    obtain ⟨-, -, c3⟩ := hconst j
    exact hstuck j (hRRD _ hj (c3.mpr hph))
  · have hac : ∀ j, ∃ j', acNE (k+j+j') := by
      intro j
      obtain ⟨j', hj'⟩ := wfRSA (k+j)
      exact ⟨j'+1, by rw [← Nat.add_assoc]; exact hRSA _ hj'⟩
    obtain ⟨j, hj⟩ := sfSRA k hac
    obtain ⟨-, -, c3⟩ := hconst j
    exact hstuck j (hSRA _ hj (fun h => hph (c3.mp h)))

theorem abp_core_progress
    (pr cnt : Nat → Nat) (phA dcNE acNE enSSD isSSD isRSA isRRD isSRA G : Nat → Prop) (B : Nat)
    (hmono : ∀ k, pr k ≤ pr (k+1) ∧ (pr (k+1) = pr k → ((phA (k+1) ↔ phA k) ∧ cnt (k+1) ≤ cnt k)))
    (hRRD : ∀ k, isRRD k → phA k → pr k < pr (k+1) ∨ cnt (k+1) < cnt k)
    (hSRA : ∀ k, isSRA k → ¬ phA k → pr k < pr (k+1) ∨ cnt (k+1) < cnt k)
    (hSSD : ∀ k, isSSD k → dcNE (k+1))
    (hRSA : ∀ k, isRSA k → acNE (k+1))
    (hdone : ∀ k, B ≤ pr k → G k)
    (hen : ∀ k, phA k → pr k < B → enSSD k)
    (wfSSD : ∀ k, (∀ j, enSSD (k+j)) → ∃ j, isSSD (k+j))
    (wfRSA : ∀ k, ∃ j, isRSA (k+j))
    (sfRRD : ∀ k, (∀ j, ∃ j', dcNE (k+j+j')) → ∃ j, isRRD (k+j))
    (sfSRA : ∀ k, (∀ j, ∃ j', acNE (k+j+j')) → ∃ j, isSRA (k+j)) :
    ∀ k, ∃ j, G (k + j) := by
  have main : ∀ m c k, B - pr k = m → cnt k = c → ∃ j, G (k + j) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ihm =>
      intro c
      induction c using Nat.strongRecOn with
      | ind c ihc =>
        intro k hm hc
        by_cases hB : B ≤ pr k
        · exact ⟨0, by simpa using hdone k hB⟩
        · obtain ⟨j, hj⟩ := abp_progress_step pr cnt phA dcNE acNE enSSD isSSD isRSA isRRD isSRA B
            hmono hRRD hSRA hSSD hRSA hen wfSSD wfRSA sfRRD sfSRA k (by omega)
          rcases hj with hj | ⟨hj1, hj2⟩
          · obtain ⟨j', hj'⟩ := ihm (B - pr (k+j)) (by omega) (cnt (k+j)) (k+j) rfl rfl
            exact ⟨j + j', by rw [← Nat.add_assoc]; exact hj'⟩
          · obtain ⟨j', hj'⟩ := ihc (cnt (k+j)) (by omega) (k+j) (by omega) rfl
            exact ⟨j + j', by rw [← Nat.add_assoc]; exact hj'⟩
  intro k
  exact main _ _ k rfl rfl
end

-- lemma module ABPPlainLiveness
section
theorem abp_liveness_plain {value : Type} [Inhabited (DataMessage value)]
    (SI GI RI : Nat → Nat) (SB RB : Nat → Bool)
    (DC : Nat → List (DataMessage value)) (AC : Nat → List Bool) (n : Nat)
    (isSSD isRSA isRRD isSRA enSSD : Nat → Prop)
    (hstep : ∀ j,
      (SI j = SI (j+1) ∧ GI j + 1 = GI (j+1) ∧ RI j = RI (j+1) ∧ SB j = SB (j+1) ∧
        RB j = RB (j+1) ∧ DC j = DC (j+1) ∧ AC j = AC (j+1)) ∨
      (SI j = SI (j+1) ∧ GI j = GI (j+1) ∧ RI j = RI (j+1) ∧ SB j = SB (j+1) ∧
        RB j = RB (j+1) ∧ (∃ m : DataMessage value, m.bit = SB j ∧ DC j ++ [m] = DC (j+1)) ∧
        AC j = AC (j+1)) ∨
      (AC j ≠ [] ∧
        (((AC j).head! = SB j ∧ SI j + 1 = SI (j+1) ∧ GI j = GI (j+1) ∧ RI j = RI (j+1) ∧
            (!SB j) = SB (j+1) ∧ RB j = RB (j+1) ∧ DC j = DC (j+1) ∧ (AC j).tail = AC (j+1)) ∨
         (¬ (AC j).head! = SB j ∧ SI j = SI (j+1) ∧ GI j = GI (j+1) ∧ RI j = RI (j+1) ∧
            SB j = SB (j+1) ∧ RB j = RB (j+1) ∧ DC j = DC (j+1) ∧ (AC j).tail = AC (j+1)))) ∨
      (DC j ≠ [] ∧
        (((DC j).head!.bit = RB j ∧ SI j = SI (j+1) ∧ GI j = GI (j+1) ∧ RI j + 1 = RI (j+1) ∧
            SB j = SB (j+1) ∧ (!RB j) = RB (j+1) ∧ (DC j).tail = DC (j+1) ∧ AC j = AC (j+1)) ∨
         (¬ (DC j).head!.bit = RB j ∧ SI j = SI (j+1) ∧ GI j = GI (j+1) ∧ RI j = RI (j+1) ∧
            SB j = SB (j+1) ∧ RB j = RB (j+1) ∧ (DC j).tail = DC (j+1) ∧ AC j = AC (j+1)))) ∨
      (SI j = SI (j+1) ∧ GI j = GI (j+1) ∧ RI j = RI (j+1) ∧ SB j = SB (j+1) ∧
        RB j = RB (j+1) ∧ DC j = DC (j+1) ∧ AC j ++ [!RB j] = AC (j+1)) ∨
      (∃ x, x < (DC j).length ∧ SI j = SI (j+1) ∧ GI j = GI (j+1) ∧ RI j = RI (j+1) ∧
        SB j = SB (j+1) ∧ RB j = RB (j+1) ∧ (DC j).eraseIdx x = DC (j+1) ∧ AC j = AC (j+1)) ∨
      (∃ x, x < (AC j).length ∧ SI j = SI (j+1) ∧ GI j = GI (j+1) ∧ RI j = RI (j+1) ∧
        SB j = SB (j+1) ∧ RB j = RB (j+1) ∧ DC j = DC (j+1) ∧ (AC j).eraseIdx x = AC (j+1)) ∨
      (SI j = SI (j+1) ∧ GI j = GI (j+1) ∧ RI j = RI (j+1) ∧ SB j = SB (j+1) ∧
        RB j = RB (j+1) ∧ DC j = DC (j+1) ∧ AC j = AC (j+1)))
    (hRRDrel : ∀ j, isRRD j →
      (DC j ≠ [] ∧
        (((DC j).head!.bit = RB j ∧ SI j = SI (j+1) ∧ GI j = GI (j+1) ∧ RI j + 1 = RI (j+1) ∧
            SB j = SB (j+1) ∧ (!RB j) = RB (j+1) ∧ (DC j).tail = DC (j+1) ∧ AC j = AC (j+1)) ∨
         (¬ (DC j).head!.bit = RB j ∧ SI j = SI (j+1) ∧ GI j = GI (j+1) ∧ RI j = RI (j+1) ∧
            SB j = SB (j+1) ∧ RB j = RB (j+1) ∧ (DC j).tail = DC (j+1) ∧ AC j = AC (j+1)))))
    (hSRArel : ∀ j, isSRA j →
      (AC j ≠ [] ∧
        (((AC j).head! = SB j ∧ SI j + 1 = SI (j+1) ∧ GI j = GI (j+1) ∧ RI j = RI (j+1) ∧
            (!SB j) = SB (j+1) ∧ RB j = RB (j+1) ∧ DC j = DC (j+1) ∧ (AC j).tail = AC (j+1)) ∨
         (¬ (AC j).head! = SB j ∧ SI j = SI (j+1) ∧ GI j = GI (j+1) ∧ RI j = RI (j+1) ∧
            SB j = SB (j+1) ∧ RB j = RB (j+1) ∧ DC j = DC (j+1) ∧ (AC j).tail = AC (j+1)))))
    (hSSDrel : ∀ j, isSSD j → DC (j+1) ≠ [])
    (hRSArel : ∀ j, isRSA j → AC (j+1) ≠ [])
    (hinvA : ∀ j, SB j = RB j → RI j = SI j)
    (hinvB : ∀ j, ¬ SB j = RB j → RI j = SI j + 1)
    (hen : ∀ j, SI j < GI j → enSSD j)
    (hgen0 : n < GI 0)
    (wfSSD : ∀ k, (∀ j, enSSD (k+j)) → ∃ j, isSSD (k+j))
    (wfRSA : ∀ k, ∃ j, isRSA (k+j))
    (sfRRD : ∀ k, (∀ j, ∃ j', DC (k+j+j') ≠ []) → ∃ j, isRRD (k+j))
    (sfSRA : ∀ k, (∀ j, ∃ j', AC (k+j+j') ≠ []) → ∃ j, isSRA (k+j)) :
    ∃ j, n < RI j := by
  have hmono1 : ∀ k, GI k ≤ GI (k+1) ∧ SI k + RI k ≤ SI (k+1) + RI (k+1) ∧
      (SI (k+1) + RI (k+1) = SI k + RI k →
        SB (k+1) = SB k ∧ RB (k+1) = RB k ∧
        (SB k = RB k → (DC (k+1)).countP (fun m => m.bit != SB k) ≤ (DC k).countP (fun m => m.bit != SB k)) ∧
        (¬ SB k = RB k → (AC (k+1)).countP (fun b => b != SB k) ≤ (AC k).countP (fun b => b != SB k))) := by
    intro k
    rcases hstep k with
      ⟨h1, h2, h3, h4, h5, h6, h7⟩ |
      ⟨h1, h2, h3, h4, h5, ⟨m, hm, h6⟩, h7⟩ |
      ⟨hne, ⟨hc, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨hc, h1, h2, h3, h4, h5, h6, h7⟩⟩ |
      ⟨hne, ⟨hc, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨hc, h1, h2, h3, h4, h5, h6, h7⟩⟩ |
      ⟨h1, h2, h3, h4, h5, h6, h7⟩ |
      ⟨x, hx, h1, h2, h3, h4, h5, h6, h7⟩ |
      ⟨x, hx, h1, h2, h3, h4, h5, h6, h7⟩ |
      ⟨h1, h2, h3, h4, h5, h6, h7⟩
    · rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7]
      exact ⟨by omega, Nat.le_refl _, fun _ => ⟨rfl, rfl, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩⟩
    · rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7]
      refine ⟨Nat.le_refl _, Nat.le_refl _, fun _ => ⟨rfl, rfl, fun _ => ?_, fun _ => Nat.le_refl _⟩⟩
      simp [List.countP_append, hm]
    · rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7]
      exact ⟨Nat.le_refl _, by omega, fun h => by omega⟩
    · rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7]
      exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => ⟨rfl, rfl, fun _ => Nat.le_refl _,
        fun _ => (List.tail_sublist _).countP_le⟩⟩
    · rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7]
      exact ⟨Nat.le_refl _, by omega, fun h => by omega⟩
    · rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7]
      exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => ⟨rfl, rfl, fun _ => (List.tail_sublist _).countP_le,
        fun _ => Nat.le_refl _⟩⟩
    · rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7]
      refine ⟨Nat.le_refl _, Nat.le_refl _, fun _ => ⟨rfl, rfl, fun _ => Nat.le_refl _, fun hB => ?_⟩⟩
      have hb : (!RB k) = SB k := by
        cases h : SB k <;> cases h' : RB k <;> simp_all
      simp [List.countP_append, hb]
    · rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7]
      exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => ⟨rfl, rfl, fun _ => (List.eraseIdx_sublist _ _).countP_le,
        fun _ => Nat.le_refl _⟩⟩
    · rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7]
      exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => ⟨rfl, rfl, fun _ => Nat.le_refl _,
        fun _ => (List.eraseIdx_sublist _ _).countP_le⟩⟩
    · rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7]
      exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => ⟨rfl, rfl, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩⟩
  have hgen : ∀ j, n < GI j := by
    intro j
    induction j with
    | zero => exact hgen0
    | succ j ih => exact Nat.lt_of_lt_of_le ih (hmono1 j).1
  have core := abp_core_progress
    (fun j => SI j + RI j)
    (fun j => if SB j = RB j then (DC j).countP (fun m => m.bit != SB j)
      else (AC j).countP (fun b => b != SB j))
    (fun j => SB j = RB j) (fun j => DC j ≠ []) (fun j => AC j ≠ [])
    enSSD isSSD isRSA isRRD isSRA (fun j => n < RI j) (2 * n + 1)
    (by
      intro k
      obtain ⟨-, h2, h3⟩ := hmono1 k
      refine ⟨h2, fun heq => ?_⟩
      obtain ⟨e1, e2, c1, c2⟩ := h3 heq
      rw [e1, e2]
      refine ⟨Iff.rfl, ?_⟩
      by_cases hp : SB k = RB k
      · rw [if_pos hp, if_pos hp]
        exact c1 hp
      · rw [if_neg hp, if_neg hp]
        exact c2 hp)
    (by
      intro k hk hph
      obtain ⟨hne, ⟨hc, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨hc, h1, h2, h3, h4, h5, h6, h7⟩⟩ := hRRDrel k hk
      · left
        omega
      · right
        rw [← h4, ← h5, ← h6, ← h7]
        rw [if_pos hph, if_pos hph]
        obtain ⟨a, t, hat⟩ := List.exists_cons_of_ne_nil hne
        rw [hat] at hc ⊢
        simp only [List.head!_cons] at hc
        simp only [List.tail_cons]
        have hpa : (a.bit != SB k) = true := by
          rw [hph]
          simpa using hc
        simp [List.countP_cons, hpa])
    (by
      intro k hk hph
      obtain ⟨hne, ⟨hc, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨hc, h1, h2, h3, h4, h5, h6, h7⟩⟩ := hSRArel k hk
      · left
        omega
      · right
        rw [← h4, ← h5, ← h6, ← h7]
        rw [if_neg hph, if_neg hph]
        obtain ⟨a, t, hat⟩ := List.exists_cons_of_ne_nil hne
        rw [hat] at hc ⊢
        simp only [List.head!_cons] at hc
        simp only [List.tail_cons]
        have hpa : (a != SB k) = true := by simpa using hc
        simp [List.countP_cons, hpa])
    hSSDrel hRSArel
    (by
      intro k hk
      by_cases hp : SB k = RB k
      · have := hinvA k hp
        omega
      · have := hinvB k hp
        omega)
    (by
      intro k hph hk
      apply hen
      have := hinvA k hph
      have := hgen k
      omega)
    wfSSD wfRSA sfRRD sfSRA
  obtain ⟨j, hj⟩ := core 0
  exact ⟨0 + j, hj⟩
end

-- lemma module ABPPlainLiveness2
section
theorem abp_liveness_plain2 {value : Type} [Inhabited (DataMessage value)]
    (SI GI RI : Nat → Nat) (SB RB : Nat → Bool)
    (DC : Nat → List (DataMessage value)) (AC : Nat → List Bool) (n : Nat)
    (isSSD isRSA isRRD isSRA enSSD : Nat → Prop)
    (hstep : ∀ j,
      (SI j = SI (j+1) ∧ GI j + 1 = GI (j+1) ∧ RI j = RI (j+1) ∧ SB j = SB (j+1) ∧
        RB j = RB (j+1) ∧ DC j = DC (j+1) ∧ AC j = AC (j+1)) ∨
      isSSD j ∨ isSRA j ∨ isRRD j ∨ isRSA j ∨
      (∃ x, x < (DC j).length ∧ SI j = SI (j+1) ∧ GI j = GI (j+1) ∧ RI j = RI (j+1) ∧
        SB j = SB (j+1) ∧ RB j = RB (j+1) ∧ (DC j).eraseIdx x = DC (j+1) ∧ AC j = AC (j+1)) ∨
      (∃ x, x < (AC j).length ∧ SI j = SI (j+1) ∧ GI j = GI (j+1) ∧ RI j = RI (j+1) ∧
        SB j = SB (j+1) ∧ RB j = RB (j+1) ∧ DC j = DC (j+1) ∧ (AC j).eraseIdx x = AC (j+1)) ∨
      (SI j = SI (j+1) ∧ GI j = GI (j+1) ∧ RI j = RI (j+1) ∧ SB j = SB (j+1) ∧
        RB j = RB (j+1) ∧ DC j = DC (j+1) ∧ AC j = AC (j+1)))
    (hSSDrel : ∀ j, isSSD j →
      (SI j = SI (j+1) ∧ GI j = GI (j+1) ∧ RI j = RI (j+1) ∧ SB j = SB (j+1) ∧
        RB j = RB (j+1) ∧ (∃ m : DataMessage value, m.bit = SB j ∧ DC j ++ [m] = DC (j+1)) ∧
        AC j = AC (j+1)))
    (hSRArel : ∀ j, isSRA j →
      (AC j ≠ [] ∧
        (((AC j).head! = SB j ∧ SI j + 1 = SI (j+1) ∧ GI j = GI (j+1) ∧ RI j = RI (j+1) ∧
            (!SB j) = SB (j+1) ∧ RB j = RB (j+1) ∧ DC j = DC (j+1) ∧ (AC j).tail = AC (j+1)) ∨
         (¬ (AC j).head! = SB j ∧ SI j = SI (j+1) ∧ GI j = GI (j+1) ∧ RI j = RI (j+1) ∧
            SB j = SB (j+1) ∧ RB j = RB (j+1) ∧ DC j = DC (j+1) ∧ (AC j).tail = AC (j+1)))))
    (hRRDrel : ∀ j, isRRD j →
      (DC j ≠ [] ∧
        (((DC j).head!.bit = RB j ∧ SI j = SI (j+1) ∧ GI j = GI (j+1) ∧ RI j + 1 = RI (j+1) ∧
            SB j = SB (j+1) ∧ (!RB j) = RB (j+1) ∧ (DC j).tail = DC (j+1) ∧ AC j = AC (j+1)) ∨
         (¬ (DC j).head!.bit = RB j ∧ SI j = SI (j+1) ∧ GI j = GI (j+1) ∧ RI j = RI (j+1) ∧
            SB j = SB (j+1) ∧ RB j = RB (j+1) ∧ (DC j).tail = DC (j+1) ∧ AC j = AC (j+1)))))
    (hRSArel : ∀ j, isRSA j →
      (SI j = SI (j+1) ∧ GI j = GI (j+1) ∧ RI j = RI (j+1) ∧ SB j = SB (j+1) ∧
        RB j = RB (j+1) ∧ DC j = DC (j+1) ∧ AC j ++ [!RB j] = AC (j+1)))
    (hinvA : ∀ j, SB j = RB j → RI j = SI j)
    (hinvB : ∀ j, ¬ SB j = RB j → RI j = SI j + 1)
    (hen : ∀ j, SI j < GI j → enSSD j)
    (hgen0 : n < GI 0)
    (wfSSD : ∀ k, (∀ j, enSSD (k+j)) → ∃ j, isSSD (k+j))
    (wfRSA : ∀ k, ∃ j, isRSA (k+j))
    (sfRRD : ∀ k, (∀ j, ∃ j', DC (k+j+j') ≠ []) → ∃ j, isRRD (k+j))
    (sfSRA : ∀ k, (∀ j, ∃ j', AC (k+j+j') ≠ []) → ∃ j, isSRA (k+j)) :
    ∃ j, n < RI j := by
  refine abp_liveness_plain SI GI RI SB RB DC AC n isSSD isRSA isRRD isSRA enSSD ?_
    hRRDrel hSRArel ?_ ?_ hinvA hinvB hen hgen0 wfSSD wfRSA sfRRD sfSRA
  · intro j
    rcases hstep j with h | h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (hSSDrel j h))
    · exact Or.inr (Or.inr (Or.inl (hSRArel j h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hRRDrel j h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hRSArel j h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  · intro j hj
    obtain ⟨-, -, -, -, -, ⟨m, -, hm⟩, -⟩ := hSSDrel j hj
    rw [← hm]
    simp
  · intro j hj
    obtain ⟨-, -, -, -, -, -, hm⟩ := hRSArel j hj
    rw [← hm]
    simp
end

-- lemma module ABPTemporalUtil
section
theorem abp_exists_and_ite {α : Type} (P c : Prop) {inst : Decidable c} (a b : α) (hP : P) :
    ∃ s', P ∧ (@ite Prop c inst (a = s') (b = s')) := by
  by_cases h : c
  · exact ⟨a, hP, by rw [if_pos h]⟩
  · exact ⟨b, hP, by rw [if_neg h]⟩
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

-- The model's safety property is the given ABPReceiverValues clause, read in one state.
derive [ReceiverValuesFromSender] from [ABPReceiverValues]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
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
  simp [List.getElem?_append] at *
  grind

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
  intros
  simp [List.getElem?_append] at *
  grind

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
  intros
  simp [List.getElem?_append] at *
  grind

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
  intros
  simp [List.getElem?_append] at *
  grind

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
  intros
  simp [List.getElem?_append] at *
  grind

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
  intros
  simp [List.getElem?_eraseIdx, List.length_eraseIdx] at *
  grind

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
  intros
  simp [List.getElem?_append] at *
  grind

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
  intros
  simp [List.getElem?_eraseIdx, List.length_eraseIdx] at *
  grind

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
  intros
  simp [List.getElem?_eraseIdx, List.length_eraseIdx] at *
  grind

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
  intros
  simp [List.getElem?_eraseIdx, List.length_eraseIdx] at *
  grind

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
  intros
  simp [List.getElem?_eraseIdx, List.length_eraseIdx] at *
  grind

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
  intros
  simp [List.getElem?_eraseIdx, List.length_eraseIdx] at *
  grind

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
  intro hne
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp at *
  grind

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
  intro hne
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp at *
  grind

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
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp at *
  grind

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
  unveil_named [ABPDataCur, ABPPhaseB_dataAllCur, ABPPhaseA_ackNoCur]
  intro hne
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  have h0 : st.senderBit = st.receiverBit → ¬ a = st.senderBit := by
    intro hp
    simpa using h_ABPPhaseA_ackNoCur hp 0 (by simp)
  by_cases ha : (a :: l).head! = st.senderBit
  · rw [if_pos ha]
    simp only [List.head!_cons] at ha
    intro i hi hb
    have hB : st.senderBit ≠ st.receiverBit := fun hp => h0 hp ha
    have := h_ABPPhaseB_dataAllCur hB i hi
    rw [this] at hb
    exact absurd hb (by cases st.senderBit <;> simp)
  · rw [if_neg ha]
    exact h_ABPDataCur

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
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  have h0 : st.senderBit = st.receiverBit → ¬ a = st.senderBit := by
    intro hp
    simpa using h_ABPPhaseA_ackNoCur hp 0 (by simp)
  by_cases ha : (a :: l).head! = st.senderBit
  · rw [if_pos ha]
    simp only [List.head!_cons] at ha
    intro hp
    exact absurd ha (h0 hp)
  · rw [if_neg ha]
    simp only [List.head!_cons] at ha
    exact h_ABPPhaseB_index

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
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  have h0 : st.senderBit = st.receiverBit → ¬ a = st.senderBit := by
    intro hp
    simpa using h_ABPPhaseA_ackNoCur hp 0 (by simp)
  by_cases ha : (a :: l).head! = st.senderBit
  · rw [if_pos ha]
    simp only [List.head!_cons] at ha
    intro hp
    exact absurd ha (h0 hp)
  · rw [if_neg ha]
    simp only [List.head!_cons] at ha
    exact h_ABPPhaseB_dataAllCur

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
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  by_cases ha : (a :: l).head!.bit = st.receiverBit
  · rw [if_pos ha]
    simp only [List.head!_cons] at ha
    have hA : st.senderBit = st.receiverBit := by
      by_contra hB
      have hb0 := h_ABPPhaseB_dataAllCur hB 0 (by simp)
      simp at hb0
      exact hB (by rw [← hb0]; exact ha)
    intro hp
    rw [hA] at hp
    simp at hp
  · rw [if_neg ha]
    simp only [List.head!_cons] at ha
    exact h_ABPPhaseA_ackNoCur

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
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  have h0 : st.senderBit = st.receiverBit → ¬ a = st.senderBit := by
    intro hp
    simpa using h_ABPPhaseA_ackNoCur hp 0 (by simp)
  by_cases ha : (a :: l).head! = st.senderBit
  · rw [if_pos ha]
    simp only [List.head!_cons] at ha
    intro hp i hi
    have hB : st.senderBit ≠ st.receiverBit := by
      intro h
      rw [h] at hp
      simp at hp
    have hi' : i + 1 < (a :: l).length := by simp at hi ⊢; omega
    exact h_ABPPhaseB_ackOrd hB 0 (by simp) (i + 1) hi' (by omega) (by simpa using ha)
  · rw [if_neg ha]
    simp only [List.head!_cons] at ha
    intro hp i hi
    exact h_ABPPhaseA_ackNoCur hp (i + 1) (by simp at hi ⊢; omega)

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
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  by_cases ha : (a :: l).head!.bit = st.receiverBit
  · rw [if_pos ha]
    simp only [List.head!_cons] at ha
    have hA : st.senderBit = st.receiverBit := by
      by_contra hB
      have hb0 := h_ABPPhaseB_dataAllCur hB 0 (by simp)
      simp at hb0
      exact hB (by rw [← hb0]; exact ha)
    intro hp
    rw [hA] at hp
    simp at hp
  · rw [if_neg ha]
    simp only [List.head!_cons] at ha
    exact h_ABPPhaseA_index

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
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  by_cases ha : (a :: l).head!.bit = st.receiverBit
  · rw [if_pos ha]
    simp only [List.head!_cons] at ha
    have hA : st.senderBit = st.receiverBit := by
      by_contra hB
      have hb0 := h_ABPPhaseB_dataAllCur hB 0 (by simp)
      simp at hb0
      exact hB (by rw [← hb0]; exact ha)
    intro hp i hi
    have hb0 : ((a :: l)[0]?.getD default).bit = st.senderBit := by simp [ha, hp]
    exact h_ABPPhaseA_dataOrd hp 0 (by simp) (i + 1) (by simp at hi ⊢; omega) (by omega) hb0
  · rw [if_neg ha]
    simp only [List.head!_cons] at ha
    intro hp i hi
    exact h_ABPPhaseB_dataAllCur hp (i + 1) (by simp at hi ⊢; omega)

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
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  by_cases ha : (a :: l).head!.bit = st.receiverBit
  · rw [if_pos ha]
    simp only [List.head!_cons] at ha
    have hA : st.senderBit = st.receiverBit := by
      by_contra hB
      have hb0 := h_ABPPhaseB_dataAllCur hB 0 (by simp)
      simp at hb0
      exact hB (by rw [← hb0]; exact ha)
    intro hp
    rw [hA] at hp
    simp at hp
  · rw [if_neg ha]
    simp only [List.head!_cons] at ha
    intro hp i hi j hj hij hb
    exact h_ABPPhaseA_dataOrd hp (i + 1) (by simp at hi ⊢; omega) (j + 1) (by simp at hj ⊢; omega) (by omega) hb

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
  unveil_named [ABPReceiverValues, ABPDataCur, ABPPhaseA_index, ABPPhaseB_dataAllCur]
  intro hne
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  by_cases ha : (a :: l).head!.bit = st.receiverBit
  · rw [if_pos ha]
    simp only [List.head!_cons] at ha
    have hA : st.senderBit = st.receiverBit := by
      by_contra hB
      have hb0 := h_ABPPhaseB_dataAllCur hB 0 (by simp)
      simp at hb0
      exact hB (by rw [← hb0]; exact ha)
    have hval : a.value = st.senderArray (th.indexAt st.senderI) := by
      have hc := h_ABPDataCur 0 (by simp)
      simp at hc
      exact hc (by rw [ha, hA])
    have hidx : st.receiverI = st.senderI := h_ABPPhaseA_index hA
    intro j hj
    simp only [List.head!_cons] at hj ⊢
    by_cases hj' : th.indexAt st.receiverI = j
    · rw [if_pos hj'] at hj ⊢
      rw [← hj', hval, hidx]
    · rw [if_neg hj'] at hj ⊢
      exact h_ABPReceiverValues j hj
  · rw [if_neg ha]
    simp only [List.head!_cons] at ha
    exact h_ABPReceiverValues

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
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  by_cases ha : (a :: l).head!.bit = st.receiverBit
  · rw [if_pos ha]
    simp only [List.head!_cons] at ha
    obtain ⟨_, hinv, hcomp⟩ := has
    have hnb : a.value ≠ th.Bot := by
      have hn := h_ABPDataNonBot 0 (by simp)
      simpa using hn
    intro j
    simp only [List.head!_cons]
    by_cases hj' : th.indexAt st.receiverI = j
    · rw [if_pos hj']
      subst hj'
      rw [hcomp]
      simp [hnb]
    · rw [if_neg hj']
      rw [h_ABPRecvArr j]
      have hne' : th.indexRank j ≠ st.receiverI := by
        intro h
        apply hj'
        rw [← h, hinv]
      omega
  · rw [if_neg ha]
    simp only [List.head!_cons] at ha
    exact h_ABPRecvArr
end InVeilProofs

#shrink_vc_premises "results/ablation/ltl-library/proofs/alternating-bit-protocol-ltl-no-proof-mode/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end IvyAlternatingBit
