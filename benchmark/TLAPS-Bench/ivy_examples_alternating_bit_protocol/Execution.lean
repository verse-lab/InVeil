import VeilRefinement.Frontend

/-! Executable counterpart for the bounded TLC validation profiles. -/
veil module IvyAlternatingBitConcrete

type value
type index
immutable individual Bot : value
immutable individual DataExample : value

-- The symbolic interpretation covers every natural index. A finite
-- checker can represent an initial interval, with Bot elsewhere.
immutable individual boundedIndices : Bool
immutable individual indexLimit : Nat
immutable function indexRank : index → Nat
immutable function indexAt : Nat → index

-- The closed temporal validation profile caps generation and channel growth.
immutable individual boundedTraffic : Bool
immutable individual generationLimit : Nat
immutable individual channelCapacity : Nat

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
assumption [index_range] ∀ k, boundedIndices → indexRank k ≤ indexLimit
assumption [index_inverse] ∀ k, indexAt (indexRank k) = k
assumption [index_complete] ∀ n : Nat, (¬ boundedIndices ∨ n ≤ indexLimit) →
  indexRank (indexAt n) = n

ghost function senderValue (i : Nat) : value :=
  if ¬ boundedIndices ∨ i ≤ indexLimit then senderArray (indexAt i) else Bot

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
  require ¬ boundedTraffic ∨ senderGenI < generationLimit
  if ¬ boundedIndices ∨ senderGenI ≤ indexLimit then
    senderArray (indexAt senderGenI) := v
  senderGenI := senderGenI + 1
}

action SenderSendData {
  require senderValue senderI ≠ Bot
  require ¬ boundedTraffic ∨ dataChan.length < channelCapacity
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
    if ¬ boundedIndices ∨ receiverI ≤ indexLimit then
      receiverArray (indexAt receiverI) := msg.value
    receiverI := receiverI + 1
}

action ReceiverSendAck {
  require ¬ boundedTraffic ∨ ackChan.length < channelCapacity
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

-- INVEIL_INVARIANTS
#gen_spec
deriving instance DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable, Repr for DataMessage

instance {α : Type} [Inhabited α] : Inhabited (DataMessage α) := ⟨⟨default, false⟩⟩

abbrev ConfiguredTheory (last : Nat) := Theory (Fin 3) (Fin (last + 1))

def configuredTheory (last : Nat) (capped : Bool) : ConfiguredTheory last where
  Bot := 0
  DataExample := 1
  boundedIndices := true
  indexLimit := last
  indexRank i := i.val
  indexAt n := ⟨n % (last + 1), Nat.mod_lt n (Nat.succ_pos last)⟩
  boundedTraffic := capped
  generationLimit := 2
  channelCapacity := 2

theorem configuredAssumptions (last : Nat) (capped : Bool) :
    Assumptions (ρ := ConfiguredTheory last) (Fin 3) (Fin (last + 1))
      (configuredTheory last capped) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (1 : Fin 3) ≠ 0
    decide
  · intro k _
    exact Nat.le_of_lt_succ k.isLt
  · intro k
    apply Fin.ext
    change k.val % (last + 1) = k.val
    exact Nat.mod_eq_of_lt k.isLt
  · intro n h
    change ¬ true = true ∨ n ≤ last at h
    have le : n ≤ last := h.resolve_left (not_not_intro rfl)
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le le)

instance (last : Nat) (capped : Bool) :
    Veil.ModelChecker.Refinement.ConfiguredAssumptions
      (Assumptions (ρ := ConfiguredTheory last) (Fin 3) (Fin (last + 1))
        (configuredTheory last capped)) := ⟨configuredAssumptions last capped⟩

instance (size : Nat) : MultiExtractor.Candidates (fun i : Nat => i < size) where
  find _ := List.range size
  find_iff _ := List.mem_range

-- The interpreted temporal checker evaluates completeness as well as
-- checking the static assumptions of its concrete instance.
instance (th : ConfiguredTheory 2) : Decidable (index_complete th) := by
  change Decidable (∀ n : Nat, (¬ th.boundedIndices = true ∨ n ≤ th.indexLimit) →
    th.indexRank (th.indexAt n) = n)
  by_cases bounded : th.boundedIndices = true
  · refine decidable_of_iff (∀ n : Fin (th.indexLimit + 1),
      th.indexRank (th.indexAt n.val) = n.val) ?_
    constructor
    · intro all n h
      have hn : n ≤ th.indexLimit := h.resolve_left (not_not_intro bounded)
      exact all ⟨n, Nat.lt_succ_of_le hn⟩
    · exact fun all n => all n.val (Or.inr (Nat.le_of_lt_succ n.isLt))
  · apply isFalse
    intro all
    let above := th.indexRank 0 + th.indexRank 1 + th.indexRank 2 + 1
    let slot := th.indexAt above
    have rank : th.indexRank slot = above := all above (Or.inl bounded)
    have cases : slot.val = 0 ∨ slot.val = 1 ∨ slot.val = 2 := by omega
    rcases cases with h | h | h
    · rw [show slot = 0 from Fin.ext h] at rank
      dsimp [above] at rank
      omega
    · rw [show slot = 1 from Fin.ext h] at rank
      dsimp [above] at rank
      omega
    · rw [show slot = 2 from Fin.ext h] at rank
      dsimp [above] at rank
      omega

abbrev validationTheory := configuredTheory 7 false

-- INVEIL_CHECK
#register_module

end IvyAlternatingBitConcrete
