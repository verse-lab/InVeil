import VeilRefinement.Frontend

/-! Translation of alternating-bit protocol model and its
    ReceiverValuesFromSender and DataDelivery properties. -/
veil module IvyAlternatingBitConcrete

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

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end IvyAlternatingBitConcrete
