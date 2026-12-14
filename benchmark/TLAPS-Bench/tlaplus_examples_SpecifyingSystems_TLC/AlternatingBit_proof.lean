import VeilRefinement.Frontend
import VeilRefinement.TLA.Sequences

/-! Translation of AlternatingBit_proof/AlternatingBit.tla
    (with AlternatingBit_proofDefs.tla and AlternatingBit_proof.tla). Target: `TypeCorrect == ABSpec => []ABTypeInv`.
    Fairness (`ABFairness`) is dropped. -/
veil module SpecifyingSystemsAlternatingBitConcrete

-- CONSTANTS Data
type data

-- An element `<<b, d>>` of `msgQ`. The bit is an `Int` so that
-- `msgQ \in Seq({0,1} \X Data)` keeps its violable `{0,1}` part.
@[veil_decl] structure BitMsg (α : Type) where
  bit : Int
  dat : α

type msgSeq
type ackSeq
instantiate msgs : TLA.TSeq (BitMsg data) msgSeq
instantiate acks : TLA.TSeq Int ackSeq
open TLA

individual msgQ : msgSeq
individual ackQ : ackSeq
individual sBit : Int
individual sAck : Int
individual rBit : Int
individual sent : data
individual rcvd : data

#gen_state

prove_on_instantiation { msgSeq := List (BitMsg data), ackSeq := List Int }

assumption [message_len_nonneg] ∀ s : msgSeq, 0 ≤ TSeq.len s
assumption [message_len_empty] TSeq.len (TSeq.empty : msgSeq) = 0
assumption [message_len_append] ∀ (s : msgSeq) (e : BitMsg data), TSeq.len (TSeq.append s e) = TSeq.len s + 1
assumption [message_nth_append_lt] ∀ (s : msgSeq) (e : BitMsg data) (i : Int), 1 ≤ i → i ≤ TSeq.len s → TSeq.nth (TSeq.append s e) i = TSeq.nth s i
assumption [message_nth_append_last] ∀ (s : msgSeq) (e : BitMsg data), TSeq.nth (TSeq.append s e) (TSeq.len s + 1) = e
assumption [message_len_concat] ∀ s t : msgSeq, TSeq.len (TSeq.concat s t) = TSeq.len s + TSeq.len t
assumption [message_nth_concat_left] ∀ (s t : msgSeq) (i : Int), 1 ≤ i → i ≤ TSeq.len s → TSeq.nth (TSeq.concat s t) i = TSeq.nth s i
assumption [message_nth_concat_right] ∀ (s t : msgSeq) (i : Int), TSeq.len s < i → i ≤ TSeq.len s + TSeq.len t → TSeq.nth (TSeq.concat s t) i = TSeq.nth t (i - TSeq.len s)
assumption [message_head_eq] ∀ s : msgSeq, 0 < TSeq.len s → TSeq.head s = TSeq.nth s 1
assumption [message_len_tail] ∀ s : msgSeq, 0 < TSeq.len s → TSeq.len (TSeq.tail s) = TSeq.len s - 1
assumption [message_nth_tail] ∀ (s : msgSeq) (i : Int), 0 < TSeq.len s → 1 ≤ i → i ≤ TSeq.len s - 1 → TSeq.nth (TSeq.tail s) i = TSeq.nth s (i + 1)
assumption [message_len_subSeq] ∀ (s : msgSeq) (lo hi : Int), 0 ≤ hi - lo + 1 → TSeq.len (TSeq.subSeq s lo hi) = hi - lo + 1
assumption [message_len_subSeq_empty] ∀ (s : msgSeq) (lo hi : Int), hi - lo + 1 < 0 → TSeq.len (TSeq.subSeq s lo hi) = 0
assumption [message_nth_subSeq] ∀ (s : msgSeq) (lo hi i : Int), 1 ≤ i → i ≤ hi - lo + 1 → TSeq.nth (TSeq.subSeq s lo hi) i = TSeq.nth s (lo + i - 1)
assumption [message_ext] ∀ (s t : msgSeq), TSeq.len s = TSeq.len t → (∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i) → s = t

assumption [ack_len_nonneg] ∀ s : ackSeq, 0 ≤ TSeq.len s
assumption [ack_len_empty] TSeq.len (TSeq.empty : ackSeq) = 0
assumption [ack_len_append] ∀ (s : ackSeq) (e : Int), TSeq.len (TSeq.append s e) = TSeq.len s + 1
assumption [ack_nth_append_lt] ∀ (s : ackSeq) (e : Int) (i : Int), 1 ≤ i → i ≤ TSeq.len s → TSeq.nth (TSeq.append s e) i = TSeq.nth s i
assumption [ack_nth_append_last] ∀ (s : ackSeq) (e : Int), TSeq.nth (TSeq.append s e) (TSeq.len s + 1) = e
assumption [ack_len_concat] ∀ s t : ackSeq, TSeq.len (TSeq.concat s t) = TSeq.len s + TSeq.len t
assumption [ack_nth_concat_left] ∀ (s t : ackSeq) (i : Int), 1 ≤ i → i ≤ TSeq.len s → TSeq.nth (TSeq.concat s t) i = TSeq.nth s i
assumption [ack_nth_concat_right] ∀ (s t : ackSeq) (i : Int), TSeq.len s < i → i ≤ TSeq.len s + TSeq.len t → TSeq.nth (TSeq.concat s t) i = TSeq.nth t (i - TSeq.len s)
assumption [ack_head_eq] ∀ s : ackSeq, 0 < TSeq.len s → TSeq.head s = TSeq.nth s 1
assumption [ack_len_tail] ∀ s : ackSeq, 0 < TSeq.len s → TSeq.len (TSeq.tail s) = TSeq.len s - 1
assumption [ack_nth_tail] ∀ (s : ackSeq) (i : Int), 0 < TSeq.len s → 1 ≤ i → i ≤ TSeq.len s - 1 → TSeq.nth (TSeq.tail s) i = TSeq.nth s (i + 1)
assumption [ack_len_subSeq] ∀ (s : ackSeq) (lo hi : Int), 0 ≤ hi - lo + 1 → TSeq.len (TSeq.subSeq s lo hi) = hi - lo + 1
assumption [ack_len_subSeq_empty] ∀ (s : ackSeq) (lo hi : Int), hi - lo + 1 < 0 → TSeq.len (TSeq.subSeq s lo hi) = 0
assumption [ack_nth_subSeq] ∀ (s : ackSeq) (lo hi i : Int), 1 ≤ i → i ≤ hi - lo + 1 → TSeq.nth (TSeq.subSeq s lo hi) i = TSeq.nth s (lo + i - 1)
assumption [ack_ext] ∀ (s t : ackSeq), TSeq.len s = TSeq.len t → (∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i) → s = t

after_init {
  msgQ := (TSeq.empty : msgSeq)
  ackQ := (TSeq.empty : ackSeq)
  let initialBit ← pick Bool
  sBit := if initialBit then (1 : Int) else (0 : Int)
  sAck := sBit
  rBit := sBit
  sent := *
  rcvd := *
}

-- SndNewValue(d): msgQ' = Append(msgQ, <<sBit', d>>) with sBit' = 1 - sBit
action SndNewValue (d : data) {
  require sAck = sBit
  sent := d
  msgQ := TSeq.append msgQ (BitMsg.mk ((1 : Int) - sBit) d)
  sBit := (1 : Int) - sBit
}

action ReSndMsg {
  require sAck ≠ sBit
  msgQ := TSeq.append msgQ (BitMsg.mk sBit sent)
}

action RcvMsg {
  require 0 < TSeq.len msgQ
  rBit := (TSeq.head msgQ).bit
  rcvd := (TSeq.head msgQ).dat
  msgQ := TSeq.tail msgQ
}

action SndAck {
  ackQ := TSeq.append ackQ rBit
}

action RcvAck {
  require 0 < TSeq.len ackQ
  sAck := (TSeq.head ackQ)
  ackQ := TSeq.tail ackQ
}

-- Lose(q): \E i \in 1..Len(q) : q' = q with its i-th element removed.
-- The remaining entries are the segments before and after the one-based index.
action LoseMsg {
  require 0 < TSeq.len msgQ
  let i : Int :| 1 ≤ i ∧ i ≤ TSeq.len msgQ
  msgQ := TSeq.concat (TSeq.subSeq msgQ 1 (i - 1)) (TSeq.subSeq msgQ (i + 1) (TSeq.len msgQ))
}

action LoseAck {
  require 0 < TSeq.len ackQ
  let i : Int :| 1 ≤ i ∧ i ≤ TSeq.len ackQ
  ackQ := TSeq.concat (TSeq.subSeq ackQ 1 (i - 1)) (TSeq.subSeq ackQ (i + 1) (TSeq.len ackQ))
}

-- ABTypeInv: `sent, rcvd \in Data`, the sequence shapes and the `Data`
-- component of `msgQ` are sort facts; the `{0,1}` parts remain.
safety [ABTypeInv]
  (∀ i : Int, 1 ≤ i → i ≤ TSeq.len msgQ →
    ((TSeq.nth msgQ i).bit = 0 ∨ (TSeq.nth msgQ i).bit = 1)) ∧
  (∀ i : Int, 1 ≤ i → i ≤ TSeq.len ackQ →
    (TSeq.nth ackQ i = 0 ∨ TSeq.nth ackQ i = 1)) ∧
  (sBit = 0 ∨ sBit = 1) ∧ (sAck = 0 ∨ sAck = 1) ∧ (rBit = 0 ∨ rBit = 1)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end SpecifyingSystemsAlternatingBitConcrete
