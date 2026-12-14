import VeilRefinement.Frontend
import VeilRefinement.TLA.Sequences

/-! Translation of InnerFIFO_proof/InnerFIFO.tla
    and InnerFIFO_proof/Channel.tla (with InnerFIFO_proofDefs.tla and
    InnerFIFO_proof.tla).
    Target: `TypeCorrect == Spec => []TypeInvariant`.
    The two `Channel` instances `InChan` (chan <- in) and `OutChan`
    (chan <- out) are inlined; each record is split into its three fields.
    `in` is a Lean keyword, so the variable is renamed `inCh` (and `out`
    `outCh` for symmetry). -/
veil module SpecifyingSystemsInnerFIFOConcrete

-- CONSTANT Message
type message
type queue
instantiate qty : TLA.TSeq message queue
open TLA

-- in.val, in.rdy, in.ack
individual inVal : message
individual inRdy : Int
individual inAck : Int
-- out.val, out.rdy, out.ack
individual outVal : message
individual outRdy : Int
individual outAck : Int
-- q : a finite sequence of messages
individual q : queue

#gen_state

prove_on_instantiation { queue := List message }
assumption [queueLenNonnegative] ∀ s : queue, 0 ≤ TSeq.len s
assumption [queueLenEmpty] TSeq.len (TSeq.empty : queue) = 0
assumption [queueLenAppend] ∀ (s : queue) m, TSeq.len (TSeq.append s m) = TSeq.len s + 1
assumption [queueNthAppendBefore] ∀ (s : queue) m i, 1 ≤ i → i ≤ TSeq.len s →
  TSeq.nth (TSeq.append s m) i = TSeq.nth s i
assumption [queueNthAppendLast] ∀ (s : queue) m, TSeq.nth (TSeq.append s m) (TSeq.len s + 1) = m
assumption [queueHead] ∀ s : queue, 0 < TSeq.len s → TSeq.head s = TSeq.nth s 1
assumption [queueLenTail] ∀ s : queue, 0 < TSeq.len s → TSeq.len (TSeq.tail s) = TSeq.len s - 1
assumption [queueNthTail] ∀ (s : queue) i, 0 < TSeq.len s → 1 ≤ i → i ≤ TSeq.len s - 1 →
  TSeq.nth (TSeq.tail s) i = TSeq.nth s (i + 1)
assumption [queueExt] ∀ s t : queue, TSeq.len s = TSeq.len t →
  (∀ i, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i) → s = t

-- Init == InChan!Init /\ OutChan!Init /\ q = << >>
-- Channel!Init == TypeInvariant /\ chan.ack = chan.rdy
after_init {
  let inBit ← pick Bool
  let outBit ← pick Bool
  inVal := *
  inRdy := if inBit then (1 : Int) else (0 : Int)
  inAck := inRdy
  outVal := *
  outRdy := if outBit then (1 : Int) else (0 : Int)
  outAck := outRdy
  q := (TSeq.empty : queue)
}

-- SSend(msg) == InChan!Send(msg) /\ UNCHANGED <<out, q>>
action SSend (msg : message) {
  require inRdy = inAck
  inVal := msg
  inRdy := (1 : Int) - inRdy
}

-- BufRcv == InChan!Rcv /\ q' = Append(q, in.val) /\ UNCHANGED out
action BufRcv {
  require inRdy ≠ inAck
  inAck := (1 : Int) - inAck
  q := TSeq.append q inVal
}

-- BufSend == q # << >> /\ OutChan!Send(Head(q)) /\ q' = Tail(q) /\ UNCHANGED in
action BufSend {
  require 0 < TSeq.len q
  require outRdy = outAck
  outVal := TSeq.head q
  outRdy := (1 : Int) - outRdy
  q := TSeq.tail q
}

-- RRcv == OutChan!Rcv /\ UNCHANGED <<in, q>>
action RRcv {
  require outRdy ≠ outAck
  outAck := (1 : Int) - outAck
}

-- TypeInvariant == InChan!TypeInvariant /\ OutChan!TypeInvariant /\ q \in Seq(Message)
-- Record shapes, `val \in Message` and `q \in Seq(Message)` are sort facts
-- (the abstract sequence sort); the four `\in {0, 1}` ranges remain.
safety [TypeInvariant]
  (inRdy = 0 ∨ inRdy = 1) ∧ (inAck = 0 ∨ inAck = 1) ∧
  (outRdy = 0 ∨ outRdy = 1) ∧ (outAck = 0 ∨ outAck = 1)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end SpecifyingSystemsInnerFIFOConcrete
