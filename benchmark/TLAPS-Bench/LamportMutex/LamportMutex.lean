import VeilRefinement.Frontend
import VeilRefinement.TLA

/-! Revised symbolic port of
LamportMutex_proofs.tla.
Its algorithm is the adjacent LamportMutex_proofs/LamportMutex.tla.
Clocks are Int and the process sort is indexed by 1..nProcs. Source sequences are opaque
extensional finite functions on 1..length, with integer lengths. Reads outside
that interval and Tail of empty sequences have no specified laws. The instance may enable the clock guard from the TLC validation profile. -/

veil module LamportMutex

@[veil_decl] inductive MsgType
| Req
| Ack
| Rel
deriving instance Veil.Enumeration for MsgType

@[veil_decl] structure Msg where
  mtype : MsgType
  mclock : Int

type proc
type msgSeq
instantiate ms : TLA.TSeq Msg msgSeq
open TLA

immutable individual nProcs : Int
immutable individual maxClock : Int
immutable function procNumber : proc → Int
-- The optional search guard matches the TLC profile's FiniteNext action.
immutable individual boundClocks : Bool

function clock : proc → Int
function req : proc → proc → Int
relation ack : proc → proc → Bool
function network : proc → proc → msgSeq
relation crit : proc → Bool

#gen_state
prove_on_instantiation { msgSeq := List Msg }

assumption [nProcs_nonnegative] 0 ≤ nProcs
assumption [procNumberRange] ∀ p, 1 ≤ procNumber p ∧ procNumber p ≤ nProcs
assumption [procNumberInjective] ∀ p q, procNumber p = procNumber q → p = q
assumption [procNumberOnto] ∀ i : Int, 1 ≤ i → i ≤ nProcs → ∃ p, procNumber p = i

assumption [maxClock_nonnegative] 0 ≤ maxClock

assumption [seq_length_nonneg] ∀ s : msgSeq, 0 ≤ TSeq.len s
assumption [seq_empty_length] TSeq.len (TSeq.empty : msgSeq) = 0
assumption [seq_extensional] ∀ s t : msgSeq, TSeq.len s = TSeq.len t →
  (∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i) → s = t
assumption [seq_append_length] ∀ s : msgSeq, ∀ x : Msg, TSeq.len (TSeq.append s x) = TSeq.len s + 1
assumption [seq_append_before] ∀ s : msgSeq, ∀ x : Msg, ∀ i : Int,
  1 ≤ i → i ≤ TSeq.len s → TSeq.nth (TSeq.append s x) i = TSeq.nth s i
assumption [seq_append_last] ∀ s : msgSeq, ∀ x : Msg, TSeq.nth (TSeq.append s x) (TSeq.len s + 1) = x
assumption [seq_tail_length] ∀ s : msgSeq, 0 < TSeq.len s → TSeq.len (TSeq.tail s) = TSeq.len s - 1
assumption [seq_tail_entry] ∀ s : msgSeq, ∀ i : Int,
  1 ≤ i → i < TSeq.len s → TSeq.nth (TSeq.tail s) i = TSeq.nth s (i + 1)

ghost relation beats (p q : proc) :=
  req p q = 0 ∨ req p p < req p q ∨ (req p p = req p q ∧ procNumber p < procNumber q)

after_init {
  clock P := (1 : Int)
  req P Q := (0 : Int)
  ack P Q := false
  network P Q := TSeq.empty
  crit P := false
}

action Request {
  let p : proc :| req p p = 0
  req p p := clock p
  network p R := if p ≠ R
                 then TSeq.append (network p R) (Msg.mk MsgType.Req (clock p))
                 else network p R
  ack p Q := if Q = p then true else false
}

action ReceiveRequest {
  let p : proc :| True
  let q : proc :| q ≠ p ∧ network q p ≠ TSeq.empty
  let m := TSeq.nth (network q p) 1
  require m.mtype = MsgType.Req
  req p q := m.mclock
  let nextClock := if m.mclock > clock p then m.mclock + (1 : Int) else clock p + (1 : Int)
  require ¬ boundClocks ∨ nextClock ≤ maxClock
  clock p := nextClock
  network q p := TSeq.tail (network q p)
  network p q := TSeq.append (network p q) (Msg.mk MsgType.Ack (0 : Int))
}

action ReceiveAck {
  let p : proc :| True
  let q : proc :| q ≠ p ∧ network q p ≠ TSeq.empty
  let m := TSeq.nth (network q p) 1
  require m.mtype = MsgType.Ack
  ack p q := true
  network q p := TSeq.tail (network q p)
}

action Enter {
  let p : proc :| True
  require ∀ q, ack p q
  require ∀ q, q ≠ p → beats p q
  crit p := true
}

action Exit {
  let p : proc :| crit p
  crit p := false
  network p R := if p ≠ R
                 then TSeq.append (network p R) (Msg.mk MsgType.Rel (0 : Int))
                 else network p R
  req p p := (0 : Int)
  ack p Q := false
}

action ReceiveRelease {
  let p : proc :| True
  let q : proc :| q ≠ p ∧ network q p ≠ TSeq.empty
  let m := TSeq.nth (network q p) 1
  require m.mtype = MsgType.Rel
  req p q := (0 : Int)
  network q p := TSeq.tail (network q p)
}

safety [Mutex]
  ∀ p q, crit p ∧ crit q → p = q

safety [BoundedNetwork]
  ∀ p q, TSeq.len (network p q) ≤ 3

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end LamportMutex
