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
import VeilRefinement.Frontend
import VeilRefinement.TLA
import VeilChain
import ShrinkVCPremises

/-! Revised symbolic port of
LamportMutex_proofs.tla.
Its algorithm is the adjacent LamportMutex_proofs/LamportMutex.tla.
Clocks are Int and the process sort is indexed by 1..nProcs. Source sequences are opaque
extensional finite functions on 1..length, with integer lengths. Reads outside
that interval and Tail of empty sequences have no specified laws. The instance may enable the clock guard from the TLC validation profile. -/

veil module LamportMutex

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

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

-- The build's draft invariant
-- Draft invariant for LamportMutex (v0). Channels: network P Q is the FIFO channel P → Q.
-- Each channel holds at most one message of each type (Req, Ack, Rel); a Rel precedes a Req.

-- ── scalar facts ──
invariant [clock_pos] ∀ (P : proc), (1 : Int) ≤ clock P
invariant [req_nonneg] ∀ (P Q : proc), (0 : Int) ≤ req P Q
invariant [req_lt_clock] ∀ (P Q : proc), P ≠ Q → req P Q < clock P
invariant [reqself_le_clock] ∀ (P : proc), req P P ≤ clock P
invariant [ack_req] ∀ (P Q : proc), ack P Q → req P P ≠ (0 : Int)
invariant [req_ackself] ∀ (P : proc), req P P ≠ (0 : Int) → ack P P
invariant [crit_ack] ∀ (P Q : proc), crit P → ack P Q
invariant [crit_beats] ∀ (P Q : proc), crit P → Q ≠ P → beats P Q
-- Q acked P's current request, so Q has recorded it
invariant [ack_seen] ∀ (P Q : proc), P ≠ Q → ack P Q → req Q P = req P P
invariant [self_chan] ∀ (P : proc), TSeq.len (network P P) = (0 : Int)

-- ── messages in flight ──
-- a Req in P → Q carries P's current request
invariant [req_msg_ts] ∀ (P Q : proc) (I : Int), 1 ≤ I → I ≤ TSeq.len (network P Q) →
  (TSeq.nth (network P Q) I).mtype = MsgType.Req → (TSeq.nth (network P Q) I).mclock = req P P
invariant [req_msg_pos] ∀ (P Q : proc) (I : Int), 1 ≤ I → I ≤ TSeq.len (network P Q) →
  (TSeq.nth (network P Q) I).mtype = MsgType.Req → req P P ≠ (0 : Int)
invariant [req_msg_noack] ∀ (P Q : proc) (I : Int), 1 ≤ I → I ≤ TSeq.len (network P Q) →
  (TSeq.nth (network P Q) I).mtype = MsgType.Req → ¬ ack P Q
-- an Ack in Q → P answers P's current request
invariant [ack_msg_noack] ∀ (P Q : proc) (I : Int), 1 ≤ I → I ≤ TSeq.len (network Q P) →
  (TSeq.nth (network Q P) I).mtype = MsgType.Ack → ¬ ack P Q
invariant [ack_msg_req] ∀ (P Q : proc) (I : Int), 1 ≤ I → I ≤ TSeq.len (network Q P) →
  (TSeq.nth (network Q P) I).mtype = MsgType.Ack → req P P ≠ (0 : Int)
invariant [ack_msg_seen] ∀ (P Q : proc) (I : Int), 1 ≤ I → I ≤ TSeq.len (network Q P) →
  (TSeq.nth (network Q P) I).mtype = MsgType.Ack → req Q P = req P P
invariant [req_ack_excl] ∀ (P Q : proc) (I J : Int), 1 ≤ I → I ≤ TSeq.len (network P Q) →
  1 ≤ J → J ≤ TSeq.len (network Q P) →
  (TSeq.nth (network P Q) I).mtype = MsgType.Req → (TSeq.nth (network Q P) J).mtype ≠ MsgType.Ack
-- a Rel in P → Q is from an earlier request of P
invariant [rel_noack] ∀ (P Q : proc) (I : Int), 1 ≤ I → I ≤ TSeq.len (network P Q) →
  (TSeq.nth (network P Q) I).mtype = MsgType.Rel → ¬ ack P Q
invariant [rel_ack_excl] ∀ (P Q : proc) (I J : Int), 1 ≤ I → I ≤ TSeq.len (network P Q) →
  1 ≤ J → J ≤ TSeq.len (network Q P) →
  (TSeq.nth (network P Q) I).mtype = MsgType.Rel → (TSeq.nth (network Q P) J).mtype ≠ MsgType.Ack
invariant [rel_before_req] ∀ (P Q : proc) (I J : Int), 1 ≤ I → I ≤ TSeq.len (network P Q) →
  1 ≤ J → J ≤ TSeq.len (network P Q) →
  (TSeq.nth (network P Q) I).mtype = MsgType.Req → (TSeq.nth (network P Q) J).mtype = MsgType.Rel → J < I
-- at most one message of each type per channel
invariant [uniq_msg] ∀ (P Q : proc) (I J : Int), 1 ≤ I → I ≤ TSeq.len (network P Q) →
  1 ≤ J → J ≤ TSeq.len (network P Q) →
  (TSeq.nth (network P Q) I).mtype = (TSeq.nth (network P Q) J).mtype → I = J
-- timestamps: a request Q sends after acking P's request is later than P's
invariant [ack_beats_req] ∀ (P Q : proc) (I : Int), 1 ≤ I → I ≤ TSeq.len (network Q P) → ack P Q →
  (TSeq.nth (network Q P) I).mtype = MsgType.Req → req P P < (TSeq.nth (network Q P) I).mclock
invariant [ack_then_req] ∀ (P Q : proc) (I J : Int), 1 ≤ I → I ≤ TSeq.len (network Q P) →
  1 ≤ J → J ≤ TSeq.len (network Q P) → I < J →
  (TSeq.nth (network Q P) I).mtype = MsgType.Ack → (TSeq.nth (network Q P) J).mtype = MsgType.Req →
  req P P < (TSeq.nth (network Q P) J).mclock
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/lamport-mutex-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end LamportMutex
