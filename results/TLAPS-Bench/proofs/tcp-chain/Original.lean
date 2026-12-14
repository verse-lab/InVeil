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

/-! Translation of `tcp_proof/tcp.tla` and
`tcp_proofDefs.tla`.
Network sequences are extensional finite functions with integer domains 1..length.
Reads, append and subsequence use `TLA.TSeq`, with a list interpretation. -/

veil module tcp

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

type peer

-- States
enum stateT = {LISTEN, CLOSED, SYN_SENT, SYN_RECEIVED, ESTABLISHED,
               FIN_WAIT_1, FIN_WAIT_2, CLOSING, CLOSE_WAIT, LAST_ACK, TIME_WAIT}
-- {"SYN", "SYN,ACK", "ACK", "RST", "FIN"} \cup {"ACKofFIN"}
enum msgT = {SYN, SYN_ACK, ACK, RST, FIN, ACKofFIN}

relation tcb : peer → Bool
function connstate : peer → stateT
-- network : [Peers -> Seq(Msgs)]
type msgSeq
instantiate qs : TLA.TSeq msgT msgSeq
open TLA

function network : peer → msgSeq

#gen_state
prove_on_instantiation { msgSeq := List msgT }

-- Finite-function data laws: DOMAIN s = 1..TSeq.len s.
assumption [seq_length_nonneg] ∀ (s : msgSeq), 0 ≤ TSeq.len s
assumption [seq_empty_length] TSeq.len (TSeq.empty : msgSeq) = 0
assumption [seq_extensional] ∀ (s t : msgSeq), TSeq.len s = TSeq.len t →
  (∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i) → s = t
assumption [seq_append_length] ∀ (s : msgSeq) x, TSeq.len (TSeq.append s x) = TSeq.len s + 1
assumption [seq_append_before] ∀ (s : msgSeq) x (i : Int), 1 ≤ i → i ≤ TSeq.len s →
  TSeq.nth (TSeq.append s x) i = TSeq.nth s i
assumption [seq_append_last] ∀ (s : msgSeq) x, TSeq.nth (TSeq.append s x) (TSeq.len s + 1) = x
-- SubSeq's length, max(0, hi - lo + 1), as two first-order laws: lean-smt cannot
-- translate `max`, and leaves an assumption it cannot translate out of the query.
assumption [subseq_length_pos] ∀ (s : msgSeq) lo hi, 0 ≤ hi - lo + 1 → TSeq.len (TSeq.subSeq s lo hi) = hi - lo + 1
assumption [subseq_length_neg] ∀ (s : msgSeq) lo hi, hi - lo + 1 < 0 → TSeq.len (TSeq.subSeq s lo hi) = 0
assumption [subseq_entry] ∀ (s : msgSeq) lo hi (k : Int), 1 ≤ k → k ≤ hi - lo + 1 →
  TSeq.nth (TSeq.subSeq s lo hi) k = TSeq.nth s (lo + k - 1)

-- ASSUME PeersAssumption == Cardinality(Peers) = 2 (which also gives
-- IsFiniteSet(Peers)): exactly two distinct peers.
assumption [two_peers] ∃ a b : peer, a ≠ b ∧ ∀ c : peer, c = a ∨ c = b

after_init {
  tcb P := false
  connstate P := CLOSED
  network P := TSeq.empty
}

/-! ### User -/

action ACTIVE_OPEN (lcl : peer) (rmt : peer) {
  require lcl ≠ rmt
  require connstate lcl = CLOSED
  network rmt := TSeq.append (network rmt) SYN
  connstate lcl := SYN_SENT
  tcb lcl := true
}

action PASSIVE_OPEN (lcl : peer) (rmt : peer) {
  require lcl ≠ rmt
  require connstate lcl = CLOSED
  connstate lcl := LISTEN
  tcb lcl := true
}

action CLOSE_SYN_SENT (lcl : peer) (rmt : peer) {
  require lcl ≠ rmt
  require connstate lcl = SYN_SENT
  connstate lcl := CLOSED
  tcb lcl := false
}

action CLOSE_SYN_RECEIVED (lcl : peer) (rmt : peer) {
  require lcl ≠ rmt
  require connstate lcl = SYN_RECEIVED
  network rmt := TSeq.append (network rmt) FIN
  connstate lcl := FIN_WAIT_1
}

action CLOSE_LISTEN (lcl : peer) (rmt : peer) {
  require lcl ≠ rmt
  require connstate lcl = LISTEN
  connstate lcl := CLOSED
  tcb lcl := false
}

action CLOSE_ESTABLISHED (lcl : peer) (rmt : peer) {
  require lcl ≠ rmt
  require connstate lcl = ESTABLISHED
  network rmt := TSeq.append (network rmt) FIN
  connstate lcl := FIN_WAIT_1
}

action CLOSE_CLOSE_WAIT (lcl : peer) (rmt : peer) {
  require lcl ≠ rmt
  require connstate lcl = CLOSE_WAIT
  network rmt := TSeq.append (network rmt) FIN
  connstate lcl := LAST_ACK
}

action SEND (lcl : peer) (rmt : peer) {
  require lcl ≠ rmt
  require connstate lcl = LISTEN
  network rmt := TSeq.append (network rmt) SYN
  connstate lcl := SYN_SENT
}

/-! ### System. Singleton prefixes are a nonempty domain plus the first value.
    `Tail` is SubSeq(s, 2, Len(s)), under a nonempty prefix guard.
    With `lcl ≠ rmt` the two `EXCEPT` updates of `network` touch different
    entries, so their order does not matter. -/

-- SynSent, first branch
action SynSentSyn (lcl : peer) (rmt : peer) {
  require lcl ≠ rmt
  require connstate lcl = SYN_SENT
  require 1 ≤ TSeq.len (network lcl) ∧ TSeq.nth (network lcl) 1 = SYN
  network rmt := TSeq.append (network rmt) SYN_ACK
  network lcl := TSeq.subSeq (network lcl) 2 (TSeq.len (network lcl))
  connstate lcl := SYN_RECEIVED
}

-- SynSent, second branch
action SynSentSynAck (lcl : peer) (rmt : peer) {
  require lcl ≠ rmt
  require connstate lcl = SYN_SENT
  require 1 ≤ TSeq.len (network lcl) ∧ TSeq.nth (network lcl) 1 = SYN_ACK
  network rmt := TSeq.append (network rmt) ACK
  network lcl := TSeq.subSeq (network lcl) 2 (TSeq.len (network lcl))
  connstate lcl := ESTABLISHED
}

-- SynReceived, first branch
action SynReceivedRst (lcl : peer) (rmt : peer) {
  require lcl ≠ rmt
  require connstate lcl = SYN_RECEIVED
  require 1 ≤ TSeq.len (network lcl) ∧ TSeq.nth (network lcl) 1 = RST
  network lcl := TSeq.subSeq (network lcl) 2 (TSeq.len (network lcl))
  connstate lcl := LISTEN
}

-- SynReceived, second branch
action SynReceivedAck (lcl : peer) (rmt : peer) {
  require lcl ≠ rmt
  require connstate lcl = SYN_RECEIVED
  require 1 ≤ TSeq.len (network lcl) ∧ TSeq.nth (network lcl) 1 = ACK
  network lcl := TSeq.subSeq (network lcl) 2 (TSeq.len (network lcl))
  connstate lcl := ESTABLISHED
}

action Listen (lcl : peer) (rmt : peer) {
  require lcl ≠ rmt
  require connstate lcl = LISTEN
  require 1 ≤ TSeq.len (network lcl) ∧ TSeq.nth (network lcl) 1 = SYN
  network rmt := TSeq.append (network rmt) SYN_ACK
  network lcl := TSeq.subSeq (network lcl) 2 (TSeq.len (network lcl))
  connstate lcl := SYN_RECEIVED
}

action Established (lcl : peer) (rmt : peer) {
  require lcl ≠ rmt
  require connstate lcl = ESTABLISHED
  require 1 ≤ TSeq.len (network lcl) ∧ TSeq.nth (network lcl) 1 = FIN
  network rmt := TSeq.append (network rmt) ACKofFIN
  network lcl := TSeq.subSeq (network lcl) 2 (TSeq.len (network lcl))
  connstate lcl := CLOSE_WAIT
}

-- FinWait1, first branch
action FinWait1Fin (lcl : peer) (rmt : peer) {
  require lcl ≠ rmt
  require connstate lcl = FIN_WAIT_1
  require 1 ≤ TSeq.len (network lcl) ∧ TSeq.nth (network lcl) 1 = FIN
  network rmt := TSeq.append (network rmt) ACKofFIN
  network lcl := TSeq.subSeq (network lcl) 2 (TSeq.len (network lcl))
  connstate lcl := CLOSING
}

-- FinWait1, second branch
action FinWait1AckOfFin (lcl : peer) (rmt : peer) {
  require lcl ≠ rmt
  require connstate lcl = FIN_WAIT_1
  require 1 ≤ TSeq.len (network lcl) ∧ TSeq.nth (network lcl) 1 = ACKofFIN
  network lcl := TSeq.subSeq (network lcl) 2 (TSeq.len (network lcl))
  connstate lcl := FIN_WAIT_2
}

action FinWait2 (lcl : peer) (rmt : peer) {
  require lcl ≠ rmt
  require connstate lcl = FIN_WAIT_2
  require 1 ≤ TSeq.len (network lcl) ∧ TSeq.nth (network lcl) 1 = FIN
  network rmt := TSeq.append (network rmt) ACKofFIN
  network lcl := TSeq.subSeq (network lcl) 2 (TSeq.len (network lcl))
  connstate lcl := TIME_WAIT
}

action Closing (lcl : peer) (rmt : peer) {
  require lcl ≠ rmt
  require connstate lcl = CLOSING
  require 1 ≤ TSeq.len (network lcl) ∧ TSeq.nth (network lcl) 1 = ACKofFIN
  network lcl := TSeq.subSeq (network lcl) 2 (TSeq.len (network lcl))
  connstate lcl := TIME_WAIT
}

action LastAck (lcl : peer) (rmt : peer) {
  require lcl ≠ rmt
  require connstate lcl = LAST_ACK
  require 1 ≤ TSeq.len (network lcl) ∧ TSeq.nth (network lcl) 1 = ACKofFIN
  network lcl := TSeq.subSeq (network lcl) 2 (TSeq.len (network lcl))
  connstate lcl := CLOSED
}

action TimeWait (lcl : peer) (rmt : peer) {
  require lcl ≠ rmt
  require connstate lcl = TIME_WAIT
  require tcb lcl
  connstate lcl := CLOSED
  tcb lcl := false
}

-- `SubSeq(s, 3, Len(s))` drops the first two elements (`Len(s) ≥ 2` here).
action Note2 (lcl : peer) (rmt : peer) {
  require lcl ≠ rmt
  require connstate lcl = FIN_WAIT_1
  require 2 ≤ TSeq.len (network lcl) ∧ TSeq.nth (network lcl) 1 = FIN ∧ TSeq.nth (network lcl) 2 = ACKofFIN
  network rmt := TSeq.append (network rmt) ACKofFIN
  network lcl := TSeq.subSeq (network lcl) 3 (TSeq.len (network lcl))
  connstate lcl := TIME_WAIT
}

/-! ### Reset == \E local, remote : Note3(local, remote) -/

-- Note3, first branch
action Note3Send (lcl : peer) (rmt : peer) {
  require lcl ≠ rmt
  require tcb lcl
  network rmt := TSeq.append (network rmt) RST
  connstate lcl := TIME_WAIT
}

-- Note3, second branch, `connstate'[local] = "LISTEN"`
action Note3RecvListen (lcl : peer) (rmt : peer) {
  require lcl ≠ rmt
  require 1 ≤ TSeq.len (network lcl) ∧ TSeq.nth (network lcl) 1 = RST
  network lcl := TSeq.subSeq (network lcl) 2 (TSeq.len (network lcl))
  connstate lcl := LISTEN
}

-- Note3, second branch, `connstate'[local] = "CLOSED"`
action Note3RecvClosed (lcl : peer) (rmt : peer) {
  require lcl ≠ rmt
  require 1 ≤ TSeq.len (network lcl) ∧ TSeq.nth (network lcl) 1 = RST
  network lcl := TSeq.subSeq (network lcl) 2 (TSeq.len (network lcl))
  connstate lcl := CLOSED
}

-- Inv == \A local, remote \in {p \in Peers : network[p] = <<>>} :
--   connstate[local] = "ESTABLISHED" <=> connstate[remote] = "ESTABLISHED"
safety [Inv]
  ∀ lcl rmt, network lcl = TSeq.empty → network rmt = TSeq.empty →
    (connstate lcl = ESTABLISHED ↔ connstate rmt = ESTABLISHED)

-- The build's draft invariant
-- The last message in q's inbox is the last message p sent (two peers: q is p's
-- only partner), and p's state fixes what that message was: every action that
-- sends sets the sender's state, and every silent move keeps the set allowed.
-- CLOSED and LISTEN allow any last message, so they have no clause.
invariant [last_syn_sent] ∀ p q, p ≠ q → connstate p = SYN_SENT →
  1 ≤ TSeq.len (network q) → TSeq.nth (network q) (TSeq.len (network q)) = SYN
invariant [last_syn_received] ∀ p q, p ≠ q → connstate p = SYN_RECEIVED →
  1 ≤ TSeq.len (network q) → TSeq.nth (network q) (TSeq.len (network q)) = SYN_ACK
invariant [last_established] ∀ p q, p ≠ q → connstate p = ESTABLISHED →
  1 ≤ TSeq.len (network q) →
  (TSeq.nth (network q) (TSeq.len (network q)) = SYN_ACK ∨
   TSeq.nth (network q) (TSeq.len (network q)) = ACK)
invariant [last_fin_wait_1] ∀ p q, p ≠ q → connstate p = FIN_WAIT_1 →
  1 ≤ TSeq.len (network q) → TSeq.nth (network q) (TSeq.len (network q)) = FIN
invariant [last_fin_wait_2] ∀ p q, p ≠ q → connstate p = FIN_WAIT_2 →
  1 ≤ TSeq.len (network q) → TSeq.nth (network q) (TSeq.len (network q)) = FIN
invariant [last_closing] ∀ p q, p ≠ q → connstate p = CLOSING →
  1 ≤ TSeq.len (network q) → TSeq.nth (network q) (TSeq.len (network q)) = ACKofFIN
invariant [last_close_wait] ∀ p q, p ≠ q → connstate p = CLOSE_WAIT →
  1 ≤ TSeq.len (network q) → TSeq.nth (network q) (TSeq.len (network q)) = ACKofFIN
invariant [last_last_ack] ∀ p q, p ≠ q → connstate p = LAST_ACK →
  1 ≤ TSeq.len (network q) → TSeq.nth (network q) (TSeq.len (network q)) = FIN
invariant [last_time_wait] ∀ p q, p ≠ q → connstate p = TIME_WAIT →
  1 ≤ TSeq.len (network q) →
  (TSeq.nth (network q) (TSeq.len (network q)) = ACKofFIN ∨
   TSeq.nth (network q) (TSeq.len (network q)) = RST)

-- A SYN_RECEIVED peer p whose SYN_ACK q has consumed (q's inbox empty) and whose
-- inbox ends in ACK: q took the SYN_ACK in SYN_SENT, sent that ACK and became
-- ESTABLISHED, and has neither sent since (the ACK is still last) nor consumed
-- (its inbox is empty and p sent nothing after the SYN_ACK).
-- This closes Inv's SynReceivedAck case.
invariant [synrcvd_ack_pending] ∀ p q, p ≠ q → connstate p = SYN_RECEIVED →
  TSeq.len (network q) = 0 → 1 ≤ TSeq.len (network p) →
  TSeq.nth (network p) (TSeq.len (network p)) = ACK → connstate q = ESTABLISHED
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/tcp-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end tcp
