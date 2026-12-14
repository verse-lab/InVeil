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
import VeilChain
import ShrinkVCPremises

/-! Shared symbolic and executable port of AtomicBakery.
The process carrier is indexed by the source interval 1..nProcs. Ticket
values cover the natural numbers in the source interpretation, or the
interval 0..maxTicket when the TLC profile bounds the domain. -/

veil module AtomicBakery

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

enum pcT = {PcP1, PcP2, PcP3, PcP4, PcP5, PcP6, PcCs, PcP7}

type proc
type ticket

immutable function procId : proc → Int
immutable function ticketValue : ticket → Int
immutable individual nProcs : Int
immutable individual boundTickets : Bool
immutable individual maxTicket : Int
immutable individual zeroTicket : ticket

function num : proc → ticket
relation flag : proc → Bool
function pc : proc → pcT
relation unread : proc → proc → Bool
function maxOf : proc → ticket
function nxt : proc → proc

#gen_state

assumption [processIds] ∀ p, 1 ≤ procId p
assumption [processIdsInjective] ∀ p q, procId p = procId q → p = q
assumption [ticketValues] ∀ t, 0 ≤ ticketValue t
assumption [ticketValuesInjective] ∀ s t, ticketValue s = ticketValue t → s = t
assumption [zeroTicketValue] ticketValue zeroTicket = 0
assumption [procIdRange] ∀ p, 1 ≤ procId p ∧ procId p ≤ nProcs
assumption [procIdOnto] ∀ i : Int, 1 ≤ i → i ≤ nProcs → ∃ p, procId p = i
assumption [ticketUpperBound] ∀ t, boundTickets → ticketValue t ≤ maxTicket
assumption [ticketRange] ∀ i : Int, 0 ≤ i → (¬ boundTickets ∨ i ≤ maxTicket) →
  ∃ t, ticketValue t = i

-- Source LL(j,i), including its non-strict process-id tie break.
ghost relation LL (j i : proc) :=
  ticketValue (num j) < ticketValue (num i) ∨ (num i = num j ∧ procId j ≤ procId i)

after_init {
  num I := zeroTicket
  flag I := false
  -- Full finite initial choices, with the source domain restrictions
  -- represented by the declared types.
  unread S I := *
  maxOf S := *
  nxt S := *
  pc S := PcP1
}

action p1 {
  let self : proc :| True
  require pc self = PcP1
  unread self I := if I ≠ self then true else false
  maxOf self := zeroTicket
  flag self := true
  pc self := PcP2
}

action p2 {
  let self : proc :| True
  require pc self = PcP2
  if i : proc :| unread self i then
    unread self i := false
    if ticketValue (num i) > ticketValue (maxOf self) then
      maxOf self := num i
    pc self := PcP2
  else
    pc self := PcP3
}

action p3 {
  let self : proc :| True
  require pc self = PcP3
  let next : ticket :| ticketValue next = ticketValue (maxOf self) + 1
  num self := next
  pc self := PcP4
}

action p4 {
  let self : proc :| True
  require pc self = PcP4
  flag self := false
  unread self I := if I ≠ self then true else false
  pc self := PcP5
}

action p5 {
  let self : proc :| True
  require pc self = PcP5
  if i : proc :| unread self i then
    nxt self := i
    require ¬ flag (nxt self)
    pc self := PcP6
  else
    pc self := PcCs
}

action p6 {
  let self : proc :| True
  require pc self = PcP6
  require num (nxt self) = zeroTicket ∨ LL self (nxt self)
  unread self (nxt self) := false
  pc self := PcP5
}

action cs {
  let self : proc :| True
  require pc self = PcCs
  pc self := PcP7
}

action p7 {
  let self : proc :| True
  require pc self = PcP7
  num self := zeroTicket
  pc self := PcP1
}

safety [MutualExclusion]
  ∀ i j : proc, i ≠ j → ¬ (pc i = PcCs ∧ pc j = PcCs)

-- The build's draft invariant
-- Draft invariant for AtomicBakery (version 0).
-- passed(i, j) abbreviates: i ≠ j ∧ (((pc i = PcP5 ∨ pc i = PcP6) ∧ ¬ unread i j) ∨ pc i = PcCs ∨ pc i = PcP7)
-- i.e. i has a ticket and has already got past j in its waiting loop (or is in cs/p7).

-- unread self self is cleared at p1/p4 and never set again before the next p1.
invariant [unreadSelf] ∀ i : proc, pc i ≠ PcP1 → ¬ unread i i

-- num is the zero ticket exactly before a ticket is chosen (p1, p2, p3).
invariant [numZero] ∀ i : proc, num i = zeroTicket ↔ (pc i = PcP1 ∨ pc i = PcP2 ∨ pc i = PcP3)

-- flag is raised exactly in the doorway (p2, p3, p4).
invariant [flagDoorway] ∀ i : proc, flag i ↔ (pc i = PcP2 ∨ pc i = PcP3 ∨ pc i = PcP4)

-- While i waits at p6 on j: j was outside the doorway at i's flag check (p5), so if j
-- has since read num i (p2, i not unread) or finished reading (p3), its max covers num i.
invariant [p6Max] ∀ i j : proc, pc i = PcP6 → nxt i = j →
  ((pc j = PcP2 ∧ ¬ unread j i) ∨ pc j = PcP3) → ticketValue (num i) ≤ ticketValue (maxOf j)

-- If i has passed j, j is not in cs/p7.
invariant [passedNotCs] ∀ i j : proc, i ≠ j →
  (((pc i = PcP5 ∨ pc i = PcP6) ∧ ¬ unread i j) ∨ pc i = PcCs ∨ pc i = PcP7) →
  (pc j ≠ PcCs ∧ pc j ≠ PcP7)

-- If i has passed j and j is reading tickets, j will read num i or already covers it.
invariant [passedP2] ∀ i j : proc, i ≠ j →
  (((pc i = PcP5 ∨ pc i = PcP6) ∧ ¬ unread i j) ∨ pc i = PcCs ∨ pc i = PcP7) →
  pc j = PcP2 → (unread j i ∨ ticketValue (num i) ≤ ticketValue (maxOf j))

-- If i has passed j and j is about to choose its ticket, j's max covers num i.
invariant [passedP3] ∀ i j : proc, i ≠ j →
  (((pc i = PcP5 ∨ pc i = PcP6) ∧ ¬ unread i j) ∨ pc i = PcCs ∨ pc i = PcP7) →
  pc j = PcP3 → ticketValue (num i) ≤ ticketValue (maxOf j)

-- If i has passed j and j holds a ticket, i has priority over j.
invariant [passedLL] ∀ i j : proc, i ≠ j →
  (((pc i = PcP5 ∨ pc i = PcP6) ∧ ¬ unread i j) ∨ pc i = PcCs ∨ pc i = PcP7) →
  (pc j = PcP4 ∨ pc j = PcP5 ∨ pc j = PcP6) → LL i j

-- If i has passed j and j is waiting, j has not passed i.
invariant [passedUnread] ∀ i j : proc, i ≠ j →
  (((pc i = PcP5 ∨ pc i = PcP6) ∧ ¬ unread i j) ∨ pc i = PcCs ∨ pc i = PcP7) →
  (pc j = PcP5 ∨ pc j = PcP6) → unread j i
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/atomic-bakery-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end AtomicBakery
