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

/-! The original `Bakery.tla` module. Process and ticket numeric domains are carried by injective
order-preserving numeric representations. -/

veil module BakeryBakery

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

-- The PlusCal labels of process `p`.
enum pcT = {PcP1, PcP2, PcP3, PcP4, PcP5, PcP6, PcCs, PcP7}

type proc
type ticket

immutable individual nProcs : Int
immutable function procId : proc → Int
immutable function ticketValue : ticket → Int
immutable individual zeroTicket : ticket
immutable individual boundTickets : Bool
immutable individual maxTicket : Int

function num : proc → ticket
relation flag : proc → Bool
function pc : proc → pcT
relation unread : proc → proc → Bool
function maxOf : proc → ticket
function nxt : proc → proc

#gen_state

assumption [processIdsInjective] ∀ p q, procId p = procId q → p = q
assumption [ticketValues] ∀ t, 0 ≤ ticketValue t
assumption [ticketValuesInjective] ∀ s t, ticketValue s = ticketValue t → s = t
assumption [zeroTicketValue] ticketValue zeroTicket = 0
assumption [procIdRange] ∀ p, 1 ≤ procId p ∧ procId p ≤ nProcs
assumption [procIdOnto] ∀ i : Int, 1 ≤ i → i ≤ nProcs → ∃ p, procId p = i
assumption [ticketUpperBound] ∀ t, boundTickets → ticketValue t ≤ maxTicket
assumption [ticketRange] ∀ i : Int, 0 ≤ i → (¬ boundTickets ∨ i ≤ maxTicket) →
  ∃ t, ticketValue t = i

after_init {
  num I := zeroTicket
  flag I := false
  unread S I := *
  maxOf S := *
  nxt S := *
  pc S := PcP1
}

action p1 (self : proc) {
  require pc self = PcP1
  unread self I := I ≠ self
  maxOf self := zeroTicket
  let rep ← pick Bool
  if rep then
    flag self := !flag self
    pc self := PcP1
  else
    flag self := true
    pc self := PcP2
}

action p2 (self : proc) {
  require pc self = PcP2
  if i :| unread self i then
    unread self i := false
    if ticketValue (num i) > ticketValue (maxOf self) then
      maxOf self := num i
    pc self := PcP2
  else
    pc self := PcP3
}

action p3 (self : proc) {
  require pc self = PcP3
  let rep ← pick Bool
  if rep then
    let k ← pick ticket
    num self := k
    pc self := PcP3
  else
    let i : ticket :| ticketValue i > ticketValue (maxOf self)
    num self := i
    pc self := PcP4
}

action p4 (self : proc) {
  require pc self = PcP4
  unread self I := I ≠ self
  let rep ← pick Bool
  if rep then
    flag self := !flag self
    pc self := PcP4
  else
    flag self := false
    pc self := PcP5
}

action p5 (self : proc) {
  require pc self = PcP5
  if i :| unread self i then
    nxt self := i
    require ¬ flag (nxt self)
    pc self := PcP6
  else
    pc self := PcCs
}

-- `LL(self, nxt[self])` inlined.
action p6 (self : proc) {
  require pc self = PcP6
  require num (nxt self) = zeroTicket ∨
          (ticketValue (num self) < ticketValue (num (nxt self)) ∨
            (num (nxt self) = num self ∧ procId self ≤ procId (nxt self)))
  unread self (nxt self) := false
  pc self := PcP5
}

action cs (self : proc) {
  require pc self = PcCs
  pc self := PcP7
}

action p7 (self : proc) {
  require pc self = PcP7
  let rep ← pick Bool
  if rep then
    let k ← pick ticket
    num self := k
    pc self := PcP7
  else
    num self := zeroTicket
    pc self := PcP1
}

-- `MutualExclusion == \A i,j \in P : (i # j) => ~ (pc[i] = "cs" /\ pc[j] = "cs")`
safety [MutualExclusion]
  ∀ i j, i ≠ j → ¬ (pc i = PcCs ∧ pc j = PcCs)

-- The build's draft invariant
-- Draft invariant for the non-atomic Bakery (flickering flag at p1/p4, flickering num at p3/p7).
-- Before(i, j): j will not overtake i (i is ahead of j from j's point of view).

-- The flag is set (stably) while a process scans tickets (p2) and picks its ticket (p3).
invariant [flagSetP2P3] ∀ I, (pc I = PcP2 ∨ pc I = PcP3) → flag I

-- A process past p3 holds a nonzero ticket (p3 picks a value above maxOf, which is ≥ 0).
invariant [numNonZero] ∀ I, (pc I = PcP4 ∨ pc I = PcP5 ∨ pc I = PcP6 ∨ pc I = PcCs) →
  num I ≠ zeroTicket

-- When i waits at p6 on nxt i, and nxt i is (re)computing its ticket and has already read i,
-- nxt i's running maximum already covers i's ticket.
invariant [nxtMax] ∀ I, pc I = PcP6 →
  ((pc (nxt I) = PcP2 ∧ ¬ unread (nxt I) I) ∨ pc (nxt I) = PcP3) →
  ticketValue (num I) ≤ ticketValue (maxOf (nxt I))

-- Every process i at p5/p6 has already passed is behind i: Before(i, j).
invariant [before56] ∀ I J, (pc I = PcP5 ∨ pc I = PcP6) → J ≠ I → ¬ unread I J →
  (pc J = PcP1 ∨ pc J = PcP7 ∨
   (pc J = PcP2 ∧ (unread J I ∨ ticketValue (num I) ≤ ticketValue (maxOf J))) ∨
   (pc J = PcP3 ∧ ticketValue (num I) ≤ ticketValue (maxOf J)) ∨
   ((pc J = PcP4 ∨ pc J = PcP5 ∨ pc J = PcP6) ∧
     (ticketValue (num I) < ticketValue (num J) ∨
       (ticketValue (num I) = ticketValue (num J) ∧ procId I < procId J)) ∧
     (pc J = PcP4 ∨ unread J I)))

-- A process in the critical section is ahead of every other process: Before(i, j).
invariant [beforeCs] ∀ I J, pc I = PcCs → J ≠ I →
  (pc J = PcP1 ∨ pc J = PcP7 ∨
   (pc J = PcP2 ∧ (unread J I ∨ ticketValue (num I) ≤ ticketValue (maxOf J))) ∨
   (pc J = PcP3 ∧ ticketValue (num I) ≤ ticketValue (maxOf J)) ∨
   ((pc J = PcP4 ∨ pc J = PcP5 ∨ pc J = PcP6) ∧
     (ticketValue (num I) < ticketValue (num J) ∨
       (ticketValue (num I) = ticketValue (num J) ∧ procId I < procId J)) ∧
     (pc J = PcP4 ∨ unread J I)))
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/bakery-tlaps-example-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end BakeryBakery
