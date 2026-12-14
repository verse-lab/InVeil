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

/-! Shared symbolic and executable port of Bakery.
The process carrier is indexed by the source interval 1..nProcs. Ticket
values cover the natural numbers in the source interpretation, or the
interval 0..maxTicket when the TLC profile bounds the domain. -/

veil module Bakery

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

enum pcT = {PcNcs, PcE1, PcE2, PcE3, PcE4, PcW1, PcW2, PcCs, PcExit}

type proc
type ticket

immutable function procId : proc → Int
immutable function ticketValue : ticket → Int
immutable individual nProcs : Int
immutable individual boundTickets : Bool
immutable individual maxTicket : Int
immutable individual zeroTicket : ticket
immutable individual firstProc : proc

function num : proc → ticket
relation flag : proc → Bool
function pc : proc → pcT
relation unchecked : proc → proc → Bool
function maxOf : proc → ticket
function nxt : proc → proc

#gen_state

assumption [processIds] ∀ p, 1 ≤ procId p
assumption [processIdsInjective] ∀ p q, procId p = procId q → p = q
assumption [ticketValues] ∀ t, 0 ≤ ticketValue t
assumption [ticketValuesInjective] ∀ s t, ticketValue s = ticketValue t → s = t
assumption [zeroTicketValue] ticketValue zeroTicket = 0
assumption [firstProcessId] procId firstProc = 1
assumption [procIdRange] ∀ p, 1 ≤ procId p ∧ procId p ≤ nProcs
assumption [procIdOnto] ∀ i : Int, 1 ≤ i → i ≤ nProcs → ∃ p, procId p = i
assumption [ticketUpperBound] ∀ t, boundTickets → ticketValue t ≤ maxTicket
assumption [ticketRange] ∀ i : Int, 0 ≤ i → (¬ boundTickets ∨ i ≤ maxTicket) →
  ∃ t, ticketValue t = i

-- Source tuple operator a \prec b, with its two tuple components explicit.
ghost relation prec (a1 : ticket) (a2 : proc) (b1 : ticket) (b2 : proc) :=
  ticketValue a1 < ticketValue b1 ∨ (a1 = b1 ∧ procId a2 < procId b2)

after_init {
  num I := zeroTicket
  flag I := false
  unchecked S I := false
  maxOf S := zeroTicket
  nxt S := firstProc
  pc S := PcNcs
}

action ncs {
  let self : proc :| True
  require pc self = PcNcs
  pc self := PcE1
}

action e1 {
  let self : proc :| True
  require pc self = PcE1
  let br ← pick Bool
  if br then
    flag self := if flag self then false else true
    pc self := PcE1
  else
    flag self := true
    unchecked self I := if I ≠ self then true else false
    maxOf self := zeroTicket
    pc self := PcE2
}

action e2 {
  let self : proc :| True
  require pc self = PcE2
  if i : proc :| unchecked self i then
    unchecked self i := false
    if ticketValue (num i) > ticketValue (maxOf self) then
      maxOf self := num i
    pc self := PcE2
  else
    pc self := PcE3
}

action e3 {
  let self : proc :| True
  require pc self = PcE3
  let br ← pick Bool
  if br then
    let k ← pick ticket
    num self := k
    pc self := PcE3
  else
    let i : ticket :| ticketValue i > ticketValue (maxOf self)
    num self := i
    pc self := PcE4
}

action e4 {
  let self : proc :| True
  require pc self = PcE4
  let br ← pick Bool
  if br then
    flag self := if flag self then false else true
    pc self := PcE4
  else
    flag self := false
    unchecked self I := if I ≠ self then true else false
    pc self := PcW1
}

action w1 {
  let self : proc :| True
  require pc self = PcW1
  if i : proc :| unchecked self i then
    nxt self := i
    require ¬ flag (nxt self)
    pc self := PcW2
  else
    pc self := PcCs
}

action w2 {
  let self : proc :| True
  require pc self = PcW2
  require num (nxt self) = zeroTicket ∨
          prec (num self) self (num (nxt self)) (nxt self)
  unchecked self (nxt self) := false
  pc self := PcW1
}

action cs {
  let self : proc :| True
  require pc self = PcCs
  pc self := PcExit
}

action exitL {
  let self : proc :| True
  require pc self = PcExit
  let br ← pick Bool
  if br then
    let k ← pick ticket
    num self := k
    pc self := PcExit
  else
    num self := zeroTicket
    pc self := PcNcs
}

safety [MutualExclusion]
  ∀ i j : proc, i ≠ j → ¬ (pc i = PcCs ∧ pc j = PcCs)

-- The build's draft invariant
-- Draft invariant for Bakery (Lamport's TLA+ Bakery inductive invariant, split by J's pc).
-- Representation facts.
invariant [NumZero] (pc I = PcNcs ∨ pc I = PcE1 ∨ pc I = PcE2) → num I = zeroTicket
invariant [NumNonZero] (pc I = PcE4 ∨ pc I = PcW1 ∨ pc I = PcW2 ∨ pc I = PcCs) → num I ≠ zeroTicket
invariant [FlagSet] (pc I = PcE2 ∨ pc I = PcE3) → flag I
invariant [NxtNotSelf] pc I = PcW2 → nxt I ≠ I
invariant [NotUncheckedSelf] (pc I = PcE2 ∨ pc I = PcW1 ∨ pc I = PcW2) → ¬ unchecked I I
-- I waits at w2 on J = nxt I, J was seen with flag down, so if J is still in its
-- doorway scan (e2, I already scanned) or at e3, J's running max covers num I.
invariant [W2Max] pc I = PcW2 → ((pc (nxt I) = PcE2 ∧ ¬ unchecked (nxt I) I) ∨ pc (nxt I) = PcE3) → ticketValue (num I) ≤ ticketValue (maxOf (nxt I))
-- Before(I, J) of the TLA+ proof, for I past J (waiting with J checked, or in cs),
-- one clause per pc of J (ncs/e1/exit: nothing to say).
invariant [BeforeE2] I ≠ J → (((pc I = PcW1 ∨ pc I = PcW2) ∧ ¬ unchecked I J) ∨ pc I = PcCs) → pc J = PcE2 → (unchecked J I ∨ ticketValue (num I) ≤ ticketValue (maxOf J))
invariant [BeforeE3] I ≠ J → (((pc I = PcW1 ∨ pc I = PcW2) ∧ ¬ unchecked I J) ∨ pc I = PcCs) → pc J = PcE3 → ticketValue (num I) ≤ ticketValue (maxOf J)
invariant [BeforePrec] I ≠ J → (((pc I = PcW1 ∨ pc I = PcW2) ∧ ¬ unchecked I J) ∨ pc I = PcCs) → (pc J = PcE4 ∨ pc J = PcW1 ∨ pc J = PcW2) → prec (num I) I (num J) J
invariant [BeforeUnchecked] I ≠ J → (((pc I = PcW1 ∨ pc I = PcW2) ∧ ¬ unchecked I J) ∨ pc I = PcCs) → (pc J = PcW1 ∨ pc J = PcW2) → unchecked J I
invariant [BeforeNotCs] I ≠ J → (((pc I = PcW1 ∨ pc I = PcW2) ∧ ¬ unchecked I J) ∨ pc I = PcCs) → pc J ≠ PcCs
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/bakery-tla-example-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end Bakery
