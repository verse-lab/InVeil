import VeilRefinement.Frontend

/-! Shared symbolic and executable port of Boulanger.
The process carrier is indexed by the source interval 1..nProcs. Ticket
values cover the natural numbers in the source interpretation, or the
interval 0..maxTicket when the TLC profile bounds the domain. -/

veil module Boulanger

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
function previous : proc → Option ticket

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
  previous S := (none : Option ticket)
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
    let next : ticket :| ticketValue next = ticketValue (maxOf self) + 1
    num self := next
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
    if ticketValue (num self) = 1 then
      unchecked self I := if procId I < procId self then true else false
    else
      unchecked self I := if I ≠ self then true else false
    pc self := PcW1
}

action w1 {
  let self : proc :| True
  require pc self = PcW1
  if i : proc :| unchecked self i then
    nxt self := i
    require ¬ flag (nxt self)
    previous self := (none : Option ticket)
    pc self := PcW2
  else
    pc self := PcCs
}

action w2 {
  let self : proc :| True
  require pc self = PcW2
  if num (nxt self) = zeroTicket ∨
     prec (num self) self (num (nxt self)) (nxt self) ∨
     (previous self ≠ none ∧ some (num (nxt self)) ≠ previous self) then
    unchecked self (nxt self) := false
    if (∃ j, unchecked self j) then
      pc self := PcW1
    else
      pc self := PcCs
  else
    previous self := some (num (nxt self))
    pc self := PcW2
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

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end Boulanger
