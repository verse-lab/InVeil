import VeilRefinement.Frontend

/-! Shared symbolic and executable port of AtomicBakery.
The process carrier is indexed by the source interval 1..nProcs. Ticket
values cover the natural numbers in the source interpretation, or the
interval 0..maxTicket when the TLC profile bounds the domain. -/

veil module AtomicBakery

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

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end AtomicBakery
