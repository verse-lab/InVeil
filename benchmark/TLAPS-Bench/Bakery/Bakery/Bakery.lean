import VeilRefinement.Frontend

/-! The original `Bakery.tla` module. Process and ticket numeric domains are carried by injective
order-preserving numeric representations. -/
veil module BakeryBakeryConcrete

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

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end BakeryBakeryConcrete
