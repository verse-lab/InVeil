import VeilRefinement.Frontend

/-! Translation of ivy_examples_ticket_nestedModel.tla and
    ivy_examples_ticket_nestedDefs.tla. -/
veil module IvyNestedTicketConcrete

type thread
enum phase = {Idle, Waiting, Critical}

function pc : thread → phase
individual service : Nat
individual nextTicket : Nat
function ticket : thread → Nat
function remaining : thread → Nat

#gen_state

after_init {
  pc T := Idle
  service := 0
  nextTicket := 0
  ticket T := 0
  remaining T := 0
}

action TakeTicket (t : thread) {
  require pc t = Idle
  pc t := Waiting
  ticket t := nextTicket
  nextTicket := nextTicket + 1
}

action EnterCritical (t : thread) {
  require pc t = Waiting
  require ticket t ≤ service
  pc t := Critical
  remaining t := nextTicket
}

-- TLA+ selects k with c[t] = k + 1. Nat.pred is equivalent for c[t] > 0.
action RunNestedTask (t : thread) {
  require pc t = Critical
  require remaining t > 0
  remaining t := remaining t - 1
}

action LeaveCritical (t : thread) {
  require pc t = Critical
  require remaining t = 0
  pc t := Idle
  service := service + 1
}

safety [MutualExclusion]
  pc T1 = Critical ∧ pc T2 = Critical → T1 = T2

-- `[Next]_vars` allows stuttering even when a thread can step.
action stutter { pure () }

-- Weak fairness is per thread and applies to the union of its actions.
-- Every source step changes a variable, including a nested-task decrement.
temporal (only := verify) [NonStarvation]
  (∀ t : thread, 𝒲ℱ (TakeTicket t ∨ EnterCritical t ∨ RunNestedTask t ∨ LeaveCritical t)) →
  ∀ t : thread, (⌜ pc t = Waiting ⌝ ↝ ⌜ pc t = Critical ⌝)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end IvyNestedTicketConcrete
