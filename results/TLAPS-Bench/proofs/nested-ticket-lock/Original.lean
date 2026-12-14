import VeilRefinement.Frontend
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
import VeilChain
import ShrinkVCPremises

/-! Translation of ivy_examples_ticket_nestedModel.tla and
    ivy_examples_ticket_nestedDefs.tla. -/
veil module IvyNestedTicket

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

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

-- Baseline invariant for the nested ticket lock.
-- Argument: every non-idle thread holds a distinct ticket below nextTicket;
-- a critical thread holds exactly `service`, a waiting one at least `service`.
-- Mutual exclusion then follows from distinctness (derived below).

-- service never passes nextTicket (LeaveCritical: ticket t = service < nextTicket).
-- components: counters
invariant [service_le_next] service ≤ nextTicket

-- TakeTicket hands out nextTicket: it must differ from every held ticket.
-- components: tickets
invariant [held_ticket_lt_next] pc T ≠ Idle → ticket T < nextTicket

-- EnterCritical needs ticket t ≤ service to force ticket t = service.
-- components: tickets
invariant [waiting_ticket_ge_service] pc T = Waiting → service ≤ ticket T

-- The critical thread holds the ticket being served.
-- components: tickets
invariant [critical_ticket_eq_service] pc T = Critical → ticket T = service

-- Held tickets are distinct.
-- components: tickets
invariant [held_tickets_distinct] pc T1 ≠ Idle ∧ pc T2 ≠ Idle ∧ ticket T1 = ticket T2 → T1 = T2

-- Liveness helper: every ticket in [service, nextTicket) is held by a non-idle thread.
-- components: tickets
invariant [pending_tickets_held] ∀ J : Nat, service ≤ J ∧ J < nextTicket → ∃ T, pc T ≠ Idle ∧ ticket T = J

derive [MutualExclusion] from [critical_ticket_eq_service, held_tickets_distinct]
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/nested-ticket-lock/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end IvyNestedTicket
