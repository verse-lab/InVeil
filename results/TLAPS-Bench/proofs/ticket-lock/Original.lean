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

/-! Translation of ivy_examples_ticketModel.tla and
    ivy_examples_ticketDefs.tla. -/
veil module IvyTicket

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

type thread
enum phase = {Idle, Waiting, Critical}

function pc : thread → phase
individual service : Nat
individual nextTicket : Nat
function ticket : thread → Nat

#gen_state

after_init {
  pc T := Idle
  service := 0
  nextTicket := 0
  ticket T := 0
}

action TakeTicket (t : thread) {
  require pc t = Idle
  pc t := Waiting
  ticket t := nextTicket
  nextTicket := nextTicket + 1
}

-- TLA+ quantifies over k, but m[t] = k makes it exactly ticket[t].
action EnterCritical (t : thread) {
  require pc t = Waiting
  require ticket t ≤ service
  pc t := Critical
}

action LeaveCritical (t : thread) {
  require pc t = Critical
  pc t := Idle
  service := service + 1
}

safety [MutualExclusion]
  pc T1 = Critical ∧ pc T2 = Critical → T1 = T2

-- `[Next]_vars` allows stuttering even when a thread can step.
action stutter { pure () }

-- Weak fairness is per thread and applies to the union of its actions.
-- Every source step changes the thread's pc.
temporal (only := verify) [NonStarvation]
  (∀ t : thread, 𝒲ℱ (TakeTicket t ∨ EnterCritical t ∨ LeaveCritical t)) →
  ∀ t : thread, (⌜ pc t = Waiting ⌝ ↝ ⌜ pc t = Critical ⌝)

-- Inductive invariant for the ticket lock (IvyTicket).
-- Argument: a critical thread holds the ticket being served, and live
-- (non-idle) threads hold distinct tickets, so two critical threads coincide.

-- Representation: a live thread's ticket was handed out, so it is below
-- nextTicket. (Needed by TakeTicket: the fresh ticket differs from every live one.)
-- components: tickets
invariant [ticket_lt_next] pc T ≠ Idle → ticket T < nextTicket

-- Argument: live threads hold distinct tickets.
-- components: tickets
invariant [ticket_unique] pc T1 ≠ Idle ∧ pc T2 ≠ Idle ∧ ticket T1 = ticket T2 → T1 = T2

-- Argument: a critical thread is the one being served.
-- components: tickets
invariant [critical_served] pc T = Critical → ticket T = service

-- Representation: a live thread's ticket has not been served yet.
-- (EnterCritical's guard ticket ≤ service then pins ticket = service.)
-- components: tickets
invariant [service_le_ticket] pc T ≠ Idle → service ≤ ticket T

-- Representation: service never overtakes nextTicket
-- (TakeTicket hands out nextTicket, which must be ≥ service).
-- components: tickets
invariant [service_le_next] service ≤ nextTicket

-- Liveness helper: every ticket in [service, nextTicket) is held by a live thread,
-- so the thread being served exists while someone waits behind it.
-- components: tickets
invariant [tickets_held] ∀ K : Nat, service ≤ K ∧ K < nextTicket → ∃ T : thread, pc T ≠ Idle ∧ ticket T = K

-- Mutual exclusion: two critical threads both hold ticket = service.
derive [MutualExclusion] from [ticket_unique, critical_served]
set_option synthInstance.maxHeartbeats 0
#gen_spec
#shrink_vc_premises "results/TLAPS-Bench/proofs/ticket-lock/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end IvyTicket
