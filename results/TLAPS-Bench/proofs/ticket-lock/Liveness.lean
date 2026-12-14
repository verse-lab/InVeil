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

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [NonStarvation]
  set_option veil.temporal.moduleAtoms true in
    temporal_named_invariants [ticket_lt_next, service_le_ticket, tickets_held]
    tintro hFair t
    -- Stage n: t waits with exactly n tickets still to be served before its own.
    thave hLat : ∀ n : Nat, ⌜ pc t = Waiting ∧ service + n = ticket t ⌝ ↝ ⌜ pc t = Critical ⌝ by
      tclear hInit
      tapply Lentil.leads_to_lattice (show WellFounded (· < ·) from Nat.lt_wfRel.wf)
      tintro n
      by_cases hn : n = 0
      · subst n
        -- t is being served: EnterCritical t stays enabled until t takes it.
        thave hFt := hFair t
        thave hServed : ⌜ pc t = Waiting ∧ ticket t ≤ service ⌝ ↝ ⌜ pc t = Critical ⌝ by
          tclear * - hNext hFt
          trevert hNext hFt
          tapply Lentil.wf1_original'
          tsplit_ands
          all_goals tmonotone
          all_goals unveil_temporal
          all_goals grind
        thave hL : ⌜ pc t = Waiting ∧ service + 0 = ticket t ⌝ ⇒ ⌜ pc t = Waiting ∧ ticket t ≤ service ⌝ by
          tclear * - h_service_le_ticket
          tmonotone
          unveil_temporal
          all_goals grind
        thave hR : ⌜ pc t = Critical ⌝ ⇒ (⌜ pc t = Critical ⌝ ∨ ∃ d : Nat, ⌞ d < 0 ⌟ ∧ ⌜ pc t = Waiting ∧ service + d = ticket t ⌝) by
          tclear * - h_service_le_ticket
          tmonotone
          unveil_temporal
          grind
        tapply Lentil.leads_to_conseq hL hR hServed
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        thave hStep : ⌜ pc t = Waiting ∧ service + (m + 1) = ticket t ⌝ ↝ ⌜ pc t = Waiting ∧ service + m = ticket t ⌝ by
          -- The thread holding ticket `service` is live: waiting or critical.
          thave hSplit : ⌜ pc t = Waiting ∧ service + (m + 1) = ticket t ⌝ ⇒ ∃ u : thread, (⌜ pc t = Waiting ∧ service + (m + 1) = ticket t ∧ ticket u = service ∧ pc u = Waiting ⌝ ∨ ⌜ pc t = Waiting ∧ service + (m + 1) = ticket t ∧ ticket u = service ∧ pc u = Critical ⌝) by
            tclear * - h_ticket_lt_next h_tickets_held
            tmonotone
            unveil_temporal
            have hlt := h_ticket_lt_next t (by grind)
            obtain ⟨u, hu1, hu2⟩ := h_tickets_held s.service ⟨Nat.le_refl _, by omega⟩
            have hc := phase_EnumClass.complete (s.pc u)
            exact ⟨u, by grind⟩
          tapply Lentil.leads_to_conseq_lhs hSplit
          tapply Lentil.leads_to_exists_lhs'
          tintro u
          thave hFu := hFair u
          -- u critical: LeaveCritical u advances service.
          thave hC : ⌜ pc t = Waiting ∧ service + (m + 1) = ticket t ∧ ticket u = service ∧ pc u = Critical ⌝ ↝ ⌜ pc t = Waiting ∧ service + m = ticket t ⌝ by
            tclear * - hNext hFu
            trevert hNext hFu
            tapply Lentil.wf1_original'
            tsplit_ands
            all_goals tmonotone
            all_goals unveil_temporal
            all_goals grind
          -- u waiting with ticket = service: EnterCritical u is enabled.
          thave hW : ⌜ pc t = Waiting ∧ service + (m + 1) = ticket t ∧ ticket u = service ∧ pc u = Waiting ⌝ ↝ (⌜ pc t = Waiting ∧ service + (m + 1) = ticket t ∧ ticket u = service ∧ pc u = Critical ⌝ ∨ ⌜ pc t = Waiting ∧ service + m = ticket t ⌝) by
            tclear * - hNext hFu
            trevert hNext hFu
            tapply Lentil.wf1_original'
            tsplit_ands
            all_goals tmonotone
            all_goals unveil_temporal
            all_goals grind
          thave hRefl : ⌜ pc t = Waiting ∧ service + m = ticket t ⌝ ↝ ⌜ pc t = Waiting ∧ service + m = ticket t ⌝ by
            tapply Lentil.leads_to_refl
          thave hCS := Lentil.leads_to_or_lhs' hC hRefl
          thave hWS := Lentil.leads_to_trans hW hCS
          tapply Lentil.leads_to_or_lhs' hWS hC
        thave hR : ⌜ pc t = Waiting ∧ service + m = ticket t ⌝ ⇒ (⌜ pc t = Critical ⌝ ∨ ∃ d : Nat, ⌞ d < m + 1 ⌟ ∧ ⌜ pc t = Waiting ∧ service + d = ticket t ⌝) by
          tclear * - h_service_le_ticket
          tmonotone
          unveil_temporal
          exact Or.inr ⟨m, by omega, h⟩
        tapply Lentil.leads_to_conseq_rhs hR hStep
    thave hCover : ⌜ pc t = Waiting ⌝ ⇒ ∃ n : Nat, ⌜ pc t = Waiting ∧ service + n = ticket t ⌝ by
      tclear * - h_service_le_ticket
      tmonotone
      unveil_temporal
      have h1 := h_service_le_ticket t (by grind)
      exact ⟨s.ticket t - s.service, h, by omega⟩
    tapply Lentil.leads_to_conseq_lhs hCover
    tapply Lentil.leads_to_exists_lhs' hLat

end IvyTicket
