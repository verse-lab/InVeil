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

set_option maxHeartbeats 40000000 in
set_option veil.smt.trust false in
prove_temporal_by [NonStarvation]
  set_option veil.temporal.moduleAtoms true in
    tintro hFair t
    temporal_named_invariants [held_ticket_lt_next, waiting_ticket_ge_service, critical_ticket_eq_service, held_tickets_distinct, pending_tickets_held]
    tclear hInit
    -- Stage d: t waits and d = ticket t - service.
    thave hMain : ∀ d : Nat, ⌜ pc t = Waiting ∧ ticket t - service = d ⌝ ↝ ⌜ pc t = Critical ⌝ by
      tapply Lentil.leads_to_lattice (show WellFounded (· < ·) from Nat.lt_wfRel.wf)
      tintro d
      by_cases hd : d = 0
      · subst d
        tobtain hFt := hFair t
        tclear * - hNext hFt
        trevert hNext hFt
        tapply Lentil.wf1_original'
        tsplit_ands
        all_goals tmonotone
        all_goals unveil_temporal
        all_goals grind
      · -- d > 0: the ticket `service` is held by some thread u.
        thave hHolder : ⌜ pc t = Waiting ∧ ticket t - service = d ⌝ ⇒ ∃ u, ⌜ pc t = Waiting ∧ ticket t - service = d ∧ pc u ≠ Idle ∧ ticket u = service ⌝ by
          tclear * - h_held_ticket_lt_next h_pending_tickets_held
          tmonotone
          unveil_temporal
          obtain ⟨hw, hdd⟩ := h
          have hlt := h_held_ticket_lt_next t (by grind)
          obtain ⟨T, hT1, hT2⟩ := h_pending_tickets_held s.service ⟨Nat.le_refl _, by omega⟩
          exact ⟨T, hw, hdd, hT1, hT2⟩
        tapply Lentil.leads_to_conseq_lhs hHolder
        tapply Lentil.leads_to_exists_lhs'
        tintro u
        -- Critical holder u: descend on remaining u.
        thave hCrit : ∀ r : Nat, ⌜ pc t = Waiting ∧ ticket t - service = d ∧ pc u = Critical ∧ ticket u = service ∧ remaining u = r ⌝ ↝ (⌜ pc t = Critical ⌝ ∨ ∃ d', ⌞ d' < d ⌟ ∧ ⌜ pc t = Waiting ∧ ticket t - service = d' ⌝) by
          tapply Lentil.leads_to_lattice (show WellFounded (· < ·) from Nat.lt_wfRel.wf)
          tintro r
          tobtain hFu := hFair u
          tclear * - hNext hFu h_critical_ticket_eq_service h_held_tickets_distinct
          trevert hNext hFu
          tapply Lentil.wf1_original'
          tsplit_ands
          all_goals tmonotone
          all_goals unveil_temporal
          all_goals simp -failIfUnchanged only [ExistsAndEq.existsAndEq]
          all_goals grind (splits := 20)
        thave hCritAll := Lentil.leads_to_exists_lhs' hCrit
        -- Waiting holder u: it enters.
        thave hWait : ⌜ pc t = Waiting ∧ ticket t - service = d ∧ pc u = Waiting ∧ ticket u = service ⌝ ↝ ∃ r, ⌜ pc t = Waiting ∧ ticket t - service = d ∧ pc u = Critical ∧ ticket u = service ∧ remaining u = r ⌝ by
          tobtain hFu := hFair u
          tclear * - hNext hFu h_critical_ticket_eq_service h_held_tickets_distinct h_waiting_ticket_ge_service
          trevert hNext hFu
          tapply Lentil.wf1_original'
          tsplit_ands
          all_goals tmonotone
          all_goals unveil_temporal
          all_goals simp -failIfUnchanged only [ExistsAndEq.existsAndEq]
          all_goals grind (splits := 20)
        thave hSplit : ⌜ pc t = Waiting ∧ ticket t - service = d ∧ pc u ≠ Idle ∧ ticket u = service ⌝ ⇒ (⌜ pc t = Waiting ∧ ticket t - service = d ∧ pc u = Waiting ∧ ticket u = service ⌝ ∨ ∃ r, ⌜ pc t = Waiting ∧ ticket t - service = d ∧ pc u = Critical ∧ ticket u = service ∧ remaining u = r ⌝) by
          tclear * -
          tmonotone
          unveil_temporal
          simp -failIfUnchanged only [ExistsAndEq.existsAndEq]
          have hc := phase_EnumClass.complete (s.pc u)
          grind
        tapply Lentil.leads_to_conseq_lhs hSplit
        tapply Lentil.leads_to_or_lhs'
        tsplit_ands
        · tapply Lentil.leads_to_trans hWait hCritAll
        · tapply hCritAll
    thave hCover : ⌜ pc t = Waiting ⌝ ⇒ ∃ d : Nat, ⌜ pc t = Waiting ∧ ticket t - service = d ⌝ by
      tclear * -
      tmonotone
      unveil_temporal
      grind
    tapply Lentil.leads_to_conseq_lhs hCover
    tapply Lentil.leads_to_exists_lhs' hMain

end IvyNestedTicket
