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

/-! Shared symbolic and executable port of Boulanger.
The process carrier is indexed by the source interval 1..nProcs. Ticket
values cover the natural numbers in the source interpretation, or the
interval 0..maxTicket when the TLC profile bounds the domain. -/

veil module Boulanger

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

-- The build's draft invariant
-- Draft invariant for Boulanger (v0).
-- Before(I,J) ("I is ahead of J") is inlined in waitBefore, csBefore and prevBefore:
--   0 < tv(num I) ∧
--   ( pc J ∈ {ncs, e1, exit}
--   ∨ pc J = e2 ∧ (unchecked J I ∨ tv(num I) ≤ tv(maxOf J))
--   ∨ pc J = e3 ∧ tv(num I) ≤ tv(maxOf J)
--   ∨ pc J ∈ {e4, w1, w2} ∧ prec (num I) I (num J) J ∧ (pc J ∈ {w1, w2} → unchecked J I)
--   ∨ tv(num I) = 1 ∧ procId I < procId J )

-- Representation clauses (single process).
invariant [numZero] (pc I = PcNcs ∨ pc I = PcE1 ∨ pc I = PcE2) → num I = zeroTicket
invariant [numPos] (pc I = PcE4 ∨ pc I = PcW1 ∨ pc I = PcW2 ∨ pc I = PcCs) → 0 < ticketValue (num I)
invariant [flagSet] (pc I = PcE2 ∨ pc I = PcE3) → flag I
invariant [nxtNotSelf] pc I = PcW2 → nxt I ≠ I
invariant [notUncheckedSelf] (pc I = PcE2 ∨ pc I = PcW1 ∨ pc I = PcW2) → ¬ unchecked I I

-- Argument clauses.
-- A process I waiting at w2 on J = nxt I passed the flag check at w1, so J entered e2 afterwards
-- and read num I (or still has I unchecked).
invariant [maxNxt] (pc I = PcW2 ∧ nxt I = J ∧ ((pc J = PcE2 ∧ ¬ unchecked J I) ∨ pc J = PcE3)) →
  ticketValue (num I) ≤ ticketValue (maxOf J)

-- Every process a waiting process has passed is behind it.
invariant [waitBefore] ((pc I = PcW1 ∨ pc I = PcW2) ∧ J ≠ I ∧ ¬ unchecked I J) →
  (0 < ticketValue (num I) ∧
   (pc J = PcNcs ∨ pc J = PcE1 ∨ pc J = PcExit ∨
    (pc J = PcE2 ∧ (unchecked J I ∨ ticketValue (num I) ≤ ticketValue (maxOf J))) ∨
    (pc J = PcE3 ∧ ticketValue (num I) ≤ ticketValue (maxOf J)) ∨
    ((pc J = PcE4 ∨ pc J = PcW1 ∨ pc J = PcW2) ∧ prec (num I) I (num J) J ∧
      ((pc J = PcW1 ∨ pc J = PcW2) → unchecked J I)) ∨
    (ticketValue (num I) = 1 ∧ procId I < procId J)))

-- A process in the critical section is ahead of every other process.
invariant [csBefore] (pc I = PcCs ∧ J ≠ I) →
  (0 < ticketValue (num I) ∧
   (pc J = PcNcs ∨ pc J = PcE1 ∨ pc J = PcExit ∨
    (pc J = PcE2 ∧ (unchecked J I ∨ ticketValue (num I) ≤ ticketValue (maxOf J))) ∨
    (pc J = PcE3 ∧ ticketValue (num I) ≤ ticketValue (maxOf J)) ∨
    ((pc J = PcE4 ∨ pc J = PcW1 ∨ pc J = PcW2) ∧ prec (num I) I (num J) J ∧
      ((pc J = PcW1 ∨ pc J = PcW2) → unchecked J I)) ∨
    (ticketValue (num I) = 1 ∧ procId I < procId J)))

-- When the number of nxt changed since it was read at w2, nxt is behind.
invariant [prevBefore] (pc I = PcW2 ∧ nxt I = J ∧ previous I ≠ none ∧ previous I ≠ some (num J)) →
  (0 < ticketValue (num I) ∧
   (pc J = PcNcs ∨ pc J = PcE1 ∨ pc J = PcExit ∨
    (pc J = PcE2 ∧ (unchecked J I ∨ ticketValue (num I) ≤ ticketValue (maxOf J))) ∨
    (pc J = PcE3 ∧ ticketValue (num I) ≤ ticketValue (maxOf J)) ∨
    ((pc J = PcE4 ∨ pc J = PcW1 ∨ pc J = PcW2) ∧ prec (num I) I (num J) J ∧
      ((pc J = PcW1 ∨ pc J = PcW2) → unchecked J I)) ∨
    (ticketValue (num I) = 1 ∧ procId I < procId J)))
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem e2_prevBefore (ρ : Type) (σ : Type) (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (proc : Type)
    [proc_dec_eq : DecidableEq.{1} proc] [proc_inhabited : Inhabited.{1} proc] (ticket : Type)
    [ticket_dec_eq : DecidableEq.{1} ticket] [ticket_inhabited : Inhabited.{1} ticket] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain pcT proc ticket __veil_f)
          (State.Label.toCodomain pcT proc ticket __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain pcT proc ticket __veil_f)
          (State.Label.toCodomain pcT proc ticket __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory pcT proc ticket) ρ]
    [e2_dec_0 : veil_delta% @Boulanger.e2._veil_dec_type_0 proc χ pcT ticket χ_rep] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@e2.ext ρ σ pcT pcT_dec_eq pcT_inhabited pcT_Enum proc proc_dec_eq proc_inhabited ticket ticket_dec_eq
        ticket_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub e2_dec_0)
      (@Assumptions ρ pcT pcT_dec_eq pcT_inhabited pcT_Enum proc proc_dec_eq proc_inhabited ticket ticket_dec_eq
        ticket_inhabited ρ_sub)
      (@Invariants ρ σ pcT pcT_dec_eq pcT_inhabited pcT_Enum proc proc_dec_eq proc_inhabited ticket ticket_dec_eq
        ticket_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@prevBefore ρ σ pcT pcT_dec_eq pcT_inhabited pcT_Enum proc proc_dec_eq proc_inhabited ticket ticket_dec_eq
        ticket_inhabited χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [prevBefore]
  intro hpc
  split_ifs with hex
  · intro i hi
    split_ifs with hlt <;> intro I hI h1 h2 <;>
    · have hne : self ≠ I := by
        rintro rfl
        grind
      have H := h_prevBefore I (by simpa [hne] using hI) h1 h2
      refine ⟨H.1, ?_⟩
      by_cases hs : self = st.nxt I
      · rw [← hs] at H ⊢
        grind
      · grind
  · intro I hI h1 h2
    have hne : self ≠ I := by
      rintro rfl
      grind
    have H := h_prevBefore I (by simpa [hne] using hI) h1 h2
    have hu : ¬ st.unchecked self I = true := fun h => hex ⟨I, h⟩
    refine ⟨H.1, ?_⟩
    by_cases hs : self = st.nxt I
    · rw [← hs] at H ⊢
      rw [hpc] at H
      simp only [if_true, not_true_eq_false, false_imp_iff, true_and]
      have key : th.ticketValue (st.num I) ≤ th.ticketValue (st.maxOf self) ∨ (th.ticketValue (st.num I) = 1 ∧ th.procId I < th.procId self) := by
        have H2 := H.2
        grind
      grind
    · grind
end InVeilProofs

#shrink_vc_premises "results/TLAPS-Bench/proofs/boulangerie-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end Boulanger
