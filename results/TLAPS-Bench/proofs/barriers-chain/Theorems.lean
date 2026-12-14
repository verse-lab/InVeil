import VeilRefinement.Frontend
import VeilRefinement.TLA.FinSet

/-! Translation of `BarriersModel.tla`
    and the `Inv` and `FlushInv` properties of `BarriersDefs.tla` (theorems
    `Invariant` and `FlushInvariant` in `Barriers.tla`).

    `ProcSet` is represented by an abstract process sort with exactly N
    elements. Cardinalities select an explicit finite set by pointwise
    membership. -/

veil module BarriersBarriers

-- The PlusCal labels of process `proc`.
enum pcT = {PcA0, PcA1, PcA2, PcA3, PcA4, PcA5, PcA6, PcA7, PcA8, PcA9,
            PcA10, PcA11, PcA12}

-- `CONSTANT N`. Renamed: a capitalised single letter is an implicitly
-- quantified variable in Veil.
type proc
type procSet
instantiate processSets : TLA.FinSet proc procSet
open TLA

immutable individual nProcs : Nat
immutable function procIndex : proc → Nat

function pc : proc → pcT
individual lock : Int
individual gate_1 : Int
individual gate_2 : Int
individual rdv : Int

#gen_state

-- `ASSUME N_Assumption == N \in Nat \ {0}`
assumption [n_positive] nProcs ≥ 1
assumption [proc_index_bound] ∀ p : proc, procIndex p < nProcs
assumption [proc_index_injective] ∀ p q : proc, procIndex p = procIndex q → p = q
assumption [proc_index_onto] ∀ i : Nat, i < nProcs → ∃ p : proc, procIndex p = i

assumption [set_ext] ∀ s t : procSet,
  (∀ p, FinSet.mem p s = FinSet.mem p t) → s = t
assumption [set_empty] ∀ p : proc, ¬ FinSet.mem p (FinSet.empty : procSet)
assumption [set_insert] ∀ (s : procSet) (p q : proc),
  FinSet.mem q (FinSet.insert p s) ↔ q = p ∨ FinSet.mem q s
assumption [set_remove] ∀ (s : procSet) (p q : proc),
  FinSet.mem q (FinSet.remove p s) ↔ q ≠ p ∧ FinSet.mem q s
assumption [set_card_empty] FinSet.card (FinSet.empty : procSet) = 0
assumption [set_card_insert] ∀ (s : procSet) (p : proc),
  FinSet.card (FinSet.insert p s) = FinSet.card s + if FinSet.mem p s then 0 else 1
assumption [set_card_remove] ∀ (s : procSet) (p : proc),
  FinSet.card (FinSet.remove p s) = FinSet.card s - if FinSet.mem p s then 1 else 0

ghost relation inRdv (p : proc) :=
  pc p = PcA3 ∨ pc p = PcA4 ∨ pc p = PcA5 ∨ pc p = PcA6 ∨ pc p = PcA7 ∨ pc p = PcA8

ghost relation inB1 (p : proc) :=
  pc p = PcA0 ∨ pc p = PcA1 ∨ pc p = PcA2 ∨ pc p = PcA3 ∨ pc p = PcA4 ∨ pc p = PcA5 ∨ pc p = PcA6

ghost relation inB2 (p : proc) :=
  pc p = PcA7 ∨ pc p = PcA8 ∨ pc p = PcA9 ∨ pc p = PcA10 ∨ pc p = PcA11 ∨ pc p = PcA12

ghost relation rdvSet (s : procSet) :=
  ∀ p : proc, FinSet.mem p s ↔ inRdv p

ghost relation b1Set (s : procSet) :=
  ∀ p : proc, FinSet.mem p s ↔ inB1 p

ghost relation b2Set (s : procSet) :=
  ∀ p : proc, FinSet.mem p s ↔ inB2 p

ghost relation someInA0A4 :=
  ∃ p : proc, pc p = PcA0 ∨ pc p = PcA1 ∨ pc p = PcA2 ∨ pc p = PcA3 ∨ pc p = PcA4

ghost relation someInA7A10 :=
  ∃ p : proc, pc p = PcA7 ∨ pc p = PcA8 ∨ pc p = PcA9 ∨ pc p = PcA10

after_init {
  lock := (1 : Int)
  gate_1 := (0 : Int)
  gate_2 := (0 : Int)
  rdv := (0 : Int)
  pc S := PcA0
}

action a0 (self : proc) {
  require pc self = PcA0
  pc self := PcA1
}

action a1 (self : proc) {
  require pc self = PcA1
  require lock = 1
  lock := (0 : Int)
  pc self := PcA2
}

action a2 (self : proc) {
  require pc self = PcA2
  rdv := rdv + (1 : Int)
  pc self := PcA3
}

action a3 (self : proc) {
  require pc self = PcA3
  if rdv = (nProcs : Int) then
    pc self := PcA4
  else
    pc self := PcA5
}

action a4 (self : proc) {
  require pc self = PcA4
  gate_1 := gate_1 + (nProcs : Int)
  pc self := PcA5
}

action a5 (self : proc) {
  require pc self = PcA5
  lock := (1 : Int)
  pc self := PcA6
}

action a6 (self : proc) {
  require pc self = PcA6
  require gate_1 > 0
  gate_1 := gate_1 - (1 : Int)
  pc self := PcA7
}

action a7 (self : proc) {
  require pc self = PcA7
  require lock = 1
  lock := (0 : Int)
  pc self := PcA8
}

action a8 (self : proc) {
  require pc self = PcA8
  rdv := rdv - (1 : Int)
  pc self := PcA9
}

action a9 (self : proc) {
  require pc self = PcA9
  if rdv = 0 then
    pc self := PcA10
  else
    pc self := PcA11
}

action a10 (self : proc) {
  require pc self = PcA10
  gate_2 := gate_2 + (nProcs : Int)
  pc self := PcA11
}

action a11 (self : proc) {
  require pc self = PcA11
  lock := (1 : Int)
  pc self := PcA12
}

action a12 (self : proc) {
  require pc self = PcA12
  require gate_2 > 0
  gate_2 := gate_2 - (1 : Int)
  pc self := PcA0
}

-- `Inv`, conjunct by conjunct.
safety [Gate1Bounds]
  (0 ≤ gate_1 ∧ gate_1 ≤ (nProcs : Int))

safety [Gate2Bounds]
  (0 ≤ gate_2 ∧ gate_2 ≤ (nProcs : Int))

safety [RendezvousCount]
  (∀ s : procSet, rdvSet s → rdv = FinSet.card s)

safety [Gate1HasLeavingProcess]
  (gate_1 > 0 → ∃ p : proc, pc p = PcA5 ∨ pc p = PcA6)

safety [Gate2HasLeavingProcess]
  (gate_2 > 0 → ∃ p : proc, pc p = PcA11 ∨ pc p = PcA12)

safety [OneGateClosed]
  (gate_1 = 0 ∨ gate_2 = 0)

safety [EarlyExcludesLate]
  (someInA0A4 → ¬ someInA7A10)

safety [LateExcludesEarly]
  (someInA7A10 → ¬ someInA0A4)

safety [Gate1AtMostPhaseSize]
  (∀ s : procSet, b1Set s → gate_1 ≤ FinSet.card s)

safety [Gate1ClosedInEarlyPhase]
  (someInA0A4 → gate_1 = 0)

safety [AtA4]
  (∀ p : proc, pc p = PcA4 →
     (rdv = (nProcs : Int) ∧
      ∀ q : proc, p ≠ q → pc q = PcA6))

safety [Gate2AtMostPhaseSize]
  (∀ s : procSet, b2Set s → gate_2 ≤ FinSet.card s)

safety [Gate2ClosedInLatePhase]
  (someInA7A10 → gate_2 = 0)

safety [AtA10]
  (∀ p : proc, pc p = PcA10 →
     (rdv = 0 ∧
      ∀ q : proc, p ≠ q → pc q = PcA12))

-- `FlushInv`
safety [FlushInv]
  (gate_1 > 0 → ∀ s : procSet, b1Set s → gate_1 = FinSet.card s) ∧
  (gate_2 > 0 → ∀ s : procSet, b2Set s → gate_2 = FinSet.card s)

-- Stuttering is part of the concrete source specification.
action stutter { pure () }

ghost relation abstractB1 (p : proc) :=
  pc p ≠ PcA0 ∧ ((pc p ≠ PcA11 ∧ pc p ≠ PcA12) ∨ gate_2 ≤ 0)

ghost relation barrierStep (oldB1 : proc → Bool) :=
  (∀ p, abstractB1 p ↔ oldB1 p) ∨
  (∃ p : proc, ¬ oldB1 p ∧ abstractB1 p ∧
    ∀ q, q ≠ p → (abstractB1 q ↔ oldB1 q)) ∨
  ((∀ p, oldB1 p) ∧ (∀ p, ¬ abstractB1 p))

#gen_spec
-- The source theorem and the exclusion lemmas use the conjunction of these clauses.
def Inv {P PS : Type} [Inhabited P] [DecidableEq P]
    [Inhabited PS] [DecidableEq PS] [TLA.FinSet P PS]
    (th : Theory pcT_IndT P PS) (s : State (FieldAbstractType pcT_IndT P PS)) : Prop :=
  Gate1Bounds th s ∧
  Gate2Bounds th s ∧
  RendezvousCount th s ∧
  Gate1HasLeavingProcess th s ∧
  Gate2HasLeavingProcess th s ∧
  OneGateClosed th s ∧
  EarlyExcludesLate th s ∧
  LateExcludesEarly th s ∧
  Gate1AtMostPhaseSize th s ∧
  Gate1ClosedInEarlyPhase th s ∧
  AtA4 th s ∧
  Gate2AtMostPhaseSize th s ∧
  Gate2ClosedInLatePhase th s ∧
  AtA10 th s

-- The first state implication does not assume TypeOK. An out-of-range
-- label has the same result for every label test, represented by none.
def rawBarrierInv {P PS : Type} [TLA.FinSet P PS]
    (nProcs : Nat) (label : P → Option pcT_IndT) (gate1 gate2 rdv : Int) : Prop :=
  let inLabels (labels : List pcT_IndT) (p : P) := ∃ l ∈ labels, label p = some l
  let members (s : PS) (labels : List pcT_IndT) := ∀ p, FinSet.mem p s ↔ inLabels labels p
  let early := ∃ p, inLabels [PcA0, PcA1, PcA2, PcA3, PcA4] p
  let late := ∃ p, inLabels [PcA7, PcA8, PcA9, PcA10] p
  (0 ≤ gate1 ∧ gate1 ≤ nProcs) ∧
  (0 ≤ gate2 ∧ gate2 ≤ nProcs) ∧
  (∀ s, members s [PcA3, PcA4, PcA5, PcA6, PcA7, PcA8] → rdv = FinSet.card s) ∧
  (gate1 > 0 → ∃ p, inLabels [PcA5, PcA6] p) ∧
  (gate2 > 0 → ∃ p, inLabels [PcA11, PcA12] p) ∧
  (gate1 = 0 ∨ gate2 = 0) ∧
  (early → ¬ late) ∧ (late → ¬ early) ∧
  (∀ s, members s [PcA0, PcA1, PcA2, PcA3, PcA4, PcA5, PcA6] → gate1 ≤ FinSet.card s) ∧
  (early → gate1 = 0) ∧
  (∀ p, label p = some PcA4 → rdv = nProcs ∧ ∀ q, q ≠ p → label q = some PcA6) ∧
  (∀ s, members s [PcA7, PcA8, PcA9, PcA10, PcA11, PcA12] → gate2 ≤ FinSet.card s) ∧
  (late → gate2 = 0) ∧
  (∀ p, label p = some PcA10 → rdv = 0 ∧ ∀ q, q ≠ p → label q = some PcA12)

def exclusionClaim (P PS : Type) [Inhabited P] [DecidableEq P]
    [Inhabited PS] [DecidableEq PS] [TLA.FinSet P PS] : Prop :=
  ∀ (th : Theory pcT_IndT P PS) (label : P → Option pcT_IndT) (gate1 gate2 rdv : Int),
    (relationalTransitionSystem pcT_IndT P PS).assumptions th →
      rawBarrierInv (PS := PS) th.nProcs label gate1 gate2 rdv →
      (¬ ∃ p : P, ∃ l ∈ [PcA0, PcA1, PcA2, PcA3, PcA4], label p = some l) ∨
      (¬ ∃ p : P, ∃ l ∈ [PcA7, PcA8, PcA9, PcA10], label p = some l)

-- The second implication assumes the source TypeOK, including label shape.
def exclusion2Claim (P PS : Type) [Inhabited P] [DecidableEq P]
    [Inhabited PS] [DecidableEq PS] [TLA.FinSet P PS] : Prop :=
  ∀ (th : Theory pcT_IndT P PS) (s : State (FieldAbstractType pcT_IndT P PS)),
    (relationalTransitionSystem pcT_IndT P PS).assumptions th →
      ((s.lock = 0 ∨ s.lock = 1) ∧ 0 ≤ s.gate_1 ∧ 0 ≤ s.gate_2) →
      Inv th s →
      (∀ p : P, s.pc p ∈ [PcA5, PcA6, PcA7, PcA8, PcA9, PcA10, PcA11, PcA12]) ∨
      (∀ p : P, s.pc p ∈ [PcA11, PcA12, PcA0, PcA1, PcA2, PcA3, PcA4, PcA5, PcA6])

theorem_goal [BarrierExclusion]
  exclusionClaim proc procSet
theorem_goal [BarrierExclusion2]
  exclusion2Claim proc procSet

/-! ## Proofs -/

set_option maxHeartbeats 10000000 in
set_option veil.smt.trust false in
prove_theorem_goal_by [BarrierExclusion]
  unfold BarrierExclusion.ProofObligation
  intro pcT _ _ _ proc _ _ procSet _ _ _ th hA
  unfold BarrierExclusion.Predicate
  unfold exclusionClaim
  intro th' label gate1 gate2 rdv hA' hinv
  simp only [rawBarrierInv] at hinv
  obtain ⟨-, -, -, -, -, -, hel, -⟩ := hinv
  exact or_iff_not_imp_left.mpr (fun h => hel (Classical.not_not.mp h))

set_option maxHeartbeats 10000000 in
set_option veil.smt.trust false in
prove_theorem_goal_by [BarrierExclusion2]
  unfold BarrierExclusion2.ProofObligation
  intro pcT _ _ _ proc _ _ procSet _ _ _ th hA
  unfold BarrierExclusion2.Predicate
  unfold exclusion2Claim
  intro th' s hA' htype hinv
  simp only [Inv] at hinv
  obtain ⟨-, -, -, -, -, -, hel, -⟩ := hinv
  change (∃ p, s.pc p = .PcA0 ∨ s.pc p = .PcA1 ∨ s.pc p = .PcA2 ∨ s.pc p = .PcA3 ∨ s.pc p = .PcA4) → ¬ (∃ p, s.pc p = .PcA7 ∨ s.pc p = .PcA8 ∨ s.pc p = .PcA9 ∨ s.pc p = .PcA10) at hel
  by_cases h : ∃ p, s.pc p = .PcA0 ∨ s.pc p = .PcA1 ∨ s.pc p = .PcA2 ∨ s.pc p = .PcA3 ∨ s.pc p = .PcA4
  · have hl := hel h
    right
    intro p
    have hp : ¬ (s.pc p = .PcA7 ∨ s.pc p = .PcA8 ∨ s.pc p = .PcA9 ∨ s.pc p = .PcA10) := fun hp => hl ⟨p, hp⟩
    revert hp
    cases s.pc p <;> decide
  · left
    intro p
    have hp : ¬ (s.pc p = .PcA0 ∨ s.pc p = .PcA1 ∨ s.pc p = .PcA2 ∨ s.pc p = .PcA3 ∨ s.pc p = .PcA4) := fun hp => h ⟨p, hp⟩
    revert hp
    cases s.pc p <;> decide

end BarriersBarriers
