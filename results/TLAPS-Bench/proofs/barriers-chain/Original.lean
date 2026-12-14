import VeilRefinement.Frontend
import VeilRefinement.TLA.FinSet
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

/-! Translation of `BarriersModel.tla`
    and the `Inv` and `FlushInv` properties of `BarriersDefs.tla` (theorems
    `Invariant` and `FlushInvariant` in `Barriers.tla`).

    `ProcSet` is represented by an abstract process sort with exactly N
    elements. Cardinalities select an explicit finite set by pointwise
    membership. See CardinalityEncoding.lean for exactness. -/

veil module BarriersBarriers

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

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

-- lemma module bar_fs_comp
section
theorem bar_fs_comprehension {proc procSet : Type} [TLA.FinSet proc procSet]
    (nProcs : Nat) (procIndex : proc → Nat)
    (h_bound : ∀ p : proc, procIndex p < nProcs)
    (h_inj : ∀ p q : proc, procIndex p = procIndex q → p = q)
    (h_onto : ∀ i < nProcs, ∃ p, procIndex p = i)
    (h_empty : ∀ p : proc, TLA.FinSet.mem p (TLA.FinSet.empty : procSet) = false)
    (h_insert : ∀ (s : procSet) (p q : proc),
      TLA.FinSet.mem q (TLA.FinSet.insert p s) = true ↔ q = p ∨ TLA.FinSet.mem q s = true)
    (P : proc → Prop) :
    ∃ S : procSet, ∀ p : proc, TLA.FinSet.mem p S = true ↔ P p := by
  classical
  have key : ∀ k : Nat, ∃ S : procSet, ∀ p : proc, TLA.FinSet.mem p S = true ↔ (P p ∧ procIndex p < k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨TLA.FinSet.empty, fun p => ?_⟩
      rw [h_empty p]
      simp
    | succ k ih =>
      obtain ⟨S, hS⟩ := ih
      by_cases hk : k < nProcs
      · obtain ⟨q, hq⟩ := h_onto k hk
        by_cases hPq : P q
        · refine ⟨TLA.FinSet.insert q S, fun p => ?_⟩
          rw [h_insert, hS]
          constructor
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨hPq, by omega⟩
            · exact ⟨h1, by omega⟩
          · rintro ⟨h1, h2⟩
            by_cases hp : procIndex p = k
            · left; exact h_inj _ _ (by omega)
            · right; exact ⟨h1, by omega⟩
        · refine ⟨S, fun p => ?_⟩
          rw [hS]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
          · rintro ⟨h1, h2⟩
            by_cases hp : procIndex p = k
            · exfalso; exact hPq (by have := h_inj _ _ (hp.trans hq.symm); subst this; exact h1)
            · exact ⟨h1, by omega⟩
      · refine ⟨S, fun p => ?_⟩
        rw [hS]
        have := h_bound p
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  obtain ⟨S, hS⟩ := key nProcs
  exact ⟨S, fun p => by rw [hS]; exact ⟨fun h => h.1, fun h => ⟨h, h_bound p⟩⟩⟩
end

-- lemma module bar_fs_card
section
theorem bar_fs_card_core1 {proc procSet : Type} [TLA.FinSet proc procSet]
    (n : ℕ) (f : proc → ℕ)
    (h_inj : ∀ (p q : proc), f p = f q → p = q)
    (h_onto : ∀ i < n, ∃ p, f p = i)
    (h_ext : ∀ (s t : procSet), (∀ (p : proc), FinSet.mem p s = FinSet.mem p t) → s = t)
    (h_empty : ∀ (p : proc), FinSet.mem p (FinSet.empty : procSet) = false)
    (h_ins : ∀ (s : procSet) (p q : proc), FinSet.mem q (FinSet.insert p s) = true ↔ q = p ∨ FinSet.mem q s = true)
    (h_rem : ∀ (s : procSet) (p q : proc), FinSet.mem q (FinSet.remove p s) = true ↔ ¬q = p ∧ FinSet.mem q s = true)
    (h_cempty : FinSet.card (FinSet.empty : procSet) = 0)
    (h_cins : ∀ (s : procSet) (p : proc), FinSet.card (FinSet.insert p s) = FinSet.card s + if FinSet.mem p s = true then 0 else 1)
    (h_crem : ∀ (s : procSet) (p : proc), FinSet.card (FinSet.remove p s) = FinSet.card s - if FinSet.mem p s = true then 1 else 0) :
    ∀ k : ℕ, k ≤ n → ∀ S : procSet, (∀ q, FinSet.mem q S = true → f q < k) →
      0 ≤ FinSet.card S ∧ FinSet.card S ≤ (k : ℤ) := by
  intro k
  induction k with
  | zero =>
    intro _ S hS
    have : S = FinSet.empty := by
      apply h_ext
      intro p
      rw [h_empty]
      cases h : FinSet.mem p S
      · rfl
      · have := hS p h; omega
    subst this
    rw [h_cempty]; simp
  | succ k ih =>
    intro hk S hS
    obtain ⟨p, hp⟩ := h_onto k (by omega)
    by_cases hm : FinSet.mem p S = true
    · have hT : ∀ q, FinSet.mem q (FinSet.remove p S) = true → f q < k := by
        intro q hq
        rw [h_rem] at hq
        have h1 := hS q hq.2
        have h2 : f q ≠ k := by
          intro h; apply hq.1; apply h_inj; omega
        omega
      have := ih (by omega) _ hT
      have hc := h_crem S p
      rw [if_pos hm] at hc
      push_cast
      omega
    · have hT : ∀ q, FinSet.mem q S = true → f q < k := by
        intro q hq
        have h1 := hS q hq
        have h2 : f q ≠ k := by
          intro h
          have : q = p := h_inj _ _ (by omega)
          subst this; exact hm hq
        omega
      have := ih (by omega) _ hT
      push_cast
      omega

theorem bar_fs_card_core2 {proc procSet : Type} [TLA.FinSet proc procSet]
    (n : ℕ) (f : proc → ℕ)
    (h_bound : ∀ (p : proc), f p < n)
    (h_inj : ∀ (p q : proc), f p = f q → p = q)
    (h_onto : ∀ i < n, ∃ p, f p = i)
    (h_ext : ∀ (s t : procSet), (∀ (p : proc), FinSet.mem p s = FinSet.mem p t) → s = t)
    (h_empty : ∀ (p : proc), FinSet.mem p (FinSet.empty : procSet) = false)
    (h_ins : ∀ (s : procSet) (p q : proc), FinSet.mem q (FinSet.insert p s) = true ↔ q = p ∨ FinSet.mem q s = true)
    (h_rem : ∀ (s : procSet) (p q : proc), FinSet.mem q (FinSet.remove p s) = true ↔ ¬q = p ∧ FinSet.mem q s = true)
    (h_cempty : FinSet.card (FinSet.empty : procSet) = 0)
    (h_cins : ∀ (s : procSet) (p : proc), FinSet.card (FinSet.insert p s) = FinSet.card s + if FinSet.mem p s = true then 0 else 1)
    (h_crem : ∀ (s : procSet) (p : proc), FinSet.card (FinSet.remove p s) = FinSet.card s - if FinSet.mem p s = true then 1 else 0) :
    ∀ k : ℕ, k ≤ n → ∀ S : procSet, (∀ q, f q < k → FinSet.mem q S = true) →
      (k : ℤ) ≤ FinSet.card S := by
  intro k
  induction k with
  | zero =>
    intro _ S _
    have := bar_fs_card_core1 n f h_inj h_onto h_ext h_empty h_ins h_rem h_cempty h_cins h_crem n le_rfl S
      (fun q _ => h_bound q)
    simp; omega
  | succ k ih =>
    intro hk S hS
    obtain ⟨p, hp⟩ := h_onto k (by omega)
    have hm : FinSet.mem p S = true := hS p (by omega)
    have hT : ∀ q, f q < k → FinSet.mem q (FinSet.remove p S) = true := by
      intro q hq
      rw [h_rem]
      refine ⟨?_, hS q (by omega)⟩
      intro h; subst h; omega
    have := ih (by omega) _ hT
    have hc := h_crem S p
    rw [if_pos hm] at hc
    push_cast
    omega

theorem bar_fs_card_nonneg {proc procSet : Type} [TLA.FinSet proc procSet]
    (n : ℕ) (f : proc → ℕ)
    (h_bound : ∀ (p : proc), f p < n)
    (h_inj : ∀ (p q : proc), f p = f q → p = q)
    (h_onto : ∀ i < n, ∃ p, f p = i)
    (h_ext : ∀ (s t : procSet), (∀ (p : proc), FinSet.mem p s = FinSet.mem p t) → s = t)
    (h_empty : ∀ (p : proc), FinSet.mem p (FinSet.empty : procSet) = false)
    (h_ins : ∀ (s : procSet) (p q : proc), FinSet.mem q (FinSet.insert p s) = true ↔ q = p ∨ FinSet.mem q s = true)
    (h_rem : ∀ (s : procSet) (p q : proc), FinSet.mem q (FinSet.remove p s) = true ↔ ¬q = p ∧ FinSet.mem q s = true)
    (h_cempty : FinSet.card (FinSet.empty : procSet) = 0)
    (h_cins : ∀ (s : procSet) (p : proc), FinSet.card (FinSet.insert p s) = FinSet.card s + if FinSet.mem p s = true then 0 else 1)
    (h_crem : ∀ (s : procSet) (p : proc), FinSet.card (FinSet.remove p s) = FinSet.card s - if FinSet.mem p s = true then 1 else 0)
    (S : procSet) : 0 ≤ FinSet.card S :=
  (bar_fs_card_core1 n f h_inj h_onto h_ext h_empty h_ins h_rem h_cempty h_cins h_crem n le_rfl S
      (fun q _ => h_bound q)).1

theorem bar_fs_card_le_nprocs {proc procSet : Type} [TLA.FinSet proc procSet]
    (n : ℕ) (f : proc → ℕ)
    (h_bound : ∀ (p : proc), f p < n)
    (h_inj : ∀ (p q : proc), f p = f q → p = q)
    (h_onto : ∀ i < n, ∃ p, f p = i)
    (h_ext : ∀ (s t : procSet), (∀ (p : proc), FinSet.mem p s = FinSet.mem p t) → s = t)
    (h_empty : ∀ (p : proc), FinSet.mem p (FinSet.empty : procSet) = false)
    (h_ins : ∀ (s : procSet) (p q : proc), FinSet.mem q (FinSet.insert p s) = true ↔ q = p ∨ FinSet.mem q s = true)
    (h_rem : ∀ (s : procSet) (p q : proc), FinSet.mem q (FinSet.remove p s) = true ↔ ¬q = p ∧ FinSet.mem q s = true)
    (h_cempty : FinSet.card (FinSet.empty : procSet) = 0)
    (h_cins : ∀ (s : procSet) (p : proc), FinSet.card (FinSet.insert p s) = FinSet.card s + if FinSet.mem p s = true then 0 else 1)
    (h_crem : ∀ (s : procSet) (p : proc), FinSet.card (FinSet.remove p s) = FinSet.card s - if FinSet.mem p s = true then 1 else 0)
    (S : procSet) : FinSet.card S ≤ (n : ℤ) :=
  (bar_fs_card_core1 n f h_inj h_onto h_ext h_empty h_ins h_rem h_cempty h_cins h_crem n le_rfl S
      (fun q _ => h_bound q)).2

theorem bar_fs_card_mem_of_eq {proc procSet : Type} [TLA.FinSet proc procSet]
    (n : ℕ) (f : proc → ℕ)
    (h_bound : ∀ (p : proc), f p < n)
    (h_inj : ∀ (p q : proc), f p = f q → p = q)
    (h_onto : ∀ i < n, ∃ p, f p = i)
    (h_ext : ∀ (s t : procSet), (∀ (p : proc), FinSet.mem p s = FinSet.mem p t) → s = t)
    (h_empty : ∀ (p : proc), FinSet.mem p (FinSet.empty : procSet) = false)
    (h_ins : ∀ (s : procSet) (p q : proc), FinSet.mem q (FinSet.insert p s) = true ↔ q = p ∨ FinSet.mem q s = true)
    (h_rem : ∀ (s : procSet) (p q : proc), FinSet.mem q (FinSet.remove p s) = true ↔ ¬q = p ∧ FinSet.mem q s = true)
    (h_cempty : FinSet.card (FinSet.empty : procSet) = 0)
    (h_cins : ∀ (s : procSet) (p : proc), FinSet.card (FinSet.insert p s) = FinSet.card s + if FinSet.mem p s = true then 0 else 1)
    (h_crem : ∀ (s : procSet) (p : proc), FinSet.card (FinSet.remove p s) = FinSet.card s - if FinSet.mem p s = true then 1 else 0)
    (S : procSet) (P : proc) (h : FinSet.card S = (n : ℤ)) : FinSet.mem P S = true := by
  by_contra hne
  have hf : FinSet.mem P S = false := by simpa using hne
  have h1 := h_cins S P
  rw [if_neg (by simp [hf])] at h1
  have := bar_fs_card_le_nprocs n f h_bound h_inj h_onto h_ext h_empty h_ins h_rem h_cempty h_cins h_crem (FinSet.insert P S)
  omega

theorem bar_fs_card_exists_nonmem {proc procSet : Type} [TLA.FinSet proc procSet]
    (n : ℕ) (f : proc → ℕ)
    (h_bound : ∀ (p : proc), f p < n)
    (h_inj : ∀ (p q : proc), f p = f q → p = q)
    (h_onto : ∀ i < n, ∃ p, f p = i)
    (h_ext : ∀ (s t : procSet), (∀ (p : proc), FinSet.mem p s = FinSet.mem p t) → s = t)
    (h_empty : ∀ (p : proc), FinSet.mem p (FinSet.empty : procSet) = false)
    (h_ins : ∀ (s : procSet) (p q : proc), FinSet.mem q (FinSet.insert p s) = true ↔ q = p ∨ FinSet.mem q s = true)
    (h_rem : ∀ (s : procSet) (p q : proc), FinSet.mem q (FinSet.remove p s) = true ↔ ¬q = p ∧ FinSet.mem q s = true)
    (h_cempty : FinSet.card (FinSet.empty : procSet) = 0)
    (h_cins : ∀ (s : procSet) (p : proc), FinSet.card (FinSet.insert p s) = FinSet.card s + if FinSet.mem p s = true then 0 else 1)
    (h_crem : ∀ (s : procSet) (p : proc), FinSet.card (FinSet.remove p s) = FinSet.card s - if FinSet.mem p s = true then 1 else 0)
    (S : procSet) (h : FinSet.card S < (n : ℤ)) : ∃ P, FinSet.mem P S = false := by
  by_contra hne
  push_neg at hne
  have := bar_fs_card_core2 n f h_bound h_inj h_onto h_ext h_empty h_ins h_rem h_cempty h_cins h_crem n le_rfl S
    (fun q _ => by simpa using hne q)
  omega

theorem bar_fs_card_nonmem_of_zero {proc procSet : Type} [TLA.FinSet proc procSet]
    (n : ℕ) (f : proc → ℕ)
    (h_bound : ∀ (p : proc), f p < n)
    (h_inj : ∀ (p q : proc), f p = f q → p = q)
    (h_onto : ∀ i < n, ∃ p, f p = i)
    (h_ext : ∀ (s t : procSet), (∀ (p : proc), FinSet.mem p s = FinSet.mem p t) → s = t)
    (h_empty : ∀ (p : proc), FinSet.mem p (FinSet.empty : procSet) = false)
    (h_ins : ∀ (s : procSet) (p q : proc), FinSet.mem q (FinSet.insert p s) = true ↔ q = p ∨ FinSet.mem q s = true)
    (h_rem : ∀ (s : procSet) (p q : proc), FinSet.mem q (FinSet.remove p s) = true ↔ ¬q = p ∧ FinSet.mem q s = true)
    (h_cempty : FinSet.card (FinSet.empty : procSet) = 0)
    (h_cins : ∀ (s : procSet) (p : proc), FinSet.card (FinSet.insert p s) = FinSet.card s + if FinSet.mem p s = true then 0 else 1)
    (h_crem : ∀ (s : procSet) (p : proc), FinSet.card (FinSet.remove p s) = FinSet.card s - if FinSet.mem p s = true then 1 else 0)
    (S : procSet) (P : proc) (h : FinSet.card S = 0) : FinSet.mem P S = false := by
  by_contra hne
  have hm : FinSet.mem P S = true := by simpa using hne
  have h1 := h_crem S P
  rw [if_pos hm] at h1
  have := bar_fs_card_nonneg n f h_bound h_inj h_onto h_ext h_empty h_ins h_rem h_cempty h_cins h_crem (FinSet.remove P S)
  omega
end

-- ===== Protocol argument: the lock =====
-- The critical sections are a2..a5 (entered by a1) and a8..a11 (entered by a7).
-- Motivation: without mutual exclusion, two processes can sit at a3 with rdv = N and
-- both go to a4, breaking AtA4 (Inv alone is not inductive).

-- A process inside a critical section holds the lock.
invariant [lock_cs] ∀ P : proc,
  (pc P = PcA2 ∨ pc P = PcA3 ∨ pc P = PcA4 ∨ pc P = PcA5 ∨
   pc P = PcA8 ∨ pc P = PcA9 ∨ pc P = PcA10 ∨ pc P = PcA11) → lock = (0 : Int)

-- At most one process is inside a critical section.
invariant [mutex] ∀ P Q : proc,
  (pc P = PcA2 ∨ pc P = PcA3 ∨ pc P = PcA4 ∨ pc P = PcA5 ∨
   pc P = PcA8 ∨ pc P = PcA9 ∨ pc P = PcA10 ∨ pc P = PcA11) →
  (pc Q = PcA2 ∨ pc Q = PcA3 ∨ pc Q = PcA4 ∨ pc Q = PcA5 ∨
   pc Q = PcA8 ∨ pc Q = PcA9 ∨ pc Q = PcA10 ∨ pc Q = PcA11) → P = Q

-- ===== Representation: finite sets of processes =====
-- Facts of the model's FinSet laws and the N-element process sort (procIndex is a
-- bijection onto 0..N-1). They hold in every state and are derived from the
-- assumptions alone (hand proofs by induction over procIndex). They let the solver
-- relate the cardinalities in RendezvousCount / FlushInv across one step.

-- components: sets
invariant [card_nonneg] ∀ S : procSet, (0 : Int) ≤ FinSet.card S
-- components: sets
invariant [card_le_nprocs] ∀ S : procSet, FinSet.card S ≤ (nProcs : Int)
-- components: sets
invariant [mem_of_card_eq_nprocs] ∀ (S : procSet) (P : proc),
  FinSet.card S = (nProcs : Int) → FinSet.mem P S
-- components: sets
invariant [exists_nonmem_of_card_lt] ∀ S : procSet,
  FinSet.card S < (nProcs : Int) → ∃ P : proc, ¬ FinSet.mem P S
-- components: sets
invariant [nonmem_of_card_zero] ∀ (S : procSet) (P : proc),
  FinSet.card S = (0 : Int) → ¬ FinSet.mem P S
-- components: sets
invariant [exists_mem_of_card_pos] ∀ S : procSet,
  (0 : Int) < FinSet.card S → ∃ P : proc, FinSet.mem P S
-- Two sets that differ only in P, which only T contains.
-- components: sets
invariant [card_add_one] ∀ (S T : procSet) (P : proc),
  ¬ FinSet.mem P S → FinSet.mem P T →
  (∀ Q : proc, Q ≠ P → (FinSet.mem Q S ↔ FinSet.mem Q T)) →
  FinSet.card T = FinSet.card S + (1 : Int)
-- The sets the safety clauses count exist in every state (comprehension).
-- Motivation: Gate1HasLeavingProcess / AtA4 / AtA10 need a pre-state set to read
-- FlushInv / RendezvousCount, and no set term occurs in their goals.
-- components: sets
invariant [rdv_set_exists] ∃ S : procSet, rdvSet S
-- components: sets
invariant [b1_set_exists] ∃ S : procSet, b1Set S
-- components: sets
invariant [b2_set_exists] ∃ S : procSet, b2Set S

-- components of RendezvousCount: sets
-- components of FlushInv: sets
-- components of Gate1AtMostPhaseSize: sets
-- components of Gate2AtMostPhaseSize: sets
-- components of Gate1HasLeavingProcess: sets
-- components of Gate2HasLeavingProcess: sets
-- components of AtA4: sets
-- components of AtA10: sets
-- components of OneGateClosed: sets

derive [card_nonneg] from []
derive [card_le_nprocs] from []
derive [mem_of_card_eq_nprocs] from []
derive [exists_nonmem_of_card_lt] from []
derive [nonmem_of_card_zero] from []
derive [exists_mem_of_card_pos] from []
derive [card_add_one] from []
derive [rdv_set_exists] from []
derive [b1_set_exists] from []
derive [b2_set_exists] from []

-- Safety clauses that follow in one state from others.
derive [LateExcludesEarly] from [EarlyExcludesLate]
derive [Gate1AtMostPhaseSize] from [FlushInv, card_nonneg]
derive [Gate2AtMostPhaseSize] from [FlushInv, card_nonneg]
derive [Gate1HasLeavingProcess] from [FlushInv, b1_set_exists, Gate1ClosedInEarlyPhase, exists_mem_of_card_pos]
derive [Gate2HasLeavingProcess] from [FlushInv, b2_set_exists, Gate2ClosedInLatePhase, exists_mem_of_card_pos]
set_option synthInstance.maxHeartbeats 0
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

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem rdv_set_exists_derived (ρ : Type) (σ : Type) (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (proc : Type)
    [proc_dec_eq : DecidableEq.{1} proc] [proc_inhabited : Inhabited.{1} proc] (procSet : Type)
    [procSet_dec_eq : DecidableEq.{1} procSet] [procSet_inhabited : Inhabited.{1} procSet]
    [processSets : TLA.FinSet proc procSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain pcT proc procSet __veil_f)
          (State.Label.toCodomain pcT proc procSet __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain pcT proc procSet __veil_f)
          (State.Label.toCodomain pcT proc procSet __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory pcT proc procSet) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ pcT pcT_dec_eq pcT_inhabited pcT_Enum proc proc_dec_eq proc_inhabited procSet procSet_dec_eq
          procSet_inhabited processSets ρ_sub th) →
        (@rdv_set_exists ρ σ pcT pcT_dec_eq pcT_inhabited pcT_Enum proc proc_dec_eq proc_inhabited procSet
          procSet_dec_eq procSet_inhabited processSets χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named (assumptions := [proc_index_bound, proc_index_injective, proc_index_onto, set_empty, set_insert])
  exact bar_fs_comprehension _ _ h_proc_index_bound h_proc_index_injective h_proc_index_onto h_set_empty h_set_insert _

@[veil]
theorem b1_set_exists_derived (ρ : Type) (σ : Type) (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (proc : Type)
    [proc_dec_eq : DecidableEq.{1} proc] [proc_inhabited : Inhabited.{1} proc] (procSet : Type)
    [procSet_dec_eq : DecidableEq.{1} procSet] [procSet_inhabited : Inhabited.{1} procSet]
    [processSets : TLA.FinSet proc procSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain pcT proc procSet __veil_f)
          (State.Label.toCodomain pcT proc procSet __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain pcT proc procSet __veil_f)
          (State.Label.toCodomain pcT proc procSet __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory pcT proc procSet) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ pcT pcT_dec_eq pcT_inhabited pcT_Enum proc proc_dec_eq proc_inhabited procSet procSet_dec_eq
          procSet_inhabited processSets ρ_sub th) →
        (@b1_set_exists ρ σ pcT pcT_dec_eq pcT_inhabited pcT_Enum proc proc_dec_eq proc_inhabited procSet procSet_dec_eq
          procSet_inhabited processSets χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named (assumptions := [proc_index_bound, proc_index_injective, proc_index_onto, set_empty, set_insert])
  exact bar_fs_comprehension _ _ h_proc_index_bound h_proc_index_injective h_proc_index_onto h_set_empty h_set_insert _

@[veil]
theorem b2_set_exists_derived (ρ : Type) (σ : Type) (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (proc : Type)
    [proc_dec_eq : DecidableEq.{1} proc] [proc_inhabited : Inhabited.{1} proc] (procSet : Type)
    [procSet_dec_eq : DecidableEq.{1} procSet] [procSet_inhabited : Inhabited.{1} procSet]
    [processSets : TLA.FinSet proc procSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain pcT proc procSet __veil_f)
          (State.Label.toCodomain pcT proc procSet __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain pcT proc procSet __veil_f)
          (State.Label.toCodomain pcT proc procSet __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory pcT proc procSet) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ pcT pcT_dec_eq pcT_inhabited pcT_Enum proc proc_dec_eq proc_inhabited procSet procSet_dec_eq
          procSet_inhabited processSets ρ_sub th) →
        (@b2_set_exists ρ σ pcT pcT_dec_eq pcT_inhabited pcT_Enum proc proc_dec_eq proc_inhabited procSet procSet_dec_eq
          procSet_inhabited processSets χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named (assumptions := [proc_index_bound, proc_index_injective, proc_index_onto, set_empty, set_insert])
  exact bar_fs_comprehension _ _ h_proc_index_bound h_proc_index_injective h_proc_index_onto h_set_empty h_set_insert _

@[veil]
theorem card_le_nprocs_derived (ρ : Type) (σ : Type) (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (proc : Type)
    [proc_dec_eq : DecidableEq.{1} proc] [proc_inhabited : Inhabited.{1} proc] (procSet : Type)
    [procSet_dec_eq : DecidableEq.{1} procSet] [procSet_inhabited : Inhabited.{1} procSet]
    [processSets : TLA.FinSet proc procSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain pcT proc procSet __veil_f)
          (State.Label.toCodomain pcT proc procSet __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain pcT proc procSet __veil_f)
          (State.Label.toCodomain pcT proc procSet __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory pcT proc procSet) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ pcT pcT_dec_eq pcT_inhabited pcT_Enum proc proc_dec_eq proc_inhabited procSet procSet_dec_eq
          procSet_inhabited processSets ρ_sub th) →
        (@card_le_nprocs ρ σ pcT pcT_dec_eq pcT_inhabited pcT_Enum proc proc_dec_eq proc_inhabited procSet
          procSet_dec_eq procSet_inhabited processSets χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [] (assumptions := [proc_index_bound, proc_index_injective, proc_index_onto, set_ext, set_empty, set_insert, set_remove, set_card_empty, set_card_insert, set_card_remove])
  intros
  have hi : ∀ (s : procSet) (p : proc), FinSet.card (FinSet.insert p s) = FinSet.card s + if FinSet.mem p s = true then 0 else 1 := by
    intro s p; rw [h_set_card_insert]; split_ifs <;> rfl
  have hr : ∀ (s : procSet) (p : proc), FinSet.card (FinSet.remove p s) = FinSet.card s - if FinSet.mem p s = true then 1 else 0 := by
    intro s p; rw [h_set_card_remove]; split_ifs <;> rfl
  exact bar_fs_card_le_nprocs _ _ h_proc_index_bound h_proc_index_injective h_proc_index_onto h_set_ext h_set_empty h_set_insert h_set_remove h_set_card_empty hi hr _

@[veil]
theorem exists_nonmem_of_card_lt_derived (ρ : Type) (σ : Type) (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (proc : Type)
    [proc_dec_eq : DecidableEq.{1} proc] [proc_inhabited : Inhabited.{1} proc] (procSet : Type)
    [procSet_dec_eq : DecidableEq.{1} procSet] [procSet_inhabited : Inhabited.{1} procSet]
    [processSets : TLA.FinSet proc procSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain pcT proc procSet __veil_f)
          (State.Label.toCodomain pcT proc procSet __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain pcT proc procSet __veil_f)
          (State.Label.toCodomain pcT proc procSet __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory pcT proc procSet) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ pcT pcT_dec_eq pcT_inhabited pcT_Enum proc proc_dec_eq proc_inhabited procSet procSet_dec_eq
          procSet_inhabited processSets ρ_sub th) →
        (@exists_nonmem_of_card_lt ρ σ pcT pcT_dec_eq pcT_inhabited pcT_Enum proc proc_dec_eq proc_inhabited procSet
          procSet_dec_eq procSet_inhabited processSets χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [] (assumptions := [proc_index_bound, proc_index_injective, proc_index_onto, set_ext, set_empty, set_insert, set_remove, set_card_empty, set_card_insert, set_card_remove])
  intro h
  have hi : ∀ (s : procSet) (p : proc), FinSet.card (FinSet.insert p s) = FinSet.card s + if FinSet.mem p s = true then 0 else 1 := by
    intro s p; rw [h_set_card_insert]; split_ifs <;> rfl
  have hr : ∀ (s : procSet) (p : proc), FinSet.card (FinSet.remove p s) = FinSet.card s - if FinSet.mem p s = true then 1 else 0 := by
    intro s p; rw [h_set_card_remove]; split_ifs <;> rfl
  exact bar_fs_card_exists_nonmem _ _ h_proc_index_bound h_proc_index_injective h_proc_index_onto h_set_ext h_set_empty h_set_insert h_set_remove h_set_card_empty hi hr _ h

@[veil]
theorem card_nonneg_derived (ρ : Type) (σ : Type) (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (proc : Type)
    [proc_dec_eq : DecidableEq.{1} proc] [proc_inhabited : Inhabited.{1} proc] (procSet : Type)
    [procSet_dec_eq : DecidableEq.{1} procSet] [procSet_inhabited : Inhabited.{1} procSet]
    [processSets : TLA.FinSet proc procSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain pcT proc procSet __veil_f)
          (State.Label.toCodomain pcT proc procSet __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain pcT proc procSet __veil_f)
          (State.Label.toCodomain pcT proc procSet __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory pcT proc procSet) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ pcT pcT_dec_eq pcT_inhabited pcT_Enum proc proc_dec_eq proc_inhabited procSet procSet_dec_eq
          procSet_inhabited processSets ρ_sub th) →
        (@card_nonneg ρ σ pcT pcT_dec_eq pcT_inhabited pcT_Enum proc proc_dec_eq proc_inhabited procSet procSet_dec_eq
          procSet_inhabited processSets χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [] (assumptions := [proc_index_bound, proc_index_injective, proc_index_onto, set_ext, set_empty, set_insert, set_remove, set_card_empty, set_card_insert, set_card_remove])
  intros
  have hi : ∀ (s : procSet) (p : proc), FinSet.card (FinSet.insert p s) = FinSet.card s + if FinSet.mem p s = true then 0 else 1 := by
    intro s p; rw [h_set_card_insert]; split_ifs <;> rfl
  have hr : ∀ (s : procSet) (p : proc), FinSet.card (FinSet.remove p s) = FinSet.card s - if FinSet.mem p s = true then 1 else 0 := by
    intro s p; rw [h_set_card_remove]; split_ifs <;> rfl
  exact bar_fs_card_nonneg _ _ h_proc_index_bound h_proc_index_injective h_proc_index_onto h_set_ext h_set_empty h_set_insert h_set_remove h_set_card_empty hi hr _

@[veil]
theorem mem_of_card_eq_nprocs_derived (ρ : Type) (σ : Type) (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (proc : Type)
    [proc_dec_eq : DecidableEq.{1} proc] [proc_inhabited : Inhabited.{1} proc] (procSet : Type)
    [procSet_dec_eq : DecidableEq.{1} procSet] [procSet_inhabited : Inhabited.{1} procSet]
    [processSets : TLA.FinSet proc procSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain pcT proc procSet __veil_f)
          (State.Label.toCodomain pcT proc procSet __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain pcT proc procSet __veil_f)
          (State.Label.toCodomain pcT proc procSet __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory pcT proc procSet) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ pcT pcT_dec_eq pcT_inhabited pcT_Enum proc proc_dec_eq proc_inhabited procSet procSet_dec_eq
          procSet_inhabited processSets ρ_sub th) →
        (@mem_of_card_eq_nprocs ρ σ pcT pcT_dec_eq pcT_inhabited pcT_Enum proc proc_dec_eq proc_inhabited procSet
          procSet_dec_eq procSet_inhabited processSets χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [] (assumptions := [proc_index_bound, proc_index_injective, proc_index_onto, set_ext, set_empty, set_insert, set_remove, set_card_empty, set_card_insert, set_card_remove])
  intros
  have hi : ∀ (s : procSet) (p : proc), FinSet.card (FinSet.insert p s) = FinSet.card s + if FinSet.mem p s = true then 0 else 1 := by
    intro s p; rw [h_set_card_insert]; split_ifs <;> rfl
  have hr : ∀ (s : procSet) (p : proc), FinSet.card (FinSet.remove p s) = FinSet.card s - if FinSet.mem p s = true then 1 else 0 := by
    intro s p; rw [h_set_card_remove]; split_ifs <;> rfl
  exact bar_fs_card_mem_of_eq _ _ h_proc_index_bound h_proc_index_injective h_proc_index_onto h_set_ext h_set_empty h_set_insert h_set_remove h_set_card_empty hi hr _ _ ‹_›

@[veil]
theorem nonmem_of_card_zero_derived (ρ : Type) (σ : Type) (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (proc : Type)
    [proc_dec_eq : DecidableEq.{1} proc] [proc_inhabited : Inhabited.{1} proc] (procSet : Type)
    [procSet_dec_eq : DecidableEq.{1} procSet] [procSet_inhabited : Inhabited.{1} procSet]
    [processSets : TLA.FinSet proc procSet] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain pcT proc procSet __veil_f)
          (State.Label.toCodomain pcT proc procSet __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain pcT proc procSet __veil_f)
          (State.Label.toCodomain pcT proc procSet __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory pcT proc procSet) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ pcT pcT_dec_eq pcT_inhabited pcT_Enum proc proc_dec_eq proc_inhabited procSet procSet_dec_eq
          procSet_inhabited processSets ρ_sub th) →
        (@nonmem_of_card_zero ρ σ pcT pcT_dec_eq pcT_inhabited pcT_Enum proc proc_dec_eq proc_inhabited procSet
          procSet_dec_eq procSet_inhabited processSets χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [] (assumptions := [proc_index_bound, proc_index_injective, proc_index_onto, set_ext, set_empty, set_insert, set_remove, set_card_empty, set_card_insert, set_card_remove])
  intros
  have hi : ∀ (s : procSet) (p : proc), FinSet.card (FinSet.insert p s) = FinSet.card s + if FinSet.mem p s = true then 0 else 1 := by
    intro s p; rw [h_set_card_insert]; split_ifs <;> rfl
  have hr : ∀ (s : procSet) (p : proc), FinSet.card (FinSet.remove p s) = FinSet.card s - if FinSet.mem p s = true then 1 else 0 := by
    intro s p; rw [h_set_card_remove]; split_ifs <;> rfl
  exact bar_fs_card_nonmem_of_zero _ _ h_proc_index_bound h_proc_index_injective h_proc_index_onto h_set_ext h_set_empty h_set_insert h_set_remove h_set_card_empty hi hr _ _ ‹_›
end InVeilProofs

#shrink_vc_premises "results/TLAPS-Bench/proofs/barriers-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end BarriersBarriers
