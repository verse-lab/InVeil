import VeilRefinement.Goal
import results.«TLAPS-Bench».proofs.«barriers-chain».Original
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

/-!
# BarriersBarriers refines BarriersAbstract

The simulation uses the invariant already proved for the concrete protocol.
-/

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option veil.smt.trust false

/-! ## Abstract model -/

/-! Abstract `Barriers/Barrier.tla` of the pinned source. -/
veil module BarriersAbstract

type proc

enum phaseT = {B0, B1}

immutable individual nProcs : Nat
immutable function procIndex : proc → Nat
function pc : proc → phaseT

#gen_state

-- The enclosing Barriers specification requires N > 0.
assumption [n_positive] nProcs ≥ 1
assumption [proc_index_bound] ∀ p : proc, procIndex p < nProcs
assumption [proc_index_injective] ∀ p q : proc, procIndex p = procIndex q → p = q
assumption [proc_index_onto] ∀ i : Nat, i < nProcs → ∃ p : proc, procIndex p = i

after_init {
  pc P := B0
}

action b0 (p : proc) {
  require pc p = B0
  pc p := B1
}

action b1 {
  require ∀ p : proc, pc p = B1
  pc P := B0
}

set_option synthInstance.maxHeartbeats 0
#gen_spec

#register_module

end BarriersAbstract

/-! ## Refinement map -/

-- pc_translation from BarriersDefs.tla.
refinement_map BarrierSpec {
  sorts proc := proc
  theory_map th => { nProcs := th.nProcs, procIndex := th.procIndex }
  state_map c => {
    pc := fun p =>
      if c.pc p = BarriersBarriers.pcT_EnumClass.PcA0 ∨ ((c.pc p = BarriersBarriers.pcT_EnumClass.PcA11 ∨ c.pc p = BarriersBarriers.pcT_EnumClass.PcA12) ∧ c.gate_2 > 0)
      then BarriersAbstract.phaseT_EnumClass.B0
      else BarriersAbstract.phaseT_EnumClass.B1
  }
}

#refinement_goal BarrierSpec : BarriersBarriers => BarriersAbstract

/-! ## Forward simulation -/

open BarriersBarriers BarriersBarriers.pcT_EnumClass Veil TLA

theorem BarrierSpec.forwardSimulation : BarrierSpec.ProofObligation := by
  intro hInv
  unfold BarrierSpec.Obligation
  intro pcT proc procSet _ _ _ _ _ _ _ _ phaseT _ _ _
  constructor
  · intro th hA
    veil_dsimp only [relationalTransitionSystem, BarriersAbstract.relationalTransitionSystem, BarrierSpec.theoryMap, Assumptions, BarriersAbstract.Assumptions] at hA ⊢
    exact ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩
  · intro th s hA hi
    simp only [relationalTransitionSystem, BarriersAbstract.relationalTransitionSystem, BarrierSpec.theoryMap, BarrierSpec.stateMap, nextSimp, substateSimp] at hi ⊢
    change ({ pc := fun x => PcA0, lock := 1, gate_1 := 0, gate_2 := 0, rdv := 0 } : State _) = s at hi
    subst hi
    change ({ pc := fun x => BarriersAbstract.phaseT_EnumClass.B0 } : BarriersAbstract.State (BarriersAbstract.FieldAbstractType proc phaseT)) = _
    congr 1
    funext p
    simp
  · intro th s lbl post hA hr hs
    have hValid := hInv _ _ _ _ th s hr
    simp only [Invariants] at hValid
    cases lbl with
    | a0 self =>
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hpc, rfl⟩ := hs
      left
      refine ⟨.b0 self, ?_⟩
      simp only [nextSimp, substateSimp, BarrierSpec.stateMap]
      refine ⟨fun h => absurd (Or.inl hpc) h, ?_⟩
      congr 1
      funext x
      by_cases hx : self = x
      · subst hx
        simp only [if_true]
        grind
      · simp only [hx, if_false]
    | a1 self =>
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hpc, -, rfl⟩ := hs
      right
      simp only [BarrierSpec.stateMap]
      congr 1
      funext x
      by_cases hx : self = x
      · subst hx
        simp only [if_true]
        grind
      · simp only [hx, if_false]
    | a2 self =>
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hpc, rfl⟩ := hs
      right
      simp only [BarrierSpec.stateMap]
      congr 1
      funext x
      by_cases hx : self = x
      · subst hx
        simp only [if_true]
        grind
      · simp only [hx, if_false]
    | a3 self =>
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hpc, hs⟩ := hs
      right
      split at hs
      all_goals
        subst hs
        simp only [BarrierSpec.stateMap]
        congr 1
        funext x
        by_cases hx : self = x
        · subst hx
          simp only [if_true]
          grind
        · simp only [hx, if_false]
    | a4 self =>
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hpc, rfl⟩ := hs
      right
      simp only [BarrierSpec.stateMap]
      congr 1
      funext x
      by_cases hx : self = x
      · subst hx
        simp only [if_true]
        grind
      · simp only [hx, if_false]
    | a5 self =>
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hpc, rfl⟩ := hs
      right
      simp only [BarrierSpec.stateMap]
      congr 1
      funext x
      by_cases hx : self = x
      · subst hx
        simp only [if_true]
        grind
      · simp only [hx, if_false]
    | a6 self =>
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hpc, -, rfl⟩ := hs
      right
      simp only [BarrierSpec.stateMap]
      congr 1
      funext x
      by_cases hx : self = x
      · subst hx
        simp only [if_true]
        grind
      · simp only [hx, if_false]
    | a7 self =>
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hpc, -, rfl⟩ := hs
      right
      simp only [BarrierSpec.stateMap]
      congr 1
      funext x
      by_cases hx : self = x
      · subst hx
        simp only [if_true]
        grind
      · simp only [hx, if_false]
    | a8 self =>
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hpc, rfl⟩ := hs
      right
      simp only [BarrierSpec.stateMap]
      congr 1
      funext x
      by_cases hx : self = x
      · subst hx
        simp only [if_true]
        grind
      · simp only [hx, if_false]
    | a9 self =>
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hpc, hs⟩ := hs
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hG2C, -⟩ := hValid
      change (∃ p, s.pc p = PcA7 ∨ s.pc p = PcA8 ∨ s.pc p = PcA9 ∨ s.pc p = PcA10) → s.gate_2 = 0 at hG2C
      have hg2 : s.gate_2 = 0 := hG2C ⟨self, Or.inr (Or.inr (Or.inl hpc))⟩
      right
      split at hs
      all_goals
        subst hs
        simp only [BarrierSpec.stateMap]
        congr 1
        funext x
        by_cases hx : self = x
        · subst hx
          simp only [if_true]
          grind
        · simp only [hx, if_false]
    | a10 self =>
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hpc, rfl⟩ := hs
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hG2C, hA10, -⟩ := hValid
      change (∃ p, s.pc p = PcA7 ∨ s.pc p = PcA8 ∨ s.pc p = PcA9 ∨ s.pc p = PcA10) → s.gate_2 = 0 at hG2C
      change ∀ p, s.pc p = PcA10 → (s.rdv = 0 ∧ ∀ q, p ≠ q → s.pc q = PcA12) at hA10
      have hg2 : s.gate_2 = 0 := hG2C ⟨self, Or.inr (Or.inr (Or.inr hpc))⟩
      have hoth := (hA10 self hpc).2
      veil_dsimp only [relationalTransitionSystem, Assumptions] at hA
      have hn : 1 ≤ th.nProcs := hA.1
      left
      refine ⟨.b1, ?_⟩
      simp only [nextSimp, substateSimp, BarrierSpec.stateMap]
      constructor
      · intro p
        by_cases hp : self = p
        · subst hp
          grind
        · have := hoth p hp
          grind
      · congr 1
        funext p
        by_cases hp : self = p
        · subst hp
          grind
        · have := hoth p hp
          grind
    | a11 self =>
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hpc, rfl⟩ := hs
      right
      simp only [BarrierSpec.stateMap]
      congr 1
      funext x
      by_cases hx : self = x
      · subst hx
        simp only [if_true]
        grind
      · simp only [hx, if_false]
    | a12 self =>
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hpc, hg, rfl⟩ := hs
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hFlush, -, -, -, -, -, -, hNZ, -, hCA, -, -, hB2E⟩ := hValid
      change (s.gate_1 > 0 → ∀ S : procSet, (∀ p, FinSet.mem p S = true ↔ (s.pc p = PcA0 ∨ s.pc p = PcA1 ∨ s.pc p = PcA2 ∨ s.pc p = PcA3 ∨ s.pc p = PcA4 ∨ s.pc p = PcA5 ∨ s.pc p = PcA6)) → s.gate_1 = FinSet.card S) ∧ (s.gate_2 > 0 → ∀ S : procSet, (∀ p, FinSet.mem p S = true ↔ (s.pc p = PcA7 ∨ s.pc p = PcA8 ∨ s.pc p = PcA9 ∨ s.pc p = PcA10 ∨ s.pc p = PcA11 ∨ s.pc p = PcA12)) → s.gate_2 = FinSet.card S) at hFlush
      change ∀ (S : procSet) (P : proc), FinSet.card S = 0 → ¬ FinSet.mem P S = true at hNZ
      change ∀ (S T : procSet) (P : proc), ¬ FinSet.mem P S = true → FinSet.mem P T = true → (∀ Q : proc, Q ≠ P → (FinSet.mem Q S = true ↔ FinSet.mem Q T = true)) → FinSet.card T = FinSet.card S + 1 at hCA
      change ∃ S : procSet, ∀ p, FinSet.mem p S = true ↔ (s.pc p = PcA7 ∨ s.pc p = PcA8 ∨ s.pc p = PcA9 ∨ s.pc p = PcA10 ∨ s.pc p = PcA11 ∨ s.pc p = PcA12) at hB2E
      veil_dsimp only [relationalTransitionSystem, Assumptions] at hA
      obtain ⟨-, -, -, -, -, -, -, hrem, -⟩ := hA
      change ∀ (S : procSet) (p q : proc), FinSet.mem q (FinSet.remove p S) = true ↔ q ≠ p ∧ FinSet.mem q S = true at hrem
      obtain ⟨S, hS⟩ := hB2E
      have hcard : s.gate_2 = FinSet.card S := hFlush.2 hg S hS
      have hself : FinSet.mem self S = true := (hS self).2 (by simp [hpc])
      have hcA := hCA (FinSet.remove self S) S self (by rw [hrem]; simp) hself (by intro Q hQ; rw [hrem]; simp [hQ])
      have key : ∀ p, self ≠ p → (s.pc p = PcA11 ∨ s.pc p = PcA12) → s.gate_2 - 1 > 0 := by
        intro p hp h11
        have hpS : FinSet.mem p S = true := (hS p).2 (by rcases h11 with h | h <;> simp [h])
        have hpR : FinSet.mem p (FinSet.remove self S) = true := (hrem S self p).2 ⟨fun h => hp h.symm, hpS⟩
        by_contra hle
        have e1 : (s.gate_2 : ℤ) = FinSet.card S := hcard
        have e2 : FinSet.card S = FinSet.card (FinSet.remove self S) + 1 := hcA
        have e3 : (0 : ℤ) < s.gate_2 := hg
        have e4 : ¬ ((s.gate_2 : ℤ) - 1 > 0) := hle
        have h0 : FinSet.card (FinSet.remove self S) = 0 := by
          first | omega | grind
        exact hNZ _ p h0 hpR
      right
      simp only [BarrierSpec.stateMap]
      congr 1
      funext p
      by_cases hp : self = p
      · subst hp
        simp only [if_true]
        grind
      · simp only [hp, if_false]
        by_cases h11 : s.pc p = PcA11 ∨ s.pc p = PcA12
        · have := key p hp h11
          grind
        · grind
    | stutter =>
      simp only [nextSimp, substateSimp] at hs
      subst hs
      right
      rfl

/-- The concrete protocol simulates the target under the specified refinement map. -/
theorem BarrierSpec.refines : BarrierSpec.Obligation := by
  apply BarrierSpec.forwardSimulation
  unfold BarrierSpec.BaselineInvariant
  intros
  apply BarriersBarriers.HeadCorrect
  assumption

#chain_audit BarrierSpec.refines certificate BarriersBarriers
