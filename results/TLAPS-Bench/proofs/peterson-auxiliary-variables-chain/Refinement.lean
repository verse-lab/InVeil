import VeilRefinement.Goal
import results.«TLAPS-Bench».proofs.«peterson-auxiliary-variables-chain».Original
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

/-!
# LocksAuxiliaryVarsPeterson refines LocksAuxiliaryVarsLock

The simulation uses the invariant already proved for the concrete protocol.
-/

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option veil.smt.trust false

/-! ## Abstract model -/

/-! Translation of `LockModel.tla` and the `LockInv`
    property of `LockDefs.tla` (theorem `MutualExclusion` in `Lock.tla`).

    `ProcSet == 1..2` becomes the two-constructor enum `lockProc`. -/
veil module LocksAuxiliaryVarsLock

enum lockProc = {Proc1, Proc2}
-- The PlusCal labels of process `lockProc`.
enum lockPC = {PcL0, PcL1, PcCs, PcL2}

function pc : lockProc → lockPC
individual lock : Int

#gen_state

-- `lockcs(i) == pc[i] \in {"cs", "l2"}`
ghost relation lockcs (i : lockProc) := pc i = PcCs ∨ pc i = PcL2

after_init {
  lock := (1 : Int)
  pc S := PcL0
}

action l0 (self : lockProc) {
  require pc self = PcL0
  pc self := PcL1
}

action l1 (self : lockProc) {
  require pc self = PcL1
  require lock = 1
  lock := (0 : Int)
  pc self := PcCs
}

action cs (self : lockProc) {
  require pc self = PcCs
  pc self := PcL2
}

action l2 (self : lockProc) {
  require pc self = PcL2
  lock := (1 : Int)
  pc self := PcL0
}

-- `LockInv`
safety [LockInv]
  (∀ i j, i ≠ j → ¬ (lockcs i ∧ lockcs j)) ∧
  ((∃ p, lockcs p) → lock = 0)

set_option synthInstance.maxHeartbeats 0
#gen_spec

#register_module

end LocksAuxiliaryVarsLock

/-! ## Refinement map -/

-- PetersonDefs.L replaces the lock and program counters.
refinement_map Refinement {
  state_map c => {
    pc := fun p =>
      let q := if p = LocksAuxiliaryVarsLock.lockProc_EnumClass.Proc1 then LocksAuxiliaryVarsPeterson.proc_EnumClass.Proc1 else LocksAuxiliaryVarsPeterson.proc_EnumClass.Proc2
      if c.pc q = LocksAuxiliaryVarsPeterson.pcT_EnumClass.PcA0 then LocksAuxiliaryVarsLock.lockPC_EnumClass.PcL0
      else if c.pc q = LocksAuxiliaryVarsPeterson.pcT_EnumClass.PcCs
        then LocksAuxiliaryVarsLock.lockPC_EnumClass.PcCs
      else if c.pc q = LocksAuxiliaryVarsPeterson.pcT_EnumClass.PcA4 then LocksAuxiliaryVarsLock.lockPC_EnumClass.PcL2
      else LocksAuxiliaryVarsLock.lockPC_EnumClass.PcL1
    lock := if c.pc LocksAuxiliaryVarsPeterson.proc_EnumClass.Proc1 = LocksAuxiliaryVarsPeterson.pcT_EnumClass.PcCs ∨
               c.pc LocksAuxiliaryVarsPeterson.proc_EnumClass.Proc1 = LocksAuxiliaryVarsPeterson.pcT_EnumClass.PcA4 ∨ c.pc LocksAuxiliaryVarsPeterson.proc_EnumClass.Proc2 = LocksAuxiliaryVarsPeterson.pcT_EnumClass.PcCs ∨
               c.pc LocksAuxiliaryVarsPeterson.proc_EnumClass.Proc2 = LocksAuxiliaryVarsPeterson.pcT_EnumClass.PcA4 then 0 else 1
  }
}

#refinement_goal Refinement : LocksAuxiliaryVarsPeterson => LocksAuxiliaryVarsLock

/-! ## Forward simulation -/

open LocksAuxiliaryVarsPeterson LocksAuxiliaryVarsPeterson.proc_EnumClass LocksAuxiliaryVarsPeterson.pcT_EnumClass Veil

theorem Refinement.forwardSimulation : Refinement.ProofObligation := by
  intro hInv
  intro proc pcT _ _ _ _ _ _ lockProc lockPC _ _ _ _ _ _
  constructor
  · intros; trivial
  · intro th s _ hi
    have hL12 : (LocksAuxiliaryVarsLock.lockProc_EnumClass.Proc1 : lockProc) ≠ LocksAuxiliaryVarsLock.lockProc_EnumClass.Proc2 := distinctN_getElem_ne LocksAuxiliaryVarsLock.lockProc_EnumClass.distinct (i := 0) (j := 1) (by simp) (by simp) (by decide)
    have hD0 : (LocksAuxiliaryVarsLock.lockPC_EnumClass.PcL0 : lockPC) ≠ LocksAuxiliaryVarsLock.lockPC_EnumClass.PcL1 := distinctN_getElem_ne LocksAuxiliaryVarsLock.lockPC_EnumClass.distinct (i := 0) (j := 1) (by simp) (by simp) (by decide)
    have hD1 : (LocksAuxiliaryVarsLock.lockPC_EnumClass.PcL0 : lockPC) ≠ LocksAuxiliaryVarsLock.lockPC_EnumClass.PcCs := distinctN_getElem_ne LocksAuxiliaryVarsLock.lockPC_EnumClass.distinct (i := 0) (j := 2) (by simp) (by simp) (by decide)
    have hD2 : (LocksAuxiliaryVarsLock.lockPC_EnumClass.PcL0 : lockPC) ≠ LocksAuxiliaryVarsLock.lockPC_EnumClass.PcL2 := distinctN_getElem_ne LocksAuxiliaryVarsLock.lockPC_EnumClass.distinct (i := 0) (j := 3) (by simp) (by simp) (by decide)
    have hD3 : (LocksAuxiliaryVarsLock.lockPC_EnumClass.PcL1 : lockPC) ≠ LocksAuxiliaryVarsLock.lockPC_EnumClass.PcCs := distinctN_getElem_ne LocksAuxiliaryVarsLock.lockPC_EnumClass.distinct (i := 1) (j := 2) (by simp) (by simp) (by decide)
    have hD4 : (LocksAuxiliaryVarsLock.lockPC_EnumClass.PcL1 : lockPC) ≠ LocksAuxiliaryVarsLock.lockPC_EnumClass.PcL2 := distinctN_getElem_ne LocksAuxiliaryVarsLock.lockPC_EnumClass.distinct (i := 1) (j := 3) (by simp) (by simp) (by decide)
    have hD5 : (LocksAuxiliaryVarsLock.lockPC_EnumClass.PcCs : lockPC) ≠ LocksAuxiliaryVarsLock.lockPC_EnumClass.PcL2 := distinctN_getElem_ne LocksAuxiliaryVarsLock.lockPC_EnumClass.distinct (i := 2) (j := 3) (by simp) (by simp) (by decide)
    simp only [nextSimp, substateSimp, setIn] at hi
    subst hi
    simp only [nextSimp, substateSimp, setIn, Refinement.stateMap]
    congr 1 <;> first | (funext x; rcases LocksAuxiliaryVarsLock.lockProc_EnumClass.complete x with rfl | rfl <;> grind) | grind
  · intro th s lbl post _ hr hs
    have hI := hInv proc pcT lockProc lockPC th s hr
    simp only [Invariants, LocksAuxiliaryVarsPeterson.Inv, lockcs] at hI
    simp only [nextSimp, substateSimp] at hI
    simp only [getFrom, id] at hI
    obtain ⟨hc, ht, hm⟩ := hI
    have h12 : (Proc1 : proc) ≠ Proc2 := by grind
    have hL12 : (LocksAuxiliaryVarsLock.lockProc_EnumClass.Proc1 : lockProc) ≠ LocksAuxiliaryVarsLock.lockProc_EnumClass.Proc2 := distinctN_getElem_ne LocksAuxiliaryVarsLock.lockProc_EnumClass.distinct (i := 0) (j := 1) (by simp) (by simp) (by decide)
    have hD0 : (LocksAuxiliaryVarsLock.lockPC_EnumClass.PcL0 : lockPC) ≠ LocksAuxiliaryVarsLock.lockPC_EnumClass.PcL1 := distinctN_getElem_ne LocksAuxiliaryVarsLock.lockPC_EnumClass.distinct (i := 0) (j := 1) (by simp) (by simp) (by decide)
    have hD1 : (LocksAuxiliaryVarsLock.lockPC_EnumClass.PcL0 : lockPC) ≠ LocksAuxiliaryVarsLock.lockPC_EnumClass.PcCs := distinctN_getElem_ne LocksAuxiliaryVarsLock.lockPC_EnumClass.distinct (i := 0) (j := 2) (by simp) (by simp) (by decide)
    have hD2 : (LocksAuxiliaryVarsLock.lockPC_EnumClass.PcL0 : lockPC) ≠ LocksAuxiliaryVarsLock.lockPC_EnumClass.PcL2 := distinctN_getElem_ne LocksAuxiliaryVarsLock.lockPC_EnumClass.distinct (i := 0) (j := 3) (by simp) (by simp) (by decide)
    have hD3 : (LocksAuxiliaryVarsLock.lockPC_EnumClass.PcL1 : lockPC) ≠ LocksAuxiliaryVarsLock.lockPC_EnumClass.PcCs := distinctN_getElem_ne LocksAuxiliaryVarsLock.lockPC_EnumClass.distinct (i := 1) (j := 2) (by simp) (by simp) (by decide)
    have hD4 : (LocksAuxiliaryVarsLock.lockPC_EnumClass.PcL1 : lockPC) ≠ LocksAuxiliaryVarsLock.lockPC_EnumClass.PcL2 := distinctN_getElem_ne LocksAuxiliaryVarsLock.lockPC_EnumClass.distinct (i := 1) (j := 3) (by simp) (by simp) (by decide)
    have hD5 : (LocksAuxiliaryVarsLock.lockPC_EnumClass.PcCs : lockPC) ≠ LocksAuxiliaryVarsLock.lockPC_EnumClass.PcL2 := distinctN_getElem_ne LocksAuxiliaryVarsLock.lockPC_EnumClass.distinct (i := 2) (j := 3) (by simp) (by simp) (by decide)
    have hc1 := hc Proc1
    have hc2 := hc Proc2
    have ht1 := ht Proc1
    have ht2 := ht Proc2
    have hm12 := hm Proc1 Proc2 h12
    clear hc ht hm hInv hr
    cases lbl with
    | a0 p =>
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hpc, rfl⟩ := hs
      left
      rcases proc_EnumClass.complete p with rfl | rfl
      · refine ⟨.l0 LocksAuxiliaryVarsLock.lockProc_EnumClass.Proc1, ?_⟩
        simp only [nextSimp, substateSimp, Refinement.stateMap]
        refine ⟨by grind, ?_⟩
        congr 1 <;> first | (funext x; rcases LocksAuxiliaryVarsLock.lockProc_EnumClass.complete x with rfl | rfl <;> grind) | grind
      · refine ⟨.l0 LocksAuxiliaryVarsLock.lockProc_EnumClass.Proc2, ?_⟩
        simp only [nextSimp, substateSimp, Refinement.stateMap]
        refine ⟨by grind, ?_⟩
        congr 1 <;> first | (funext x; rcases LocksAuxiliaryVarsLock.lockProc_EnumClass.complete x with rfl | rfl <;> grind) | grind
    | a1 p =>
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hpc, rfl⟩ := hs
      right
      rcases proc_EnumClass.complete p with rfl | rfl
      · simp only [Refinement.stateMap]
        congr 1 <;> first | (funext x; rcases LocksAuxiliaryVarsLock.lockProc_EnumClass.complete x with rfl | rfl <;> grind) | grind
      · simp only [Refinement.stateMap]
        congr 1 <;> first | (funext x; rcases LocksAuxiliaryVarsLock.lockProc_EnumClass.complete x with rfl | rfl <;> grind) | grind
    | a2 p =>
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hpc, rfl⟩ := hs
      right
      rcases proc_EnumClass.complete p with rfl | rfl
      · simp only [Refinement.stateMap]
        congr 1 <;> first | (funext x; rcases LocksAuxiliaryVarsLock.lockProc_EnumClass.complete x with rfl | rfl <;> grind) | grind
      · simp only [Refinement.stateMap]
        congr 1 <;> first | (funext x; rcases LocksAuxiliaryVarsLock.lockProc_EnumClass.complete x with rfl | rfl <;> grind) | grind
    | a3 p =>
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hpc, hg, rfl⟩ := hs
      left
      rcases proc_EnumClass.complete p with rfl | rfl
      · refine ⟨.l1 LocksAuxiliaryVarsLock.lockProc_EnumClass.Proc1, ?_⟩
        simp only [nextSimp, substateSimp, Refinement.stateMap]
        refine ⟨by grind, by grind, ?_⟩
        congr 1 <;> first | (funext x; rcases LocksAuxiliaryVarsLock.lockProc_EnumClass.complete x with rfl | rfl <;> grind) | grind
      · refine ⟨.l1 LocksAuxiliaryVarsLock.lockProc_EnumClass.Proc2, ?_⟩
        simp only [nextSimp, substateSimp, Refinement.stateMap]
        refine ⟨by grind, by grind, ?_⟩
        congr 1 <;> first | (funext x; rcases LocksAuxiliaryVarsLock.lockProc_EnumClass.complete x with rfl | rfl <;> grind) | grind
    | cs p =>
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hpc, rfl⟩ := hs
      left
      rcases proc_EnumClass.complete p with rfl | rfl
      · refine ⟨.cs LocksAuxiliaryVarsLock.lockProc_EnumClass.Proc1, ?_⟩
        simp only [nextSimp, substateSimp, Refinement.stateMap]
        refine ⟨by grind, ?_⟩
        congr 1 <;> first | (funext x; rcases LocksAuxiliaryVarsLock.lockProc_EnumClass.complete x with rfl | rfl <;> grind) | grind
      · refine ⟨.cs LocksAuxiliaryVarsLock.lockProc_EnumClass.Proc2, ?_⟩
        simp only [nextSimp, substateSimp, Refinement.stateMap]
        refine ⟨by grind, ?_⟩
        congr 1 <;> first | (funext x; rcases LocksAuxiliaryVarsLock.lockProc_EnumClass.complete x with rfl | rfl <;> grind) | grind
    | a4 p =>
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hpc, rfl⟩ := hs
      left
      rcases proc_EnumClass.complete p with rfl | rfl
      · refine ⟨.l2 LocksAuxiliaryVarsLock.lockProc_EnumClass.Proc1, ?_⟩
        simp only [nextSimp, substateSimp, Refinement.stateMap]
        refine ⟨by grind, ?_⟩
        congr 1 <;> first | (funext x; rcases LocksAuxiliaryVarsLock.lockProc_EnumClass.complete x with rfl | rfl <;> grind) | grind
      · refine ⟨.l2 LocksAuxiliaryVarsLock.lockProc_EnumClass.Proc2, ?_⟩
        simp only [nextSimp, substateSimp, Refinement.stateMap]
        refine ⟨by grind, ?_⟩
        congr 1 <;> first | (funext x; rcases LocksAuxiliaryVarsLock.lockProc_EnumClass.complete x with rfl | rfl <;> grind) | grind
    | stutter =>
      simp only [nextSimp, substateSimp] at hs
      subst hs
      right
      rfl

/-- The concrete protocol simulates the target under the specified refinement map. -/
theorem Refinement.refines : Refinement.Obligation := by
  apply Refinement.forwardSimulation
  unfold Refinement.BaselineInvariant
  intro proc pcT procEq _ _ pcEq _ _ _ _ _ _ _ _ _ _ th s hr
  -- The generated invariant uses classical equality. Decidable equality is unique.
  cases Subsingleton.elim (fun x y : proc => Classical.propDecidable (x = y)) procEq
  cases Subsingleton.elim (fun x y : pcT => Classical.propDecidable (x = y)) pcEq
  exact LocksAuxiliaryVarsPeterson.HeadCorrect proc pcT th s hr

#chain_audit Refinement.refines certificate LocksAuxiliaryVarsPeterson
