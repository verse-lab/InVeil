import VeilRefinement
import VeilChain
import ShrinkVCPremises
import VeilRefinement.Goal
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
# LocksAuxiliaryVarsLockHSConcrete refines LocksAuxiliaryVarsPetersonConcrete

The forward simulation is applied to the invariant on reachable states below.
-/

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option veil.smt.trust false

/-! ## Abstract model -/

/-! Translation of `PetersonModel.tla` and the `Inv`
    property of `PetersonDefs.tla` (theorem `IndInvariant` in `Peterson.tla`).

    `ProcSet == 1..2` becomes the two-constructor enum `petersonProc`; `turn` ranges
    over the same enum because it is only ever assigned `1` (in `Init`) or
    `Other(self)`. `Other(p)` is inlined as `if p = Proc1 then Proc2 else
    Proc1`. -/
veil module LocksAuxiliaryVarsPetersonConcrete

enum petersonProc = {Proc1, Proc2}
-- The PlusCal labels of process `petersonProc`.
enum petersonPC = {PcA0, PcA1, PcA2, PcA3, PcCs, PcA4}

function pc : petersonProc → petersonPC
relation c : petersonProc → Bool
individual turn : petersonProc

#gen_state

-- `lockcs(i) == pc[i] \in {"cs", "a4"}`
ghost relation lockcs (i : petersonProc) := pc i = PcCs ∨ pc i = PcA4

after_init {
  c I := false
  turn := Proc1
  pc S := PcA0
}

action a0 (self : petersonProc) {
  require pc self = PcA0
  pc self := PcA1
}

action a1 (self : petersonProc) {
  require pc self = PcA1
  c self := true
  pc self := PcA2
}

action a2 (self : petersonProc) {
  require pc self = PcA2
  turn := if self = Proc1 then Proc2 else Proc1
  pc self := PcA3
}

action a3 (self : petersonProc) {
  require pc self = PcA3
  require ¬ c (if self = Proc1 then Proc2 else Proc1) ∨ turn = self
  pc self := PcCs
}

action cs (self : petersonProc) {
  require pc self = PcCs
  pc self := PcA4
}

action a4 (self : petersonProc) {
  require pc self = PcA4
  c self := false
  pc self := PcA0
}

-- Stuttering is part of the concrete source specification.
action stutter { pure () }

-- `Inv`
safety [Inv]
  (∀ p, c p ↔ (pc p = PcA2 ∨ pc p = PcA3 ∨ pc p = PcCs ∨ pc p = PcA4)) ∧
  (∀ p, (pc p = PcCs ∨ pc p = PcA4) →
     (turn = p ∨
      pc (if p = Proc1 then Proc2 else Proc1) = PcA0 ∨
      pc (if p = Proc1 then Proc2 else Proc1) = PcA1 ∨
      pc (if p = Proc1 then Proc2 else Proc1) = PcA2)) ∧
  (∀ i j, i ≠ j → ¬ (lockcs i ∧ lockcs j))

-- The four Lock labels, using representatives of their Peterson fibers.
ghost function lockPC (p : petersonProc) : petersonPC :=
  if pc p = PcA2 ∨ pc p = PcA3 then PcA1 else pc p

ghost function lockValue : Int :=
  if pc Proc1 = PcCs ∨ pc Proc1 = PcA4 ∨ pc Proc2 = PcCs ∨ pc Proc2 = PcA4 then 0 else 1

ghost relation lockStep (oldPC : petersonProc → petersonPC) (oldLock : Int) :=
  ((∀ p, lockPC p = oldPC p) ∧ lockValue = oldLock) ∨
  ∃ p : petersonProc, (∀ q, q ≠ p → lockPC q = oldPC q) ∧
    ((oldPC p = PcA0 ∧ lockPC p = PcA1 ∧ lockValue = oldLock) ∨
     (oldPC p = PcA1 ∧ oldLock = 1 ∧ lockPC p = PcCs ∧ lockValue = 0) ∨
     (oldPC p = PcCs ∧ lockPC p = PcA4 ∧ lockValue = oldLock) ∨
     (oldPC p = PcA4 ∧ lockPC p = PcA0 ∧ lockValue = 1))

temporal (only := verify) [Refinement]
  ⌜ (∀ p : petersonProc, lockPC p = PcA0) ∧ lockValue = 1 ⌝ ∧
  ∀ oldPC : petersonProc → petersonPC, ∀ oldLock : Int,
    □ (⌜ (∀ p : petersonProc, lockPC p = oldPC p) ∧ lockValue = oldLock ⌝ →
      ◯ ⌜ lockStep oldPC oldLock ⌝)

set_option synthInstance.maxHeartbeats 0
#gen_spec

#register_module

end LocksAuxiliaryVarsPetersonConcrete

/-! ## Concrete model and invariants -/

/-! The Lock model with the history and post-stuttering variables in
    `LockHSModel.tla`. -/
veil module LocksAuxiliaryVarsLockHSConcrete

enum proc = {Proc1, Proc2}
enum pcT = {PcL0, PcL1, PcCs, PcL2}
enum rankT = {Top, Two, One}

function pc : proc → pcT
individual lock : Int
individual hTurn : proc
individual rank : rankT
individual contextProc : proc

#gen_state

after_init {
  lock := 1
  pc I := PcL0
  hTurn := Proc1
  rank := Top
  contextProc := Proc1
}

action l0 (self : proc) {
  require rank = Top ∧ pc self = PcL0
  pc self := PcL1
}

action l1HS (self : proc) {
  require (rank = Top ∧ pc self = PcL1 ∧ lock = 1) ∨
    (rank ≠ Top ∧ contextProc = self)
  if rank = Top then
    lock := 0
    pc self := PcCs
    rank := Two
    contextProc := self
  else if rank = Two then
    rank := One
    hTurn := if self = Proc1 then Proc2 else Proc1
  else
    rank := Top
    contextProc := Proc1
}

action cs (self : proc) {
  require rank = Top ∧ pc self = PcCs
  pc self := PcL2
}

action l2 (self : proc) {
  require rank = Top ∧ pc self = PcL2
  lock := 1
  pc self := PcL0
}

-- Stuttering is part of the concrete source specification.
action stutter { pure () }

-- Peterson program counters a0, a1, a2, a3, cs and a4 use values 0 to 5.
ghost function petersonPC (p : proc) : Nat :=
  if pc p = PcL0 then 0 else if pc p = PcL1 then 1 else
  if pc p = PcL2 then 5 else if contextProc = p ∧ rank = Two then 2 else
  if contextProc = p ∧ rank = (One : rankT) then 3 else 4

ghost relation petersonFlag (p : proc) := petersonPC p ≥ 2

ghost relation petersonStep (oldPC : proc → Nat) (oldFlag : proc → Bool) (oldTurn : proc) :=
  ((∀ p, petersonPC p = oldPC p ∧ (petersonFlag p ↔ oldFlag p)) ∧ hTurn = oldTurn) ∨
  ∃ p : proc, (∀ q, q ≠ p → petersonPC q = oldPC q ∧ (petersonFlag q ↔ oldFlag q)) ∧
    (let other := if p = Proc1 then Proc2 else Proc1
     (oldPC p = 0 ∧ petersonPC p = 1 ∧ (petersonFlag p ↔ oldFlag p) ∧ hTurn = oldTurn) ∨
     (oldPC p = 1 ∧ petersonPC p = 2 ∧ petersonFlag p ∧ hTurn = oldTurn) ∨
     (oldPC p = 2 ∧ petersonPC p = 3 ∧ (petersonFlag p ↔ oldFlag p) ∧ hTurn = other) ∨
     (oldPC p = 3 ∧ (¬ oldFlag other ∨ oldTurn = p) ∧ petersonPC p = 4 ∧
       (petersonFlag p ↔ oldFlag p) ∧ hTurn = oldTurn) ∨
     (oldPC p = 4 ∧ petersonPC p = 5 ∧ (petersonFlag p ↔ oldFlag p) ∧ hTurn = oldTurn) ∨
     (oldPC p = 5 ∧ petersonPC p = 0 ∧ ¬ petersonFlag p ∧ hTurn = oldTurn))

def stutterRankClosure : Nat → Nat → Prop
  | 0, value => value = 1
  | n + 1, value => stutterRankClosure n value ∨
    (1 ≤ value ∧ value ≤ 2 ∧ ¬ stutterRankClosure n value ∧ stutterRankClosure n (value - 1))

-- Baseline clauses for LockHS (no model safety clause; these serve the
-- PetersonSpec refinement proof).

-- Representation: while the history/stutter sequence of l1HS runs
-- (rank ≠ Top), the process in context has already entered the critical
-- section. Needed so that the context process projects to PcA2 / PcA3.
-- components: rank
invariant [ctx_in_cs] rank ≠ Top → pc contextProc = PcCs

-- Argument: a process holding the lock (in Cs or L2) means the lock is taken.
-- Needed by mutex at l1HS (which requires lock = 1).
-- components: lock
invariant [holder_lock_taken] (pc P = PcCs ∨ pc P = PcL2) → lock = (0 : Int)

-- Argument: mutual exclusion on the lock. Needed for the a3 guard
-- (¬ c other) of the refinement at the l1HS step with rank = One.
-- components: lock
invariant [mutex] (pc P = PcCs ∨ pc P = PcL2) → (pc Q = PcCs ∨ pc Q = PcL2) → P = Q
set_option synthInstance.maxHeartbeats 0
#gen_spec
theorem_goal [StutterConstantCondition]
  ∀ value : Nat, (1 ≤ value ∧ value ≤ 2) ↔ ∃ n, stutterRankClosure n value

@[veil]
theorem initializer_holder_lock_taken (ρ : Type) (σ : Type) (proc : Type) [proc_dec_eq : DecidableEq.{1} proc]
    [proc_inhabited : Inhabited.{1} proc] [proc_Enum : @proc_EnumClass proc] (pcT : Type)
    [pcT_dec_eq : DecidableEq.{1} pcT] [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT]
    (rankT : Type) [rankT_dec_eq : DecidableEq.{1} rankT] [rankT_inhabited : Inhabited.{1} rankT]
    [rankT_Enum : @rankT_EnumClass rankT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain proc pcT rankT __veil_f)
          (State.Label.toCodomain proc pcT rankT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain proc pcT rankT __veil_f)
          (State.Label.toCodomain proc pcT rankT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory proc pcT rankT) ρ] :
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ proc proc_dec_eq proc_inhabited proc_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum rankT
        rankT_dec_eq rankT_inhabited rankT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
      (@Assumptions ρ proc proc_dec_eq proc_inhabited proc_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum rankT rankT_dec_eq
        rankT_inhabited rankT_Enum ρ_sub)
      (fun _ _ => True)
      (@holder_lock_taken ρ σ proc proc_dec_eq proc_inhabited proc_Enum pcT pcT_dec_eq pcT_inhabited pcT_Enum rankT
        rankT_dec_eq rankT_inhabited rankT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named
  first | grind | simp | decide | inveil_smgmt

#shrink_vc_premises "results/TLAPS-Bench/proofs/lockhs-chain/Premises.json"

-- Check the induction conditions and prove the invariant for every reachable state.
#inveil_gen_theorems (certificate := HeadCorrect)

end LocksAuxiliaryVarsLockHSConcrete

/-! ## Refinement map -/

-- The history variable records turn. The stutter rank distinguishes the intermediate labels.
refinement_map PetersonSpec {
  state_map c =>
    let projectPC := fun p =>
      let q := if p = LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.Proc1 then LocksAuxiliaryVarsLockHSConcrete.proc_EnumClass.Proc1 else LocksAuxiliaryVarsLockHSConcrete.proc_EnumClass.Proc2
      if c.pc q = LocksAuxiliaryVarsLockHSConcrete.pcT_EnumClass.PcL0 then LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA0
      else if c.pc q = LocksAuxiliaryVarsLockHSConcrete.pcT_EnumClass.PcL1 then LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA1
      else if c.pc q = LocksAuxiliaryVarsLockHSConcrete.pcT_EnumClass.PcL2 then LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA4
      else if c.contextProc = q ∧ c.rank = LocksAuxiliaryVarsLockHSConcrete.rankT_EnumClass.Two then LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA2
      else if c.contextProc = q ∧ c.rank = LocksAuxiliaryVarsLockHSConcrete.rankT_EnumClass.One then LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA3
      else LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcCs
    {
      pc := projectPC
      c := fun p => decide (projectPC p = LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA2 ∨ projectPC p = LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA3 ∨
        projectPC p = LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcCs ∨ projectPC p = LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA4)
      turn := if c.hTurn = LocksAuxiliaryVarsLockHSConcrete.proc_EnumClass.Proc1 then LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.Proc1
        else LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.Proc2
    }
}

#refinement_goal PetersonSpec : LocksAuxiliaryVarsLockHSConcrete => LocksAuxiliaryVarsPetersonConcrete

/-! ## Forward simulation -/

open LocksAuxiliaryVarsLockHSConcrete

theorem PetersonSpec.forwardSimulation : PetersonSpec.ProofObligation := by
  intro hInv
  unfold PetersonSpec.Obligation
  intro proc pcT rankT _ _ _ _ _ _ _ _ _ petersonProc petersonPC _ _ _ _ _ _
  have d_proc_Proc1_Proc2 : (proc_EnumClass.Proc1 : proc) ≠ proc_EnumClass.Proc2 := by grind
  have d_proc_Proc2_Proc1 : (proc_EnumClass.Proc2 : proc) ≠ proc_EnumClass.Proc1 := by grind
  have d_pcT_PcL0_PcL1 : (pcT_EnumClass.PcL0 : pcT) ≠ pcT_EnumClass.PcL1 := by grind
  have d_pcT_PcL0_PcCs : (pcT_EnumClass.PcL0 : pcT) ≠ pcT_EnumClass.PcCs := by grind
  have d_pcT_PcL0_PcL2 : (pcT_EnumClass.PcL0 : pcT) ≠ pcT_EnumClass.PcL2 := by grind
  have d_pcT_PcL1_PcL0 : (pcT_EnumClass.PcL1 : pcT) ≠ pcT_EnumClass.PcL0 := by grind
  have d_pcT_PcL1_PcCs : (pcT_EnumClass.PcL1 : pcT) ≠ pcT_EnumClass.PcCs := by grind
  have d_pcT_PcL1_PcL2 : (pcT_EnumClass.PcL1 : pcT) ≠ pcT_EnumClass.PcL2 := by grind
  have d_pcT_PcCs_PcL0 : (pcT_EnumClass.PcCs : pcT) ≠ pcT_EnumClass.PcL0 := by grind
  have d_pcT_PcCs_PcL1 : (pcT_EnumClass.PcCs : pcT) ≠ pcT_EnumClass.PcL1 := by grind
  have d_pcT_PcCs_PcL2 : (pcT_EnumClass.PcCs : pcT) ≠ pcT_EnumClass.PcL2 := by grind
  have d_pcT_PcL2_PcL0 : (pcT_EnumClass.PcL2 : pcT) ≠ pcT_EnumClass.PcL0 := by grind
  have d_pcT_PcL2_PcL1 : (pcT_EnumClass.PcL2 : pcT) ≠ pcT_EnumClass.PcL1 := by grind
  have d_pcT_PcL2_PcCs : (pcT_EnumClass.PcL2 : pcT) ≠ pcT_EnumClass.PcCs := by grind
  have d_rankT_Top_Two : (rankT_EnumClass.Top : rankT) ≠ rankT_EnumClass.Two := by grind
  have d_rankT_Top_One : (rankT_EnumClass.Top : rankT) ≠ rankT_EnumClass.One := by grind
  have d_rankT_Two_Top : (rankT_EnumClass.Two : rankT) ≠ rankT_EnumClass.Top := by grind
  have d_rankT_Two_One : (rankT_EnumClass.Two : rankT) ≠ rankT_EnumClass.One := by grind
  have d_rankT_One_Top : (rankT_EnumClass.One : rankT) ≠ rankT_EnumClass.Top := by grind
  have d_rankT_One_Two : (rankT_EnumClass.One : rankT) ≠ rankT_EnumClass.Two := by grind
  have d_petersonProc_Proc1_Proc2 : (LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.Proc1 : petersonProc) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.Proc2 := by grind
  have d_petersonProc_Proc2_Proc1 : (LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.Proc2 : petersonProc) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.Proc1 := by grind
  have d_petersonPC_PcA0_PcA1 : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA0 : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA1 := by grind
  have d_petersonPC_PcA0_PcA2 : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA0 : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA2 := by grind
  have d_petersonPC_PcA0_PcA3 : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA0 : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA3 := by grind
  have d_petersonPC_PcA0_PcCs : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA0 : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcCs := by grind
  have d_petersonPC_PcA0_PcA4 : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA0 : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA4 := by grind
  have d_petersonPC_PcA1_PcA0 : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA1 : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA0 := by grind
  have d_petersonPC_PcA1_PcA2 : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA1 : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA2 := by grind
  have d_petersonPC_PcA1_PcA3 : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA1 : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA3 := by grind
  have d_petersonPC_PcA1_PcCs : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA1 : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcCs := by grind
  have d_petersonPC_PcA1_PcA4 : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA1 : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA4 := by grind
  have d_petersonPC_PcA2_PcA0 : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA2 : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA0 := by grind
  have d_petersonPC_PcA2_PcA1 : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA2 : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA1 := by grind
  have d_petersonPC_PcA2_PcA3 : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA2 : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA3 := by grind
  have d_petersonPC_PcA2_PcCs : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA2 : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcCs := by grind
  have d_petersonPC_PcA2_PcA4 : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA2 : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA4 := by grind
  have d_petersonPC_PcA3_PcA0 : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA3 : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA0 := by grind
  have d_petersonPC_PcA3_PcA1 : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA3 : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA1 := by grind
  have d_petersonPC_PcA3_PcA2 : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA3 : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA2 := by grind
  have d_petersonPC_PcA3_PcCs : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA3 : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcCs := by grind
  have d_petersonPC_PcA3_PcA4 : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA3 : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA4 := by grind
  have d_petersonPC_PcCs_PcA0 : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcCs : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA0 := by grind
  have d_petersonPC_PcCs_PcA1 : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcCs : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA1 := by grind
  have d_petersonPC_PcCs_PcA2 : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcCs : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA2 := by grind
  have d_petersonPC_PcCs_PcA3 : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcCs : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA3 := by grind
  have d_petersonPC_PcCs_PcA4 : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcCs : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA4 := by grind
  have d_petersonPC_PcA4_PcA0 : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA4 : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA0 := by grind
  have d_petersonPC_PcA4_PcA1 : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA4 : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA1 := by grind
  have d_petersonPC_PcA4_PcA2 : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA4 : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA2 := by grind
  have d_petersonPC_PcA4_PcA3 : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA4 : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA3 := by grind
  have d_petersonPC_PcA4_PcCs : (LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcA4 : petersonPC) ≠ LocksAuxiliaryVarsPetersonConcrete.petersonPC_EnumClass.PcCs := by grind
  constructor
  · intros
    trivial
  · intro th s _ hi
    simp only [nextSimp, substateSimp] at hi ⊢
    subst hi
    simp only [PetersonSpec.stateMap, setIn]
    simp [d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
  · intro th s lbl post _ hr hs
    have hValid := hInv proc pcT rankT petersonProc petersonPC th s hr
    simp only [Invariants] at hValid
    obtain ⟨hctx, hlock, hmutex⟩ := hValid
    have hctx' : s.rank ≠ rankT_EnumClass.Top → s.pc s.contextProc = pcT_EnumClass.PcCs := hctx
    have hlock' : ∀ P, s.pc P = pcT_EnumClass.PcCs ∨ s.pc P = pcT_EnumClass.PcL2 → s.lock = 0 := hlock
    have hmutex' : ∀ P Q, (s.pc P = pcT_EnumClass.PcCs ∨ s.pc P = pcT_EnumClass.PcL2) → (s.pc Q = pcT_EnumClass.PcCs ∨ s.pc Q = pcT_EnumClass.PcL2) → P = Q := hmutex
    clear hctx hlock hmutex
    cases lbl with
    | l0 self =>
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hrk, hpc, hs⟩ := hs
      subst hs
      left
      refine ⟨.a0 (if self = proc_EnumClass.Proc1 then LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.Proc1 else LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.Proc2), ?_⟩
      simp only [nextSimp, substateSimp, PetersonSpec.stateMap]
      rcases proc_EnumClass.complete self with h | h <;> subst h
      · refine ⟨?_, ?_⟩
        · simp [hpc, hrk, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
        · congr 1 <;> (try funext x) <;> (try (rcases LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.complete x with hx | hx <;> subst hx)) <;> simp [hpc, hrk, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
      · refine ⟨?_, ?_⟩
        · simp [hpc, hrk, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
        · congr 1 <;> (try funext x) <;> (try (rcases LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.complete x with hx | hx <;> subst hx)) <;> simp [hpc, hrk, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
    | l1HS self =>
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hguard, hs⟩ := hs
      by_cases hTop : s.rank = rankT_EnumClass.Top
      · rw [if_pos hTop] at hs
        subst hs
        have hpc : s.pc self = pcT_EnumClass.PcL1 := by
          rcases hguard with ⟨_, h, _⟩ | ⟨h, _⟩
          · exact h
          · exact absurd hTop h
        left
        refine ⟨.a1 (if self = proc_EnumClass.Proc1 then LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.Proc1 else LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.Proc2), ?_⟩
        simp only [nextSimp, substateSimp, PetersonSpec.stateMap]
        rcases proc_EnumClass.complete self with h | h <;> subst h
        · refine ⟨?_, ?_⟩
          · simp [hpc, hTop, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
          · congr 1 <;> (try funext x) <;> (try (rcases LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.complete x with hx | hx <;> subst hx)) <;> simp [hpc, hTop, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
        · refine ⟨?_, ?_⟩
          · simp [hpc, hTop, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
          · congr 1 <;> (try funext x) <;> (try (rcases LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.complete x with hx | hx <;> subst hx)) <;> simp [hpc, hTop, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
      · have hctxself : s.contextProc = self := by
          rcases hguard with ⟨h, _, _⟩ | ⟨_, h⟩
          · exact absurd h hTop
          · exact h
        have hcs0 : s.pc self = pcT_EnumClass.PcCs := by
          have := hctx' hTop
          rw [hctxself] at this
          exact this
        rw [if_neg hTop] at hs
        by_cases hTwo : s.rank = rankT_EnumClass.Two
        · rw [if_pos hTwo] at hs
          subst hs
          left
          refine ⟨.a2 (if self = proc_EnumClass.Proc1 then LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.Proc1 else LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.Proc2), ?_⟩
          simp only [nextSimp, substateSimp, PetersonSpec.stateMap]
          rcases proc_EnumClass.complete self with h | h <;> subst h
          · refine ⟨?_, ?_⟩
            · simp [hcs0, hctxself, hTwo, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
            · congr 1 <;> (try funext x) <;> (try (rcases LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.complete x with hx | hx <;> subst hx)) <;> simp [hcs0, hctxself, hTwo, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
          · refine ⟨?_, ?_⟩
            · simp [hcs0, hctxself, hTwo, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
            · congr 1 <;> (try funext x) <;> (try (rcases LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.complete x with hx | hx <;> subst hx)) <;> simp [hcs0, hctxself, hTwo, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
        · rw [if_neg hTwo] at hs
          subst hs
          have hOne : s.rank = rankT_EnumClass.One := by
            rcases rankT_EnumClass.complete s.rank with h | h | h
            · exact absurd h hTop
            · exact absurd h hTwo
            · exact h
          left
          refine ⟨.a3 (if self = proc_EnumClass.Proc1 then LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.Proc1 else LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.Proc2), ?_⟩
          simp only [nextSimp, substateSimp, PetersonSpec.stateMap]
          rcases proc_EnumClass.complete self with h | h <;> subst h
          · have hm := hmutex' proc_EnumClass.Proc1 proc_EnumClass.Proc2 (Or.inl hcs0)
            rcases pcT_EnumClass.complete (s.pc proc_EnumClass.Proc2) with h2 | h2 | h2 | h2
            · refine ⟨?_, ?_, ?_⟩
              · simp [hcs0, hctxself, hOne, h2, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
              · simp [hcs0, hctxself, hOne, h2, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
              · congr 1 <;> (try funext x) <;> (try (rcases LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.complete x with hx | hx <;> subst hx)) <;> simp [hcs0, hctxself, hOne, h2, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
            · refine ⟨?_, ?_, ?_⟩
              · simp [hcs0, hctxself, hOne, h2, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
              · simp [hcs0, hctxself, hOne, h2, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
              · congr 1 <;> (try funext x) <;> (try (rcases LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.complete x with hx | hx <;> subst hx)) <;> simp [hcs0, hctxself, hOne, h2, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
            · simp [h2, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs] at hm
            · simp [h2, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs] at hm
          · have hm := hmutex' proc_EnumClass.Proc2 proc_EnumClass.Proc1 (Or.inl hcs0)
            rcases pcT_EnumClass.complete (s.pc proc_EnumClass.Proc1) with h2 | h2 | h2 | h2
            · refine ⟨?_, ?_, ?_⟩
              · simp [hcs0, hctxself, hOne, h2, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
              · simp [hcs0, hctxself, hOne, h2, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
              · congr 1 <;> (try funext x) <;> (try (rcases LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.complete x with hx | hx <;> subst hx)) <;> simp [hcs0, hctxself, hOne, h2, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
            · refine ⟨?_, ?_, ?_⟩
              · simp [hcs0, hctxself, hOne, h2, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
              · simp [hcs0, hctxself, hOne, h2, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
              · congr 1 <;> (try funext x) <;> (try (rcases LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.complete x with hx | hx <;> subst hx)) <;> simp [hcs0, hctxself, hOne, h2, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
            · simp [h2, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs] at hm
            · simp [h2, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs] at hm
    | cs self =>
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hrk, hpc, hs⟩ := hs
      subst hs
      left
      refine ⟨.cs (if self = proc_EnumClass.Proc1 then LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.Proc1 else LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.Proc2), ?_⟩
      simp only [nextSimp, substateSimp, PetersonSpec.stateMap]
      rcases proc_EnumClass.complete self with h | h <;> subst h
      · refine ⟨?_, ?_⟩
        · simp [hpc, hrk, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
        · congr 1 <;> (try funext x) <;> (try (rcases LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.complete x with hx | hx <;> subst hx)) <;> simp [hpc, hrk, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
      · refine ⟨?_, ?_⟩
        · simp [hpc, hrk, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
        · congr 1 <;> (try funext x) <;> (try (rcases LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.complete x with hx | hx <;> subst hx)) <;> simp [hpc, hrk, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
    | l2 self =>
      simp only [nextSimp, substateSimp] at hs
      obtain ⟨hrk, hpc, hs⟩ := hs
      subst hs
      left
      refine ⟨.a4 (if self = proc_EnumClass.Proc1 then LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.Proc1 else LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.Proc2), ?_⟩
      simp only [nextSimp, substateSimp, PetersonSpec.stateMap]
      rcases proc_EnumClass.complete self with h | h <;> subst h
      · refine ⟨?_, ?_⟩
        · simp [hpc, hrk, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
        · congr 1 <;> (try funext x) <;> (try (rcases LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.complete x with hx | hx <;> subst hx)) <;> simp [hpc, hrk, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
      · refine ⟨?_, ?_⟩
        · simp [hpc, hrk, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
        · congr 1 <;> (try funext x) <;> (try (rcases LocksAuxiliaryVarsPetersonConcrete.petersonProc_EnumClass.complete x with hx | hx <;> subst hx)) <;> simp [hpc, hrk, d_proc_Proc1_Proc2, d_proc_Proc2_Proc1, d_pcT_PcL0_PcL1, d_pcT_PcL0_PcCs, d_pcT_PcL0_PcL2, d_pcT_PcL1_PcL0, d_pcT_PcL1_PcCs, d_pcT_PcL1_PcL2, d_pcT_PcCs_PcL0, d_pcT_PcCs_PcL1, d_pcT_PcCs_PcL2, d_pcT_PcL2_PcL0, d_pcT_PcL2_PcL1, d_pcT_PcL2_PcCs, d_rankT_Top_Two, d_rankT_Top_One, d_rankT_Two_Top, d_rankT_Two_One, d_rankT_One_Top, d_rankT_One_Two, d_petersonProc_Proc1_Proc2, d_petersonProc_Proc2_Proc1, d_petersonPC_PcA0_PcA1, d_petersonPC_PcA0_PcA2, d_petersonPC_PcA0_PcA3, d_petersonPC_PcA0_PcCs, d_petersonPC_PcA0_PcA4, d_petersonPC_PcA1_PcA0, d_petersonPC_PcA1_PcA2, d_petersonPC_PcA1_PcA3, d_petersonPC_PcA1_PcCs, d_petersonPC_PcA1_PcA4, d_petersonPC_PcA2_PcA0, d_petersonPC_PcA2_PcA1, d_petersonPC_PcA2_PcA3, d_petersonPC_PcA2_PcCs, d_petersonPC_PcA2_PcA4, d_petersonPC_PcA3_PcA0, d_petersonPC_PcA3_PcA1, d_petersonPC_PcA3_PcA2, d_petersonPC_PcA3_PcCs, d_petersonPC_PcA3_PcA4, d_petersonPC_PcCs_PcA0, d_petersonPC_PcCs_PcA1, d_petersonPC_PcCs_PcA2, d_petersonPC_PcCs_PcA3, d_petersonPC_PcCs_PcA4, d_petersonPC_PcA4_PcA0, d_petersonPC_PcA4_PcA1, d_petersonPC_PcA4_PcA2, d_petersonPC_PcA4_PcA3, d_petersonPC_PcA4_PcCs]
    | stutter =>
      simp only [nextSimp, substateSimp] at hs
      subst hs
      right
      rfl

/-- The concrete protocol simulates the target under the specified refinement map. -/
theorem PetersonSpec.refines : PetersonSpec.Obligation := by
  apply PetersonSpec.forwardSimulation
  unfold PetersonSpec.BaselineInvariant
  intros
  apply LocksAuxiliaryVarsLockHSConcrete.HeadCorrect
  assumption

#chain_audit PetersonSpec.refines certificate LocksAuxiliaryVarsLockHSConcrete
