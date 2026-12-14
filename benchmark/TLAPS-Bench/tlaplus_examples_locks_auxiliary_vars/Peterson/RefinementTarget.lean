import VeilRefinement.Frontend

/-! Translation of `LockModel.tla` and the `LockInv`
    property of `LockDefs.tla` (theorem `MutualExclusion` in `Lock.tla`).

    `ProcSet == 1..2` becomes the two-constructor enum `lockProc`. -/
veil module LocksAuxiliaryVarsLockConcrete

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

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end LocksAuxiliaryVarsLockConcrete
