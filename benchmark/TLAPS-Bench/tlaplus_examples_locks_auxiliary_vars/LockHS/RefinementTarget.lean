import VeilRefinement.Frontend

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

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end LocksAuxiliaryVarsPetersonConcrete
