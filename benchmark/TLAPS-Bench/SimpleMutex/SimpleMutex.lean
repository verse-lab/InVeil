import VeilRefinement.Frontend

/-! Translation of `SimpleMutex/SimpleMutexModel.tla` and the
    `MutualExclusion` property of `SimpleMutex/SimpleMutexDefs.tla` (theorem
    `Safety` in `SimpleMutex/SimpleMutex.tla`).

    `ProcSet == {0, 1}` becomes the two-constructor enum `proc`; `1 - self`
    is inlined as `if self = Proc0 then Proc1 else Proc0`. The `Terminating`
    disjunct of `Next` (all processes `"Done"` and `UNCHANGED vars`) is a
    stuttering step and is not modelled. -/
veil module SimpleMutexSimpleMutexConcrete

enum proc = {Proc0, Proc1}
-- The PlusCal labels of process `p`, plus the terminal `"Done"`.
enum pcT = {PcA, PcB, PcCs, PcDone}

relation trying : proc → Bool
function pc : proc → pcT

#gen_state

after_init {
  trying I := false
  pc S := PcA
}

action a (self : proc) {
  require pc self = PcA
  trying self := true
  pc self := PcB
}

action b (self : proc) {
  require pc self = PcB
  require ¬ trying (if self = Proc0 then Proc1 else Proc0)
  pc self := PcCs
}

action cs (self : proc) {
  require pc self = PcCs
  pc self := PcDone
}

-- `MutualExclusion == ~(pc[0] = "cs" /\ pc[1] = "cs")`
safety [MutualExclusion]
  ¬ (pc Proc0 = PcCs ∧ pc Proc1 = PcCs)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end SimpleMutexSimpleMutexConcrete
