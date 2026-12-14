import VeilRefinement.Frontend

/-! Abstract `Barriers/Barrier.tla` of the pinned source. -/
veil module BarriersAbstractConcrete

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

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end BarriersAbstractConcrete
