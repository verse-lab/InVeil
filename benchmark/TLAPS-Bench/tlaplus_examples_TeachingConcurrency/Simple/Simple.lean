import VeilRefinement.Frontend

/-! Translation of `SimpleModel.tla` and
    `SimpleDefs.tla` (`PCorrect`), with the theorem wrappers in `Simple.tla`.

    The process sort is indexed bijectively by the source domain `0..N-1`.
    The predecessor law fixes the source's modulo indexing on the ring. -/

veil module TeachingConcurrencySimpleConcrete

type proc
enum pcT = {PcA, PcB, PcDone}

immutable individual bigN : Int
immutable function procIndex : proc → Int
immutable function previous : proc → proc

function x : proc → Int
function y : proc → Int
function pc : proc → pcT

#gen_state

-- `ASSUME NAssump == (N \in Nat) /\ (N > 0)`
assumption [NAssump] bigN ≥ 0 ∧ bigN > 0
assumption [processRange] ∀ p : proc, 0 ≤ procIndex p ∧ procIndex p < bigN
assumption [processDistinct] ∀ p q : proc, procIndex p = procIndex q → p = q
assumption [processComplete] ∀ i : Int, 0 ≤ i → i < bigN → ∃ p : proc, procIndex p = i
assumption [ringPredecessor] ∀ p : proc, procIndex (previous p) = (procIndex p - (1 : Int)) % bigN

after_init {
  x I := (0 : Int)
  y I := (0 : Int)
  pc I := PcA
}

-- `Next == (\E self \in 0..N-1 : proc(self)) \/ Terminating`,
-- `proc(self) == a(self) \/ b(self)`.

action a (self : proc) {
  require pc self = PcA
  x self := (1 : Int)
  pc self := PcB
}

-- `y' = [y EXCEPT ![self] = x[(self-1) % N]]`; Lean's `Int` `%` is `Int.emod`,
-- which agrees with TLA+'s `%` for `N > 0`.
action b (self : proc) {
  require pc self = PcB
  y self := x (previous self)
  pc self := PcDone
}

action Terminating {
  require ∀ p, pc p = PcDone
}

-- `PCorrect == (\A i \in 0..(N-1) : pc[i] = "Done") => (\E i \in 0..(N-1) : y[i] = 1)`.
-- Both `Correctness` and `Correctness2` state `Spec => []PCorrect`.
safety [PCorrect]
  (∀ i : proc, pc i = PcDone) → (∃ i : proc, y i = 1)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end TeachingConcurrencySimpleConcrete
