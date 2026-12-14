import VeilRefinement.Frontend

/-! Translation of `Simple_proof/Simple.tla` (model,
    `TypeOK`, `Inv`), with the theorem wrappers in `Simple_proof.tla`.

    The process sort is indexed bijectively by the source domain `0..N-1`.
    The predecessor law fixes the source's modulo indexing on the ring. -/

veil module TeachingConcurrencySimpleProofConcrete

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

-- `TypeOK == x \in [0..(N-1) -> {0,1}] /\ y \in [0..(N-1) -> {0,1}]
--             /\ pc \in [0..(N-1) -> {"a", "b", "Done"}]`.
-- The domains and the `pc` range are carried by the sorts; the value ranges
-- of `x` and `y` are not.
safety [TypeOK]
  ∀ i : proc, (x i = 0 ∨ x i = 1) ∧ (y i = 0 ∨ y i = 1)

-- `Inv == TypeOK /\ \A i \in 0..(N-1) : (pc[i] \in {"b", "Done"}) => (x[i] = 1)
--         /\ (\E i \in 0..(N-1) : pc[i] /= "Done") \/ (\E i \in 0..(N-1) : y[i] = 1)`,
-- with `TypeOK` restated as above.
safety [Inv]
  (∀ i : proc, (x i = 0 ∨ x i = 1) ∧ (y i = 0 ∨ y i = 1)) ∧
  (∀ i : proc, (pc i = PcB ∨ pc i = PcDone) → x i = 1) ∧
  ((∃ i : proc, pc i ≠ PcDone) ∨ (∃ i : proc, y i = 1))

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end TeachingConcurrencySimpleProofConcrete
