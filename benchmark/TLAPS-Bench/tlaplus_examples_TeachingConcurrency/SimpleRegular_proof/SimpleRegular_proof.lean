import VeilRefinement.Frontend
import VeilRefinement.TLA.FinSetMembers

/-! Translation of `SimpleRegular_proof/SimpleRegular.tla`
    (model, `TypeOK`, `Inv`), with the theorem wrappers in
    `SimpleRegular_proof.tla`.

    The process sort is indexed bijectively by the source domain `0..N-1`.
    The predecessor law fixes the source's modulo indexing on the ring. -/

veil module TeachingConcurrencySimpleRegularProofConcrete

type proc
type bitset
instantiate sets : TLA.FinSet Int bitset
instantiate setMembers : TLA.FinSetMembers Int bitset
open TLA

enum pcT = {PcA1, PcA2, PcB, PcDone}

immutable individual bigN : Int
immutable function procIndex : proc → Int
immutable function previous : proc → proc

function x : proc → bitset
function y : proc → Int
function pc : proc → pcT

#gen_state

-- `ASSUME NAssump == (N \in Nat) /\ (N > 0)`
assumption [NAssump] bigN ≥ 0 ∧ bigN > 0
assumption [processRange] ∀ p : proc, 0 ≤ procIndex p ∧ procIndex p < bigN
assumption [processDistinct] ∀ p q : proc, procIndex p = procIndex q → p = q
assumption [processComplete] ∀ i : Int, 0 ≤ i → i < bigN → ∃ p : proc, procIndex p = i
assumption [ringPredecessor] ∀ p : proc, procIndex (previous p) = (procIndex p - (1 : Int)) % bigN

prove_on_instantiation { bitset := Finset Int }
assumption [setEmpty] ∀ v : Int, ¬ FinSet.mem v (FinSet.empty : bitset)
assumption [setInsert] ∀ (v w : Int) (s : bitset), FinSet.mem v (FinSet.insert w s) ↔ v = w ∨ FinSet.mem v s
assumption [setExt] ∀ s t : bitset, (∀ v : Int, FinSet.mem v s = FinSet.mem v t) → s = t

after_init {
  x I := FinSet.insert (0 : Int) (FinSet.empty : bitset)
  y I := (0 : Int)
  pc I := PcA1
}

-- `Next == (\E self \in 0..N-1 : proc(self)) \/ Terminating`,
-- `proc(self) == a1(self) \/ a2(self) \/ b(self)`.

action a1 (self : proc) {
  require pc self = PcA1
  x self := FinSet.insert (0 : Int) (FinSet.insert (1 : Int) (FinSet.empty : bitset))
  pc self := PcA2
}

action a2 (self : proc) {
  require pc self = PcA2
  x self := FinSet.insert (1 : Int) (FinSet.empty : bitset)
  pc self := PcB
}

-- `\E v \in x[(self-1) % N] : y' = [y EXCEPT ![self] = v]`
action b (self : proc) {
  require pc self = PcB
  let v : Int :| FinSet.mem v (x (previous self))
  y self := v
  pc self := PcDone
}

action Terminating {
  require ∀ p, pc p = PcDone
}

-- `TypeOK == x \in [0..(N-1) -> (SUBSET {0, 1}) \ {{}}]
--             /\ y \in [0..(N-1) -> {0,1}]
--             /\ pc \in [0..(N-1) -> {"a1", "a2", "b", "Done"}]`.
-- The domains and the `pc` range are carried by the sorts; `x[i]` being a
-- non-empty subset of `{0, 1}` and the range of `y` are not.
safety [TypeOK]
  ∀ i : proc,
    ((∀ v : Int, FinSet.mem v (x i) → v = 0 ∨ v = 1) ∧ (∃ v : Int, FinSet.mem v (x i))) ∧ (y i = 0 ∨ y i = 1)

-- `Inv == TypeOK /\ \A i \in 0..(N-1) : (pc[i] \in {"b", "Done"}) => (x[i] = {1})
--         /\ (\E i \in 0..(N-1) : pc[i] /= "Done") \/ (\E i \in 0..(N-1) : y[i] = 1)`,
-- with `TypeOK` restated as above.
safety [Inv]
  (∀ i : proc,
    ((∀ v : Int, FinSet.mem v (x i) → v = 0 ∨ v = 1) ∧ (∃ v : Int, FinSet.mem v (x i))) ∧ (y i = 0 ∨ y i = 1)) ∧
  (∀ i : proc, (pc i = PcB ∨ pc i = PcDone) → x i = FinSet.insert (1 : Int) (FinSet.empty : bitset)) ∧
  ((∃ i : proc, pc i ≠ PcDone) ∨ (∃ i : proc, y i = 1))

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end TeachingConcurrencySimpleRegularProofConcrete
