import VeilRefinement.Frontend

/-! Translation of `FindHighestModel.tla` and
    `FindHighestDefs.tla` (`TypeOK`, `InductiveInvariant`, `DoneIndexValue`,
    `Correctness`), with the theorem wrappers in `FindHighest.tla`.

    The source never updates `f`. Its initial choice is carried by the
    immutable pair `fLen` and `f`, so one finite run selects its input
    explicitly and the symbolic model quantifies over all original inputs. -/

veil module LearnProofsFindHighestConcrete

enum pcT = {PcLb, PcDone}

immutable function f : Int → Int
immutable individual fLen : Int
individual h : Int
individual i : Int
individual pc : pcT

#gen_state

assumption [inputIsNatSequence] fLen ≥ (0 : Int) ∧
  ∀ k : Int, (1 : Int) ≤ k → k ≤ fLen → f k ≥ (0 : Int)

-- The choice of f in Init is represented by the theory.
after_init {
  h := (-1 : Int)
  i := (1 : Int)
  pc := PcLb
}

-- `lb`; `max(a, b) == IF a >= b THEN a ELSE b` is inlined.
action lb {
  require pc = PcLb
  if i ≤ fLen then
    h := if h ≥ f i then h else f i
    i := i + (1 : Int)
    pc := PcLb
  else
    pc := PcDone
}

-- `Terminating == pc = "Done" /\ UNCHANGED vars` is a stuttering step and is
-- not modelled.

-- `TypeOK == f \in Seq(Nat) /\ i \in 1..(Len(f) + 1) /\ i \in Nat /\ h \in Nat \cup {-1}`
safety [TypeOK]
  (fLen ≥ 0 ∧ ∀ k, 1 ≤ k → k ≤ fLen → f k ≥ 0) ∧
  (1 ≤ i ∧ i ≤ fLen + 1) ∧
  i ≥ 0 ∧
  (h ≥ 0 ∨ h = -1)

-- `InductiveInvariant == \A idx \in 1..(i - 1) : f[idx] <= h`
safety [InductiveInvariant] ∀ idx, 1 ≤ idx → idx ≤ i - 1 → f idx ≤ h

-- `DoneIndexValue == pc = "Done" => i = Len(f) + 1`
safety [DoneIndexValue] pc = PcDone → i = fLen + 1

-- `Correctness == pc = "Done" => \A idx \in DOMAIN f : f[idx] <= h`
safety [Correctness] pc = PcDone → ∀ idx, 1 ≤ idx → idx ≤ fLen → f idx ≤ h

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end LearnProofsFindHighestConcrete
