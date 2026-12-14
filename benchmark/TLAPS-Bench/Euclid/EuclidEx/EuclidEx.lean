import VeilRefinement.Frontend

/-! Translation of `Euclid/Euclid-Hyperbook/EuclidExModel.tla`, `EuclidEx/GCD.tla` (`GCD`)
    and `EuclidExDefs.tla` (`PartialCorrectness`), with the theorem wrapper in
    `EuclidEx.tla`.

    The constants `M`, `N` are `bigM`, `bigN`. -/

veil module EuclidEuclidExConcrete

enum pcT = {Lbl1, PcDone}

immutable individual bigM : Int
immutable individual bigN : Int

individual x : Int
individual y : Int
individual pc : pcT

#gen_state

-- `ASSUME MNPosInt == M \in Nat \ {0} /\ N \in Nat \ {0}`
assumption [MNPosInt] (bigM ≥ 0 ∧ bigM ≠ 0) ∧ (bigN ≥ 0 ∧ bigN ≠ 0)

-- Positive common divisors lie in 1..M. Their maximum is unchanged by
-- removing nonpositive divisors, since 1 divides both positive inputs.
ghost relation isGCDofMN (g : Int) :=
  (1 ≤ g ∧ g ≤ bigM ∧ bigM % g = 0 ∧ bigN % g = 0) ∧
  ∀ k : Int, 1 ≤ k → k ≤ bigM → bigM % k = 0 → bigN % k = 0 → k ≤ g

after_init {
  x := bigM
  y := bigN
  pc := Lbl1
}

action Lbl_1 {
  require pc = Lbl1
  if x ≠ y then
    if x < y then
      y := y - x
    else
      x := x - y
    pc := Lbl1
  else
    pc := PcDone
}

-- `pc = "Done" /\ UNCHANGED vars` is a stuttering step and is not modelled.

-- `PartialCorrectness == (pc = "Done") => (x = y) /\ (x = GCD(M, N))`
safety [PartialCorrectness] pc = PcDone → x = y ∧ isGCDofMN x

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end EuclidEuclidExConcrete
