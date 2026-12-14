import VeilRefinement.Frontend

/-! Translation of `EuclidModel.tla`
    (model and `GCD`) and `EuclidDefs.tla` (`ResultCorrect`), with the theorem
    wrapper in `Euclid.tla`.

    The constants `M`, `N` are `bigM`, `bigN`. The `AXIOM`s `GCDProperty1-3`
    are lemmas about `GCD`, not assumptions on the constants, and are not
    added. -/

veil module EuclidEuclidConcrete

immutable individual bigM : Int
immutable individual bigN : Int

individual x : Int
individual y : Int

#gen_state

-- `ASSUME NumberAssumption == M \in Number /\ N \in Number`, `Number == Nat \ {0}`
assumption [NumberAssumption] (bigM ≥ 0 ∧ bigM ≠ 0) ∧ (bigN ≥ 0 ∧ bigN ≠ 0)

-- Positive common divisors lie in 1..M. Their maximum is unchanged by
-- removing nonpositive divisors, since 1 divides both positive inputs.
ghost relation isGCDofMN (g : Int) :=
  (1 ≤ g ∧ g ≤ bigM ∧ bigM % g = 0 ∧ bigN % g = 0) ∧
  ∀ k : Int, 1 ≤ k → k ≤ bigM → bigM % k = 0 → bigN % k = 0 → k ≤ g

-- `Init == (x = M) /\ (y = N)`
after_init {
  x := bigM
  y := bigN
}

-- `Next`, first disjunct
action decY {
  require x < y
  y := y - x
}

-- `Next`, second disjunct
action decX {
  require y < x
  x := x - y
}

-- `ResultCorrect == (x = y) => x = GCD(M, N)`
safety [ResultCorrect] x = y → isGCDofMN x

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end EuclidEuclidConcrete
