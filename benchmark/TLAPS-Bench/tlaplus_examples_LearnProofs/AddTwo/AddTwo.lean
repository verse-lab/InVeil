import VeilRefinement.Frontend

/-! Translation of `AddTwoModel.tla`
    and `AddTwoDefs.tla` (`TypeOK`, `Even`), with the theorem wrappers in
    `AddTwo.tla`.

    `x` is an `Int` so that `TypeOK == x \in Nat` is a stated clause rather
    than a fact of the sort. -/

veil module LearnProofsAddTwoConcrete

individual x : Int

#gen_state

after_init {
  x := (0 : Int)
}

-- `Next == x' = x + 2` (named `addTwo`: Veil generates its own `Next`)
action addTwo {
  x := x + (2 : Int)
}

-- `TypeOK == x \in Nat`
safety [TypeOK] x ≥ 0

-- `Even == 2|x`
safety [Even] x ≥ 0 ∧ x % 2 = 0

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end LearnProofsAddTwoConcrete
