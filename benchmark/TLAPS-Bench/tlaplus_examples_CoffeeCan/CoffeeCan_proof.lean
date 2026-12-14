import VeilRefinement.Frontend

/-! Translation of `CoffeeCan_proof/CoffeeCan.tla` (model and
    `TypeInvariant`) with the theorem wrapper in `CoffeeCan_proof.tla`.

    The record `can == [black |-> _, white |-> _]` is the two `Int`
    individuals `black` and `white`. -/

veil module CoffeeCanProofConcrete

immutable individual maxBeanCount : Int

individual black : Int
individual white : Int

#gen_state

-- `ASSUME MaxBeanFact == MaxBeanCount \in Nat /\ MaxBeanCount >= 1`
assumption [MaxBeanFact] maxBeanCount ≥ 0 ∧ maxBeanCount ≥ 1

-- `Init == can \in {c \in Can : c.black + c.white \in 1..MaxBeanCount}`,
-- `Can == [black : 0..MaxBeanCount, white : 0..MaxBeanCount]`.
after_init {
  let blackCount : Int :| 0 ≤ blackCount ∧ blackCount ≤ maxBeanCount
  let minWhite := if blackCount = 0 then (1 : Int) else 0
  let whiteCount : Int :| minWhite ≤ whiteCount ∧ whiteCount ≤ maxBeanCount - blackCount
  black := blackCount
  white := whiteCount
}

-- `BeanCount == can.black + can.white`

action PickSameColorWhite {
  require black + white > (1 : Int)
  require white ≥ (2 : Int)
  black := black + (1 : Int)
  white := white - (2 : Int)
}

action PickSameColorBlack {
  require black + white > (1 : Int)
  require black ≥ (2 : Int)
  black := black - (1 : Int)
}

action PickDifferentColor {
  require black + white > (1 : Int)
  require black ≥ (1 : Int)
  require white ≥ (1 : Int)
  black := black - (1 : Int)
}

action Termination {
  require black + white = (1 : Int)
  pure ()
}

-- `TypeInvariant == can \in Can`; the record shape is carried by the two
-- individuals, the ranges are not.
safety [TypeInvariant]
  (0 ≤ black ∧ black ≤ maxBeanCount) ∧ (0 ≤ white ∧ white ≤ maxBeanCount)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end CoffeeCanProofConcrete
