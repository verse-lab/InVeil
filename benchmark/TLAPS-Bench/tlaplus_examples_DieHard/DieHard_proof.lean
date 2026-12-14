import VeilRefinement.Frontend

/-! Translation of `DieHard_proof/DieHard.tla` (model and `TypeOK`)
    with the theorem wrapper in `DieHard_proof.tla`.

    The jugs are `Int`s, not `Nat`s: TLA+'s `-` is integer subtraction, and
    `Nat` would make the `0 =<` half of `TypeOK` true by construction. -/

veil module DieHardProofConcrete

individual big : Int
individual small : Int

#gen_state

after_init {
  big := (0 : Int)
  small := (0 : Int)
}

action FillSmallJug {
  small := (3 : Int)
}

action FillBigJug {
  big := (5 : Int)
}

action EmptySmallJug {
  small := (0 : Int)
}

action EmptyBigJug {
  big := (0 : Int)
}

-- `big' = Min(big + small, 5)`, `small' = small - (big' - big)`,
-- `Min(m,n) == IF m < n THEN m ELSE n`.
action SmallToBig {
  let newBig := if big + small < (5 : Int) then big + small else (5 : Int)
  small := small - (newBig - big)
  big := newBig
}

-- `small' = Min(big + small, 3)`, `big' = big - (small' - small)`.
action BigToSmall {
  let newSmall := if big + small < (3 : Int) then big + small else (3 : Int)
  big := big - (newSmall - small)
  small := newSmall
}

-- `TypeOK == small \in 0..3 /\ big \in 0..5`
safety [TypeOK] (0 ≤ small ∧ small ≤ 3) ∧ (0 ≤ big ∧ big ≤ 5)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end DieHardProofConcrete
