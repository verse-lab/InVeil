import VeilRefinement.Frontend

/-! Translation of `SumAndMax/SumAndMaxModel.tla` and
    `SumAndMaxDefs.tla` (`Correctness`), with the theorem wrapper in
    `SumAndMax.tla`.

    The constant `N` is `bigN`; the constant array `a \in [0..(N-1) -> Nat]`
    is the immutable function `arr : Int → Int`, of which only `0..N-1` is
    read. The variable `max` is `maxV` (Lean's `max` is a library function). -/

veil module SumAndMaxConcrete

enum pcT = {Lbl1, PcDone}

immutable individual bigN : Int
immutable function arr : Int → Int

individual sum : Int
individual maxV : Int
individual i : Int
individual pc : pcT

#gen_state

-- `ASSUME NType == N \in Nat`
assumption [NType] bigN ≥ 0
-- `ASSUME aType == a \in [0..(N-1) -> Nat]`; the domain is carried by the
-- encoding, the range is not.
assumption [aType] ∀ k : Int, 0 ≤ k → k ≤ bigN - 1 → arr k ≥ 0

after_init {
  sum := (0 : Int)
  maxV := (0 : Int)
  i := (0 : Int)
  pc := Lbl1
}

action Lbl_1 {
  require pc = Lbl1
  if i < bigN then
    if maxV < arr i then
      maxV := arr i
    sum := sum + arr i
    i := i + (1 : Int)
    pc := Lbl1
  else
    pc := PcDone
}

-- `pc = "Done" /\ UNCHANGED vars` is a stuttering step and is not modelled.

-- `Correctness == pc = "Done" => sum =< N*max`
safety [Correctness] pc = PcDone → sum ≤ bigN * maxV

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end SumAndMaxConcrete
