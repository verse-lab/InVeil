import VeilRefinement.Frontend

/-! The pinned SumSequence model keeps its input sequence constant along a
    trace. Its prefix sum recurrence is expressed over a sequence carrier,
    so both symbolic checks and finite execution use the same state. -/
veil module LoopInvarianceSumSequenceConcrete

type inputSeq
enum pcT = {PcA, PcDone}

immutable relation values : Int → Bool
immutable function inputLength : inputSeq → Nat
immutable function inputRead : inputSeq → Int → Int
immutable function prefixTotal : inputSeq → Nat → Int

individual seq : inputSeq
individual sum : Int
individual n : Int
individual pc : pcT

#gen_state

assumption [prefixEmpty] ∀ s : inputSeq, prefixTotal s 0 = 0
assumption [prefixStep] ∀ (s : inputSeq) (k : Nat), k < inputLength s →
  prefixTotal s (k + 1) = prefixTotal s k + inputRead s ((k : Int) + 1)

after_init {
  seq := *
  assume ∀ k : Int, 1 ≤ k → k ≤ (inputLength seq : Int) → values (inputRead seq k)
  sum := (0 : Int)
  n := (1 : Int)
  pc := PcA
}

action a {
  require pc = PcA
  if n ≤ (inputLength seq : Int) then
    sum := sum + inputRead seq n
    n := n + (1 : Int)
    pc := PcA
  else
    pc := PcDone
}

-- SeqSum is the prefix sum at the full input length.
safety [PCorrect] pc = PcDone → sum = prefixTotal seq (inputLength seq)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end LoopInvarianceSumSequenceConcrete
