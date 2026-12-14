import VeilRefinement.Frontend

/-! The pinned BinarySearch model keeps its input sequence and search key
    constant along every trace. The sequence and key sorts have executable
    realizations, while their numeric observations remain symbolic. -/
veil module LoopInvarianceBinarySearchConcrete

type inputSeq
type query
enum pcT = {PcA, PcDone}

immutable relation values : Int → Bool
immutable function queryNumber : query → Int
immutable function inputLength : inputSeq → Nat
immutable function inputRead : inputSeq → Int → Int

individual seq : inputSeq
individual val : query
individual low : Int
individual high : Int
individual result : Int
individual pc : pcT

#gen_state

-- Every source search key is represented, including when Values is empty.
assumption [queryCoverage] ∀ n, values n → ∃ q : query, queryNumber q = n
assumption [queryInjective] ∀ q r : query, queryNumber q = queryNumber r → q = r

after_init {
  seq := *
  val := *
  assume ∀ k : Int, 1 ≤ k → k ≤ (inputLength seq : Int) → values (inputRead seq k)
  assume ∀ i : Int, 1 ≤ i → i ≤ (inputLength seq : Int) →
    ∀ j : Int, 1 ≤ j → j ≤ (inputLength seq : Int) → i < j → inputRead seq i ≤ inputRead seq j
  assume values (queryNumber val)
  low := (1 : Int)
  high := (inputLength seq : Int)
  result := (0 : Int)
  pc := PcA
}

-- Integer division by the positive divisor 2 is the source's floor division.
action a {
  require pc = PcA
  if low ≤ high ∧ result = (0 : Int) then
    let mid := (low + high) / (2 : Int)
    let mval := inputRead seq mid
    if mval = queryNumber val then
      result := mid
    else
      if queryNumber val < mval then
        high := mid - (1 : Int)
      else
        low := mid + (1 : Int)
    pc := PcA
  else
    pc := PcDone
}

-- The source terminal step leaves all variables unchanged.
safety [resultCorrect]
  pc = PcDone →
    (((∃ i : Int, 1 ≤ i ∧ i ≤ (inputLength seq : Int) ∧ inputRead seq i = queryNumber val) →
       inputRead seq result = queryNumber val) ∧
     (¬ (∃ i : Int, 1 ≤ i ∧ i ≤ (inputLength seq : Int) ∧ inputRead seq i = queryNumber val) →
       result = 0))

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end LoopInvarianceBinarySearchConcrete
