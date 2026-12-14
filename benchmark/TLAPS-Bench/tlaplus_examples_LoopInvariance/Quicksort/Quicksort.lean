import VeilRefinement.Frontend

/-! Quicksort. Sequence identifiers allow
initialization and partition selection to share the first-order protocol.
Positions use zero-based ranks. -/
veil module LoopInvarianceQuicksortConcrete

type inputSeq
type index
enum pcT = {PcA, PcDone}

immutable relation values : Int → Bool
immutable function inputLength : inputSeq → Nat
immutable function inputRead : inputSeq → Nat → Int
immutable function prefixCount : inputSeq → Int → Nat → Nat
immutable function position : index → Nat

individual seq : inputSeq
individual seq0 : inputSeq
relation uIv : index → index → Bool
individual pc : pcT

#gen_state

assumption [DistinctPositions]
  ∀ (a b : index), position a = position b → a = b

assumption [PositionCoverage]
  ∀ (s : inputSeq) (k : Nat), k < inputLength s → ∃ i : index, position i = k

assumption [PrefixCountZero]
  ∀ (s : inputSeq) (v : Int), prefixCount s v 0 = 0

assumption [PrefixCountStep]
  ∀ (s : inputSeq) (v : Int) (k : Nat), k < inputLength s →
    prefixCount s v (k + 1) = prefixCount s v k + (if inputRead s k = v then 1 else 0)

-- It suffices to compare counts at values present in either sequence.
ghost relation permutation (t s : inputSeq) :=
  inputLength t = inputLength s ∧
  ∀ i : index, position i < inputLength s →
    (prefixCount t (inputRead s (position i)) (inputLength t) =
      prefixCount s (inputRead s (position i)) (inputLength s)) ∧
    (prefixCount t (inputRead t (position i)) (inputLength t) =
      prefixCount s (inputRead t (position i)) (inputLength s))

ghost relation inInterval (lo hi i : index) :=
  position lo ≤ position i ∧ position i ≤ position hi

ghost relation partitionOf (lo hi pivot : index) (t s : inputSeq) :=
  permutation t s ∧
  (∀ i : index, position i < inputLength s → ¬ inInterval lo hi i →
    inputRead t (position i) = inputRead s (position i)) ∧
  (∀ i : index, inInterval lo hi i → ∃ j : index, inInterval lo hi j ∧
    inputRead t (position i) = inputRead s (position j)) ∧
  (∀ i j : index, inInterval lo hi i → inInterval lo hi j →
    position i ≤ position pivot ∧ position pivot < position j →
    inputRead t (position i) ≤ inputRead t (position j))

after_init {
  seq := *
  assume 0 < inputLength seq ∧
    ∀ i : index, position i < inputLength seq → values (inputRead seq (position i))
  seq0 := seq
  uIv L H := position L == 0 && position H + 1 == inputLength seq
  pc := PcA
}

action a {
  require pc = PcA
  if ∃ lo hi, uIv lo hi then
    let lo : index :| ∃ hi, uIv lo hi
    let hi : index :| uIv lo hi
    if lo = hi then
      uIv lo hi := false
    else
      let pivot : index :| position lo ≤ position pivot ∧ position pivot < position hi
      let newseq : inputSeq :| partitionOf lo hi pivot newseq seq
      seq := newseq
      uIv L H := (uIv L H && !(L == lo && H == hi)) ||
                 (L == lo && H == pivot) ||
                 (position L == position pivot + 1 && H == hi)
    pc := PcA
  else
    pc := PcDone
}

safety [PCorrect]
  pc = PcDone → permutation seq seq0 ∧
    ∀ p q : index, position p < inputLength seq → position q < inputLength seq →
      position p < position q → inputRead seq (position p) ≤ inputRead seq (position q)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end LoopInvarianceQuicksortConcrete
