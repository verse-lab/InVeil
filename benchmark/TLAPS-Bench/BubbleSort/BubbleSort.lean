import VeilRefinement.Frontend
import VeilRefinement.TLA

/-! Translation of `BubbleSort/BubbleSortModel.tla` and
    `BubbleSortDefs.tla` (`IsSorted`, `Perms`, `**`, `IsPermOf`), with the
    theorem wrapper in `BubbleSort.tla`.

    The function domains are 1..N. The initial array is immutable since the
    source never changes A0, and the mutable A uses a sequence with 1-based
    reads and a simultaneous swap. -/

/-- `IsSortedTo(arr, n) == \A p, q \in 1..n : (p =< q) => (arr[p] =< arr[q])` -/
def isSortedTo (arr : Int → Int) (n : Int) : Prop :=
  ∀ p q, 1 ≤ p ∧ p ≤ n → 1 ≤ q ∧ q ≤ n → p ≤ q → arr p ≤ arr q

/-- `Perms == { f \in [1..N -> 1..N] : \A p \in 1..N : \E q \in 1..N : f[p] = f[q] }`
    (transcribed as written; the second conjunct holds with `q = p`). -/
def inPerms (n : Int) (f : Int → Int) : Prop :=
  (∀ p, 1 ≤ p ∧ p ≤ n → 1 ≤ f p ∧ f p ≤ n) ∧
  (∀ p, 1 ≤ p ∧ p ≤ n → ∃ q, 1 ≤ q ∧ q ≤ n ∧ f p = f q)

/-- `IsPermOf(arr, brr) == \E f \in Perms : arr = (brr ** f)` with
    `f ** g == [p \in 1..N |-> f[g[p]]]`; both sides are functions on `1..N`,
    so equality is pointwise on `1..N`. -/
def isPermOf (n : Int) (arr brr : Int → Int) : Prop :=
  ∃ f : Int → Int, inPerms n f ∧ ∀ p, 1 ≤ p ∧ p ≤ n → arr p = brr (f p)

veil module BubbleSortConcrete

open TLA

type arr
instantiate arrayOps : TSeq Int arr
enum pcT = {Lbl1, Lbl2, PcDone}

immutable individual bigN : Int

immutable individual arrA0 : arr
immutable function swapIndices : arr → Int → Int → arr
individual arrA : arr
individual i : Int
individual j : Int
individual pc : pcT

#gen_state
prove_on_instantiation { arr := List Int }

-- `ASSUME NAssumption == N \in Nat /\ N >= 1`
assumption [NAssumption] bigN ≥ 0 ∧ bigN ≥ 1
assumption [inputLength] TSeq.len arrA0 = bigN
assumption [swapLength] ∀ s : arr, ∀ i j : Int, TSeq.len (swapIndices s i j) = TSeq.len s
assumption [swapEntries] ∀ (s : arr) (i j k : Int), 1 ≤ i → i ≤ TSeq.len s →
  1 ≤ j → j ≤ TSeq.len s → 1 ≤ k → k ≤ TSeq.len s →
  TSeq.nth (swapIndices s i j) k =
    (if k = i then TSeq.nth s j else if k = j then TSeq.nth s i else TSeq.nth s k)

-- `Init == A \in [1..N -> Int] /\ A0 = A /\ i = 1 /\ j = 1 /\ pc = "Lbl_1"`
after_init {
  arrA := arrA0
  i := (1 : Int)
  j := (1 : Int)
  pc := Lbl1
}

action Lbl_1 {
  require pc = Lbl1
  if i < bigN then
    j := i + (1 : Int)
    pc := Lbl2
  else
    pc := PcDone
}

-- `A' = [A EXCEPT ![j-1] = A[j], ![j] = A[j-1]]`; the two indices differ, and
-- both values are read from the pre-state.
action Lbl_2 {
  require pc = Lbl2
  if j > (1 : Int) ∧ TSeq.nth arrA (j - (1 : Int)) > TSeq.nth arrA j then
    arrA := swapIndices arrA (j - (1 : Int)) j
    j := j - (1 : Int)
    pc := Lbl2
  else
    i := i + (1 : Int)
    pc := Lbl1
}

-- `pc = "Done" /\ UNCHANGED vars` is a stuttering step and is not modelled.

-- `Spec => [](pc = "Done" => IsSorted(A) /\ IsPermOf(A, A0))`,
-- `IsSorted(arr) == IsSortedTo(arr, N)`. The theorem is unnamed upstream;
-- the clause is named after its task file `BubbleSort_line202.tla`.
safety [line202] pc = PcDone →
  (∀ p q : Int, 1 ≤ p → p ≤ bigN → 1 ≤ q → q ≤ bigN → p ≤ q →
    TSeq.nth arrA p ≤ TSeq.nth arrA q) ∧
  (∀ k : Int, 1 ≤ k → k ≤ bigN →
    ∃ w : Int, 1 ≤ w ∧ w ≤ bigN ∧ TSeq.nth arrA k = TSeq.nth arrA0 w)

-- INVEIL_INVARIANTS
#gen_spec
-- INVEIL_CHECK
#register_module

end BubbleSortConcrete
