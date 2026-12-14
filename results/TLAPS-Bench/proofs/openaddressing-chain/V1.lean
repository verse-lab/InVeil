import results.«TLAPS-Bench».proofs.«openaddressing-chain».Original
import Mathlib.Util.TermReduce
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.MinMax
import Mathlib.Data.Set.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Order.Int.LeastGreatest
import VeilRefinement
import VeilChain
import ShrinkVCPremises

veil module OpenAddress_v1

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 1000000

-- Veil lowers `maxRecDepth` to 1024 and `maxHeartbeats` to 500000 inside a
-- module; this model has 18 program labels plus Done (19 pcT values),
-- and 19 actions because pick is split into complementary branches.
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

type writer
-- Finite function values: DOMAIN s = 1..TSeq.len s; TSeq.nth is function application.
-- Equality below compares the domain and every value on that domain.
type intSeq
instantiate fingerprints : TLA.TSeq Int intSeq
open TLA

/-! First-order sequence theory. These are data laws, not protocol invariants.
`bounded = false` selects all values strictly above `lo`; otherwise it also
requires a strict upper bound `hi`. Rank is a prefix count, not an index shift. -/
immutable function seqSelect : intSeq → Int → Int → Bool → intSeq
immutable function seqRank : intSeq → Int → Int → Bool → Int → Int

-- The PlusCal labels of process `p` together with those of procedure
-- `Evict`. `PcDone` is PlusCal's terminal label.
enum pcT = {PcPick, PcPut, PcWaitEv, PcEndWEv, PcChkSnc, PcCntns, PcOnSnc,
            PcInsrt, PcIsMth, PcCas, PcTryEv, PcWaitIns, PcEndEv, PcDone,
            PcStrIns, PcNestedIns, PcSet, PcFlush, PcRtrn}

immutable individual tblK : Int
immutable individual capL : Int
immutable individual minFp : Int
immutable individual maxFp : Int
immutable individual cardWriter : Int
immutable individual cardReader : Int
-- A bijection onto 0..cardWriter-1 fixes Cardinality(Writer).
immutable function writerIdx : writer → Int
immutable relation inFps : Int → Bool

-- Only positions 1..tblK belong to the TLA+ table domain.
function tableVal : Int → Int
relation tableEmpty : Int → Bool

individual external : intSeq
individual newexternal : intSeq
individual evict : Bool
individual waitCnt : Int
relation history : Int → Bool

function pcOf : writer → pcT

-- `stack`: every frame is pushed by `waitIns` with `pc |-> "endEv"`, and a
-- frame below the head is never read (each `rtrn` is reached through a
-- `waitIns` push), so the head frame plus a fullness bit is an exact encoding
-- of the sequence for this model.
relation stackFull : writer → Bool
function savedEi : writer → Int
function savedEj : writer → Int
function savedLo : writer → Int
relation savedLoEmpty : writer → Bool

function ei : writer → Int
function ej : writer → Int
function lo : writer → Int
relation loEmpty : writer → Bool

function fpOf : writer → Int
-- `index` can be `empty`: `onSnc` copies `expected`, which can be `empty`.
function idxOfW : writer → Int
relation idxEmpty : writer → Bool
relation resultOf : writer → Bool
function expectedOf : writer → Int
relation expectedEmpty : writer → Bool
-- ghost: an injective numbering of the writers outside {PcWaitEv, PcEndWEv}
-- into [0, cardWriter - waitCnt); it makes the waitCnt count first-order.
function slot : writer → Int

#gen_state
prove_on_instantiation { intSeq := List Int }

assumption [seq_length_nonneg] ∀ (s : intSeq), 0 ≤ TSeq.len s
assumption [seq_empty_length] TSeq.len (TSeq.empty : intSeq) = 0
assumption [seq_extensional] ∀ (s t : intSeq), TSeq.len s = TSeq.len t →
  (∀ i : Int, 1 ≤ i → i ≤ TSeq.len s → TSeq.nth s i = TSeq.nth t i) → s = t
assumption [seq_concat_length] ∀ (s t : intSeq), TSeq.len (TSeq.concat s t) = TSeq.len s + TSeq.len t
assumption [seq_concat_left] ∀ (s t : intSeq) (i : Int), 1 ≤ i → i ≤ TSeq.len s →
  TSeq.nth (TSeq.concat s t) i = TSeq.nth s i
assumption [seq_concat_right] ∀ (s t : intSeq) (i : Int), TSeq.len s < i → i ≤ TSeq.len s + TSeq.len t →
  TSeq.nth (TSeq.concat s t) i = TSeq.nth t (i - TSeq.len s)
assumption [seq_append_length] ∀ (s : intSeq) x, TSeq.len (TSeq.append s x) = TSeq.len s + 1
assumption [seq_append_before] ∀ (s : intSeq) x (i : Int), 1 ≤ i → i ≤ TSeq.len s →
  TSeq.nth (TSeq.append s x) i = TSeq.nth s i
assumption [seq_append_last] ∀ (s : intSeq) x, TSeq.nth (TSeq.append s x) (TSeq.len s + 1) = x

assumption [seq_rank_zero] ∀ s lo hi bounded, seqRank s lo hi bounded 0 = 0
assumption [seq_rank_step] ∀ s lo hi bounded (i : Int), 1 ≤ i → i ≤ TSeq.len s →
  seqRank s lo hi bounded i = seqRank s lo hi bounded (i - 1) +
    (if lo < TSeq.nth s i ∧ (bounded = false ∨ TSeq.nth s i < hi) then 1 else 0)
assumption [seq_select_length] ∀ s lo hi bounded,
  TSeq.len (seqSelect s lo hi bounded) = seqRank s lo hi bounded (TSeq.len s)
assumption [seq_select_entry] ∀ s lo hi bounded (i : Int), 1 ≤ i → i ≤ TSeq.len s →
  lo < TSeq.nth s i → (bounded = false ∨ TSeq.nth s i < hi) →
  TSeq.nth (seqSelect s lo hi bounded) (seqRank s lo hi bounded i) = TSeq.nth s i

theory ghost function largestElem (s : intSeq) : Int :=
  if TSeq.len s = 0 then 0 else TSeq.nth s (TSeq.len s)
theory ghost function subSeqSmaller (s1 s2 : intSeq) (elem : Int) : intSeq :=
  seqSelect s1 (largestElem s2) elem true
theory ghost function subSeqLarger (s1 s2 : intSeq) : intSeq :=
  if TSeq.len s2 = 0 then s1 else seqSelect s1 (largestElem s2) 0 false
theory ghost relation seqContains (s : intSeq) (x : Int) :=
  ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len s ∧ TSeq.nth s i = x

-- Unfold the sequence helpers used by Flush before SMT sees their implicit instances.
attribute [local nextSimp, local smtSimp] largestElem subSeqSmaller subSeqLarger

-- `ASSUME OAAssumption`
assumption [k_positive] tblK ≥ 1
assumption [l_nonneg] capL ≥ 0
assumption [two_l_le_k] 2 * capL ≤ tblK
-- The integer interval bounds imply finiteness of fps.
assumption [fps_positive] ∀ x, inFps x → x ≥ 1
assumption [fps_two_elements] ∃ x y, x ≠ y ∧ inFps x ∧ inFps y
assumption [min_fp_member] inFps minFp
assumption [min_fp_least] ∀ x, inFps x → minFp ≤ x
assumption [max_fp_member] inFps maxFp
assumption [max_fp_greatest] ∀ x, inFps x → x ≤ maxFp
-- Veil sorts are non-empty, so `Cardinality(Writer) >= 1`; this excludes only
-- `Writer = {}`, where every target holds trivially. `Reader` may be empty.
assumption [card_writer_positive] cardWriter ≥ 1
assumption [card_reader_nonneg] cardReader ≥ 0
-- `writerIdx` is a bijection from `writer` onto `0..cardWriter-1`, so
-- `cardWriter = Cardinality(Writer)` (and `Writer` is finite, `WriterFinite`).
assumption [writer_idx_range] ∀ w, 0 ≤ writerIdx w ∧ writerIdx w < cardWriter
assumption [writer_idx_injective] ∀ w v, writerIdx w = writerIdx v → w = v
assumption [writer_idx_onto] ∀ k : Int, 0 ≤ k → k < cardWriter → ∃ w, writerIdx w = k

-- `isMatch(fp, pos, tbl)`; `empty` matches neither `fp` nor `-fp`.
ghost relation isMatchAt (f : Int) (pos : Int) :=
  ¬ tableEmpty pos ∧ (tableVal pos = f ∨ tableVal pos = - f)

-- `containedInTable(f) == \E l \in 0..L : table[idx(abs(f), l)] = f`
ghost relation containedInTable (f : Int) :=
  ∃ l : Int, 0 ≤ l ∧ l ≤ capL ∧
    ¬ tableEmpty (idxOf tblK minFp maxFp (absI f) l) ∧
    tableVal (idxOf tblK minFp maxFp (absI f) l) = f

-- `contains(f, table, external, L)` of `OpenAddressingDefs.tla`.
ghost relation containsFp (f : Int) :=
  (∃ i : Int, 0 ≤ i ∧ i ≤ capL ∧ isMatchAt f (idxOf tblK minFp maxFp f i)) ∨
  seqContains external f ∨
  ((∃ w, ¬ loEmpty w ∧ lo w = f) ∧ f ≠ 0 ∧ evict)

after_init {
  tableVal S := (0 : Int)
  tableEmpty S := true
  external := TSeq.empty
  newexternal := TSeq.empty
  evict := false
  waitCnt := (0 : Int)
  history E := false
  pcOf WR := PcPick
  stackFull WR := false
  savedEi WR := (0 : Int)
  savedEj WR := (0 : Int)
  savedLo WR := (0 : Int)
  savedLoEmpty WR := false
  ei WR := (1 : Int)
  ej WR := (1 : Int)
  lo WR := (0 : Int)
  loEmpty WR := false
  fpOf WR := (0 : Int)
  idxOfW WR := (0 : Int)
  idxEmpty WR := false
  resultOf WR := false
  expectedOf WR := (-1 : Int)
  expectedEmpty WR := false
  slot WR := writerIdx WR
}

/-! ### Process `p` -/

-- Each PlusCal label becomes one action; the label's `IF` structure is
-- reproduced by `if`/`else` in the body. `pick` is the one exception: it is
-- split in two actions with complementary guards on `(fps \ history) = {}`,
-- a quantifier over integer fingerprints.

-- pick, branch `(fps \ history) = {}`
action PickDone (w : writer) {
  require pcOf w = PcPick
  require ∀ e, inFps e → history e
  pcOf w := PcDone
}

-- pick, branch `\E f \in (fps \ history) : fp' = [fp EXCEPT ![self] = f]`
action PickChoose (w : writer) {
  require pcOf w = PcPick
  require ∃ e, inFps e ∧ ¬ history e
  let e :| inFps e ∧ ¬ history e
  fpOf w := e
  pcOf w := PcPut
}

action Put (w : writer) {
  require pcOf w = PcPut
  idxOfW w := (0 : Int)
  idxEmpty w := false
  resultOf w := false
  expectedOf w := capL
  expectedEmpty w := false
  if evict then
    slot WR := if slot WR = cardWriter - waitCnt - 1 then slot w else slot WR
    waitCnt := (waitCnt + 1 : Int)
    pcOf w := PcWaitEv
  else
    pcOf w := PcChkSnc
}

action WaitEv (w : writer) {
  require pcOf w = PcWaitEv
  require ¬ evict
  pcOf w := PcEndWEv
}

action EndWEv (w : writer) {
  require pcOf w = PcEndWEv
  slot w := cardWriter - waitCnt
  waitCnt := (waitCnt - 1 : Int)
  pcOf w := PcPut
}

action ChkSnc (w : writer) {
  require pcOf w = PcChkSnc
  if TSeq.len external ≠ 0 then
    pcOf w := PcCntns
  else
    pcOf w := PcInsrt
}

-- Unspecified values (arbitrary). When `index = empty`,
-- `index < L`, `idx(fp, index)` (hence the cell `table[idx(fp, index)]`) and
-- `index + 1` are unspecified; `minimum(expected, index)` is unspecified when
-- either argument is `empty`, since `<` is then applied outside `Int`. Each
-- `any…` below is that arbitrary value; with both arguments in `Int` the
-- upstream value is used.
action Cntns (w : writer) {
  require pcOf w = PcCntns
  let anyBelow : Bool :| True
  let anyCellVal : Int :| True
  let anyCellEmpty : Bool :| True
  let anyMinVal : Int :| True
  let anyMinEmpty : Bool :| True
  let anyNextVal : Int :| True
  let anyNextEmpty : Bool :| True
  let pos := idxOf tblK minFp maxFp ((fpOf w)) (idxOfW w)
  -- `index < L`
  let below := if idxEmpty w then anyBelow else (if idxOfW w < capL then true else false)
  -- `table[idx(fp, index)]`
  let cellVal := if idxEmpty w then anyCellVal else tableVal pos
  let cellEmpty := if idxEmpty w then anyCellEmpty else tableEmpty pos
  -- `minimum(expected, index)`
  let minVal := if expectedEmpty w ∨ idxEmpty w then anyMinVal else minI (expectedOf w) (idxOfW w)
  let minEmpty := if expectedEmpty w ∨ idxEmpty w then anyMinEmpty else false
  -- `index + 1`
  let nextVal := if idxEmpty w then anyNextVal else idxOfW w + 1
  let nextEmpty := if idxEmpty w then anyNextEmpty else false
  if below then
    if ¬ cellEmpty ∧ (cellVal = (fpOf w) ∨ cellVal = - (fpOf w)) then
      pcOf w := PcPick
    else
      if cellEmpty then
        expectedOf w := minVal
        expectedEmpty w := minEmpty
        pcOf w := PcOnSnc
      else
        if cellVal < 0 then
          expectedOf w := minVal
          expectedEmpty w := minEmpty
          idxOfW w := nextVal
          idxEmpty w := nextEmpty
          pcOf w := PcCntns
        else
          idxOfW w := nextVal
          idxEmpty w := nextEmpty
          pcOf w := PcCntns
  else
    pcOf w := PcOnSnc
}

action OnSnc (w : writer) {
  require pcOf w = PcOnSnc
  if seqContains external (fpOf w) then
    pcOf w := PcPick
  else
    -- `index' = expected`, which may be `empty`
    idxOfW w := expectedOf w
    idxEmpty w := expectedEmpty w
    expectedOf w := (-1 : Int)
    expectedEmpty w := false
    pcOf w := PcInsrt
}

-- `index = empty` is handled as in `Cntns`.
action Insrt (w : writer) {
  require pcOf w = PcInsrt
  let anyBelow : Bool :| True
  let anyCellVal : Int :| True
  let anyCellEmpty : Bool :| True
  let pos := idxOf tblK minFp maxFp ((fpOf w)) (idxOfW w)
  let below := if idxEmpty w then anyBelow else (if idxOfW w < capL then true else false)
  let cellVal := if idxEmpty w then anyCellVal else tableVal pos
  let cellEmpty := if idxEmpty w then anyCellEmpty else tableEmpty pos
  if below then
    expectedOf w := cellVal
    expectedEmpty w := cellEmpty
    if cellEmpty ∨ (cellVal < 0 ∧ cellVal ≠ - (fpOf w)) then
      pcOf w := PcCas
    else
      pcOf w := PcIsMth
  else
    pcOf w := PcTryEv
}

-- `index = empty` is handled as in `Cntns`.
action IsMth (w : writer) {
  require pcOf w = PcIsMth
  let anyCellVal : Int :| True
  let anyCellEmpty : Bool :| True
  let anyNextVal : Int :| True
  let anyNextEmpty : Bool :| True
  let pos := idxOf tblK minFp maxFp ((fpOf w)) (idxOfW w)
  let cellVal := if idxEmpty w then anyCellVal else tableVal pos
  let cellEmpty := if idxEmpty w then anyCellEmpty else tableEmpty pos
  let nextVal := if idxEmpty w then anyNextVal else idxOfW w + 1
  let nextEmpty := if idxEmpty w then anyNextEmpty else false
  if ¬ cellEmpty ∧ (cellVal = (fpOf w) ∨ cellVal = - (fpOf w)) then
    pcOf w := PcPick
  else
    idxOfW w := nextVal
    idxEmpty w := nextEmpty
    pcOf w := PcInsrt
}

-- With `index = empty`, the position `idx(fp, index)` is an arbitrary
-- `anyPos`, read and written consistently: inside `1..K` it is that table
-- cell; outside, `table[anyPos]` is unspecified and the `EXCEPT` is a no-op.
-- With `index \in Int` the position is `idx(fp, index) \in 1..K`, as before.
action Cas (w : writer) {
  require pcOf w = PcCas
  let anyPos : Int :| True
  let anyCellVal : Int :| True
  let anyCellEmpty : Bool :| True
  let pos := if idxEmpty w then anyPos else idxOf tblK minFp maxFp ((fpOf w)) (idxOfW w)
  let inDom := (if ¬ idxEmpty w ∨ (1 ≤ anyPos ∧ anyPos ≤ tblK) then true else false)
  let cellVal := if inDom then tableVal pos else anyCellVal
  let cellEmpty := if inDom then tableEmpty pos else anyCellEmpty
  if (cellEmpty ∧ expectedEmpty w) ∨
     (¬ cellEmpty ∧ ¬ expectedEmpty w ∧ cellVal = expectedOf w) then
    if inDom then
      tableVal pos := (fpOf w)
      tableEmpty pos := false
    resultOf w := true
    history (fpOf w) := true
    pcOf w := PcPick
  else
    resultOf w := false
    pcOf w := PcInsrt
}

action TryEv (w : writer) {
  require pcOf w = PcTryEv
  if ¬ evict then
    evict := true
    pcOf w := PcWaitIns
  else
    pcOf w := PcPut
}

-- waitIns: the only `call Evict` site; it pushes the single stack frame.
action WaitIns (w : writer) {
  require pcOf w = PcWaitIns
  require waitCnt = cardWriter - 1 + cardReader
  savedEi w := ei w
  savedEj w := ej w
  savedLo w := lo w
  savedLoEmpty w := loEmpty w
  stackFull w := true
  ei w := (1 : Int)
  ej w := (1 : Int)
  lo w := (0 : Int)
  loEmpty w := false
  pcOf w := PcStrIns
}

action EndEv (w : writer) {
  require pcOf w = PcEndEv
  evict := false
  pcOf w := PcPut
}

/-! ### Procedure `Evict` -/

action StrIns (w : writer) {
  require pcOf w = PcStrIns
  let src := modK (ei w + 1) tblK
  if ei w ≤ tblK + capL then
    lo w := tableVal src
    loEmpty w := tableEmpty src
    pcOf w := PcNestedIns
  else
    ei w := (1 : Int)
    pcOf w := PcFlush
}

-- `compare(lo, mod(ei+1,K), table[mod(ej,K)], mod(ej,K)) <= -1`, inlined.
-- `compare` returns 0 whenever either argument is `empty`, because
-- `empty \notin fps`; the `¬ loEmpty` / `¬ tableEmpty` conjuncts carry that.
action NestedIns (w : writer) {
  require pcOf w = PcNestedIns
  let src := modK (ej w) tblK
  let dst := modK (ej w + 1) tblK
  let cur := modK (ei w + 1) tblK
  let wr1 := wrappedAt tblK minFp maxFp (lo w) cur
  let srcVal := tableVal src
  let wr2 := wrappedAt tblK minFp maxFp srcVal src
  if ¬ loEmpty w ∧ ¬ tableEmpty src ∧
     inFps (lo w) ∧ inFps srcVal ∧
     ((wr1 = wr2 ∧ cur > src ∧ lo w < srcVal) ∨
      (wr1 ≠ wr2 ∧ ((cur < src ∧ lo w < srcVal) ∨
                    (cur > src ∧ lo w > srcVal)))) then
    tableVal dst := srcVal
    tableEmpty dst := tableEmpty src
    if ej w = 0 then
      ej w := (ej w - 1 : Int)
      pcOf w := PcSet
    else
      ej w := (ej w - 1 : Int)
      pcOf w := PcNestedIns
  else
    pcOf w := PcSet
}

action SetCell (w : writer) {
  require pcOf w = PcSet
  let dst := modK (ej w + 1) tblK
  tableVal dst := lo w
  tableEmpty dst := loEmpty w
  ej w := (ei w + 1 : Int)
  ei w := (ei w + 1 : Int)
  pcOf w := PcStrIns
}

action Flush (w : writer) {
  require pcOf w = PcFlush
  let pos := modK (ei w) tblK
  let v := tableVal pos
  let wr := wrappedAt tblK minFp maxFp v (ei w)
  if ei w ≤ tblK + capL then
    lo w := v
    loEmpty w := tableEmpty pos
    if ¬ tableEmpty pos ∧ v > largestElem newexternal ∧
       ((ei w ≤ tblK ∧ ¬ wr) ∨ (ei w > tblK ∧ wr)) then
      newexternal := TSeq.append (TSeq.concat newexternal (subSeqSmaller external newexternal v)) v
      tableVal pos := v * (-1 : Int)
      ei w := (ei w + 1 : Int)
      pcOf w := PcFlush
    else
      ei w := (ei w + 1 : Int)
      pcOf w := PcFlush
  else
    external := TSeq.concat newexternal (subSeqLarger external newexternal)
    newexternal := TSeq.empty
    pcOf w := PcRtrn
}

-- On an empty stack `Head(<<>>)` and `Tail(<<>>)` are unspecified, so the new
-- `pc`, `ei`, `ej`, `lo` and stack are arbitrary.
-- An empty stack is one TLA+ value, `<<>>`, so whenever `stackFull` is false
-- the saved frame holds the canonical values `after_init` gives it.
action Rtrn (w : writer) {
  require pcOf w = PcRtrn
  if stackFull w then
    ei w := savedEi w
    ej w := savedEj w
    lo w := savedLo w
    loEmpty w := savedLoEmpty w
    stackFull w := false
    savedEi w := (0 : Int)
    savedEj w := (0 : Int)
    savedLo w := (0 : Int)
    savedLoEmpty w := false
    pcOf w := PcEndEv
  else
    let anyPc : pcT :| True
    let anyEi : Int :| True
    let anyEj : Int :| True
    let anyLo : Int :| True
    let anyLoEmpty : Bool :| True
    let anyFull : Bool :| True
    let anySavedEi : Int :| True
    let anySavedEj : Int :| True
    let anySavedLo : Int :| True
    let anySavedLoEmpty : Bool :| True
    ei w := anyEi
    ej w := anyEj
    lo w := anyLo
    loEmpty w := anyLoEmpty
    stackFull w := anyFull
    savedEi w := if anyFull then anySavedEi else (0 : Int)
    savedEj w := if anyFull then anySavedEj else (0 : Int)
    savedLo w := if anyFull then anySavedLo else (0 : Int)
    savedLoEmpty w := if anyFull then anySavedLoEmpty else false
    pcOf w := anyPc
}

/-! ### Safety properties of `OpenAddressingDefs.tla` -/

-- `CompleteAsSafety == \A self \in ProcSet : pc[self] = "Done" => history = fps`
safety [CompleteAsSafety]
  pcOf WR = PcDone → ∀ e, history e ↔ inFps e

-- `Consistent`
safety [Consistent]
  ¬ evict →
    ∀ e, history e →
      ((containedInTable e → ¬ seqContains external e) ∧
       (containedInTable (- e) → seqContains external e) ∧
       (¬ containedInTable e → seqContains external e))

-- `Contains`
safety [Contains]
  (∀ e, history e → containsFp e) ∧
  (∀ e, (inFps e ∧ ¬ history e) → ¬ containsFp e)

-- `Duplicates`
-- The source quantifies directly over the integer table domain.
safety [Duplicates]
  ¬ evict →
    ∀ s t : Int,
      (1 ≤ s ∧ s < t ∧ t ≤ tblK ∧ ¬ tableEmpty s ∧ ¬ tableEmpty t) →
        absI (tableVal s) ≠ absI (tableVal t)

-- `Sorted == isSorted(external) /\ isSorted(newexternal)`; the `e # empty`
-- filter of `isSorted` is vacuous here because neither sequence can hold
-- `empty`.
safety [Sorted]
  (∀ i : Int, 1 ≤ i → i < TSeq.len external → TSeq.nth external i < TSeq.nth external (i + 1)) ∧
  (∀ i : Int, 1 ≤ i → i < TSeq.len newexternal → TSeq.nth newexternal i < TSeq.nth newexternal (i + 1))

-- lemma module SeqSel
section
theorem seqsel_int_ind (P : Int → Prop) (m : Int) (h0 : P m)
    (hs : ∀ n, m ≤ n → P n → P (n+1)) : ∀ n, m ≤ n → P n := by
  intro n hn
  have key : ∀ k : Nat, P (m + (k:Int)) := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have := hs (m + k) (by omega) ih
      rw [show m + ((k+1 : Nat) : Int) = m + k + 1 by omega]
      exact this
  have := key (n - m).toNat
  rwa [show m + ((n-m).toNat : Int) = n by omega] at this

theorem seqsel_rank_mono {σ : Type} [TLA.TSeq Int σ]
    (rank : σ → Int → Int → Bool → Int → Int)
    (h_rank_step : ∀ s lo hi b (i : Int), 1 ≤ i → i ≤ TLA.TSeq.len s →
      rank s lo hi b i = rank s lo hi b (i - 1) +
        (if lo < TLA.TSeq.nth s i ∧ (b = false ∨ TLA.TSeq.nth s i < hi) then 1 else 0))
    (s : σ) (lo hi : Int) (b : Bool) (i : Int) (hi0 : 0 ≤ i) :
    ∀ j : Int, i ≤ j → j ≤ TLA.TSeq.len s → rank s lo hi b i ≤ rank s lo hi b j := by
  intro j hij
  refine seqsel_int_ind (fun j => j ≤ TLA.TSeq.len s → rank s lo hi b i ≤ rank s lo hi b j) i ?_ ?_ j hij
  · intro _; exact le_refl _
  · intro n hn ih hle
    have hs := h_rank_step s lo hi b (n+1) (by omega) hle
    have h2 := ih (by omega)
    rw [show n + 1 - 1 = n by omega] at hs
    rw [hs]
    split <;> omega

theorem seqsel_exists {σ : Type} [TLA.TSeq Int σ]
    (rank : σ → Int → Int → Bool → Int → Int)
    (h_rank_zero : ∀ s lo hi b, rank s lo hi b 0 = 0)
    (h_rank_step : ∀ s lo hi b (i : Int), 1 ≤ i → i ≤ TLA.TSeq.len s →
      rank s lo hi b i = rank s lo hi b (i - 1) +
        (if lo < TLA.TSeq.nth s i ∧ (b = false ∨ TLA.TSeq.nth s i < hi) then 1 else 0))
    (s : σ) (lo hi : Int) (b : Bool) :
    ∀ n : Int, 0 ≤ n → n ≤ TLA.TSeq.len s → ∀ j : Int, 1 ≤ j → j ≤ rank s lo hi b n →
      ∃ i : Int, 1 ≤ i ∧ i ≤ n ∧ (lo < TLA.TSeq.nth s i ∧ (b = false ∨ TLA.TSeq.nth s i < hi)) ∧
        rank s lo hi b i = j := by
  intro n hn
  refine seqsel_int_ind (fun n => n ≤ TLA.TSeq.len s → ∀ j : Int, 1 ≤ j → j ≤ rank s lo hi b n →
      ∃ i : Int, 1 ≤ i ∧ i ≤ n ∧ (lo < TLA.TSeq.nth s i ∧ (b = false ∨ TLA.TSeq.nth s i < hi)) ∧
        rank s lo hi b i = j) 0 ?_ ?_ n hn
  · intro _ j hj hjr; rw [h_rank_zero] at hjr; omega
  · intro n hn ih hle j hj hjr
    have hs := h_rank_step s lo hi b (n+1) (by omega) hle
    rw [show n + 1 - 1 = n by omega] at hs
    by_cases hsel : lo < TLA.TSeq.nth s (n+1) ∧ (b = false ∨ TLA.TSeq.nth s (n+1) < hi)
    · rw [if_pos hsel] at hs
      by_cases hj' : j ≤ rank s lo hi b n
      · obtain ⟨i, h1, h2, h3, h4⟩ := ih (by omega) j hj hj'
        exact ⟨i, h1, by omega, h3, h4⟩
      · exact ⟨n+1, by omega, le_refl _, hsel, by omega⟩
    · rw [if_neg hsel] at hs
      obtain ⟨i, h1, h2, h3, h4⟩ := ih (by omega) j hj (by omega)
      exact ⟨i, h1, by omega, h3, h4⟩

theorem seqsel_mem_iff {σ : Type} [TLA.TSeq Int σ]
    (sel : σ → Int → Int → Bool → σ) (rank : σ → Int → Int → Bool → Int → Int)
    (h_len_nonneg : ∀ s : σ, 0 ≤ TLA.TSeq.len s)
    (h_rank_zero : ∀ s lo hi b, rank s lo hi b 0 = 0)
    (h_rank_step : ∀ s lo hi b (i : Int), 1 ≤ i → i ≤ TLA.TSeq.len s →
      rank s lo hi b i = rank s lo hi b (i - 1) +
        (if lo < TLA.TSeq.nth s i ∧ (b = false ∨ TLA.TSeq.nth s i < hi) then 1 else 0))
    (h_sel_len : ∀ s lo hi b, TLA.TSeq.len (sel s lo hi b) = rank s lo hi b (TLA.TSeq.len s))
    (h_sel_entry : ∀ s lo hi b (i : Int), 1 ≤ i → i ≤ TLA.TSeq.len s →
      lo < TLA.TSeq.nth s i → (b = false ∨ TLA.TSeq.nth s i < hi) →
      TLA.TSeq.nth (sel s lo hi b) (rank s lo hi b i) = TLA.TSeq.nth s i)
    (s : σ) (lo hi : Int) (b : Bool) (x : Int) :
    (∃ j : Int, 1 ≤ j ∧ j ≤ TLA.TSeq.len (sel s lo hi b) ∧ TLA.TSeq.nth (sel s lo hi b) j = x) ↔
    ((∃ i : Int, 1 ≤ i ∧ i ≤ TLA.TSeq.len s ∧ TLA.TSeq.nth s i = x) ∧ lo < x ∧ (b = false ∨ x < hi)) := by
  constructor
  · rintro ⟨j, hj1, hj2, hjx⟩
    rw [h_sel_len] at hj2
    obtain ⟨i, h1, h2, ⟨h3, h4⟩, h5⟩ :=
      seqsel_exists rank h_rank_zero h_rank_step s lo hi b (TLA.TSeq.len s) (h_len_nonneg s) (le_refl _) j hj1 hj2
    have he := h_sel_entry s lo hi b i h1 h2 h3 h4
    rw [h5, hjx] at he
    subst he
    exact ⟨⟨i, h1, h2, rfl⟩, h3, h4⟩
  · rintro ⟨⟨i, h1, h2, h3⟩, h4, h5⟩
    subst h3
    have hs := h_rank_step s lo hi b i h1 h2
    have hm0 := seqsel_rank_mono rank h_rank_step s lo hi b 0 (le_refl _) (i - 1) (by omega) (by omega)
    rw [h_rank_zero] at hm0
    have hmi := seqsel_rank_mono rank h_rank_step s lo hi b i (by omega) (TLA.TSeq.len s) h2 (le_refl _)
    have hsel : lo < TLA.TSeq.nth s i ∧ (b = false ∨ TLA.TSeq.nth s i < hi) := ⟨h4, h5⟩
    rw [if_pos hsel] at hs
    refine ⟨rank s lo hi b i, by omega, ?_, h_sel_entry s lo hi b i h1 h2 h4 h5⟩
    rw [h_sel_len]; exact hmi

theorem seqsel_sorted_lt {σ : Type} [TLA.TSeq Int σ] (s : σ)
    (hs : ∀ i : Int, 1 ≤ i → i < TLA.TSeq.len s → TLA.TSeq.nth s i < TLA.TSeq.nth s (i + 1))
    (i : Int) (hi : 1 ≤ i) :
    ∀ k : Int, i < k → k ≤ TLA.TSeq.len s → TLA.TSeq.nth s i < TLA.TSeq.nth s k := by
  intro k hik
  have hik' : i + 1 ≤ k := hik
  refine seqsel_int_ind (fun k => k ≤ TLA.TSeq.len s → TLA.TSeq.nth s i < TLA.TSeq.nth s k) (i+1) ?_ ?_ k hik'
  · intro h; exact hs i hi (by omega)
  · intro n hn ih hle
    have h1 := ih (by omega)
    have h2 := hs n (by omega) (by omega)
    omega

theorem seqsel_sorted {σ : Type} [TLA.TSeq Int σ]
    (sel : σ → Int → Int → Bool → σ) (rank : σ → Int → Int → Bool → Int → Int)
    (h_len_nonneg : ∀ s : σ, 0 ≤ TLA.TSeq.len s)
    (h_rank_zero : ∀ s lo hi b, rank s lo hi b 0 = 0)
    (h_rank_step : ∀ s lo hi b (i : Int), 1 ≤ i → i ≤ TLA.TSeq.len s →
      rank s lo hi b i = rank s lo hi b (i - 1) +
        (if lo < TLA.TSeq.nth s i ∧ (b = false ∨ TLA.TSeq.nth s i < hi) then 1 else 0))
    (h_sel_len : ∀ s lo hi b, TLA.TSeq.len (sel s lo hi b) = rank s lo hi b (TLA.TSeq.len s))
    (h_sel_entry : ∀ s lo hi b (i : Int), 1 ≤ i → i ≤ TLA.TSeq.len s →
      lo < TLA.TSeq.nth s i → (b = false ∨ TLA.TSeq.nth s i < hi) →
      TLA.TSeq.nth (sel s lo hi b) (rank s lo hi b i) = TLA.TSeq.nth s i)
    (s : σ) (lo hi : Int) (b : Bool)
    (hs : ∀ i : Int, 1 ≤ i → i < TLA.TSeq.len s → TLA.TSeq.nth s i < TLA.TSeq.nth s (i + 1)) :
    ∀ j : Int, 1 ≤ j → j < TLA.TSeq.len (sel s lo hi b) →
      TLA.TSeq.nth (sel s lo hi b) j < TLA.TSeq.nth (sel s lo hi b) (j + 1) := by
  intro j hj1 hj2
  rw [h_sel_len] at hj2
  obtain ⟨i1, a1, a2, ⟨a3, a4⟩, a5⟩ :=
    seqsel_exists rank h_rank_zero h_rank_step s lo hi b (TLA.TSeq.len s) (h_len_nonneg s) (le_refl _) j hj1 (by omega)
  obtain ⟨i2, c1, c2, ⟨c3, c4⟩, c5⟩ :=
    seqsel_exists rank h_rank_zero h_rank_step s lo hi b (TLA.TSeq.len s) (h_len_nonneg s) (le_refl _) (j+1) (by omega) (by omega)
  have hlt : i1 < i2 := by
    by_contra hge
    have := seqsel_rank_mono rank h_rank_step s lo hi b i2 (by omega) i1 (by omega) (by omega)
    omega
  have e1 := h_sel_entry s lo hi b i1 a1 a2 a3 a4
  have e2 := h_sel_entry s lo hi b i2 c1 c2 c3 c4
  rw [a5] at e1
  rw [c5] at e2
  rw [e1, e2]
  exact seqsel_sorted_lt s hs i1 a1 i2 hlt c2
end

-- lemma module SeqBasic
section
theorem seqbasic_concat_mem {σ : Type} [TLA.TSeq Int σ]
    (h_nn : ∀ s : σ, 0 ≤ TLA.TSeq.len s)
    (h_len : ∀ s t : σ, TLA.TSeq.len (TLA.TSeq.concat s t) = TLA.TSeq.len s + TLA.TSeq.len t)
    (h_left : ∀ (s t : σ) (i : Int), 1 ≤ i → i ≤ TLA.TSeq.len s →
      TLA.TSeq.nth (TLA.TSeq.concat s t) i = TLA.TSeq.nth s i)
    (h_right : ∀ (s t : σ) (i : Int), TLA.TSeq.len s < i → i ≤ TLA.TSeq.len s + TLA.TSeq.len t →
      TLA.TSeq.nth (TLA.TSeq.concat s t) i = TLA.TSeq.nth t (i - TLA.TSeq.len s))
    (s t : σ) (x : Int) :
    (∃ i : Int, 1 ≤ i ∧ i ≤ TLA.TSeq.len (TLA.TSeq.concat s t) ∧ TLA.TSeq.nth (TLA.TSeq.concat s t) i = x) ↔
    ((∃ i : Int, 1 ≤ i ∧ i ≤ TLA.TSeq.len s ∧ TLA.TSeq.nth s i = x) ∨
     (∃ i : Int, 1 ≤ i ∧ i ≤ TLA.TSeq.len t ∧ TLA.TSeq.nth t i = x)) := by
  have hs := h_nn s
  have ht := h_nn t
  have hl := h_len s t
  constructor
  · rintro ⟨i, h1, h2, h3⟩
    rw [h_len] at h2
    by_cases h : i ≤ TLA.TSeq.len s
    · left
      refine ⟨i, h1, h, ?_⟩
      rw [← h3, h_left _ _ _ h1 h]
    · right
      refine ⟨i - TLA.TSeq.len s, by omega, by omega, ?_⟩
      rw [← h3, h_right _ _ _ (by omega) h2]
  · rintro (⟨i, h1, h2, h3⟩ | ⟨i, h1, h2, h3⟩)
    · refine ⟨i, h1, by omega, ?_⟩
      rw [h_left _ _ _ h1 h2]; exact h3
    · refine ⟨TLA.TSeq.len s + i, by omega, by omega, ?_⟩
      rw [h_right _ _ _ (by omega) (by omega)]
      rw [show TLA.TSeq.len s + i - TLA.TSeq.len s = i by omega]
      exact h3

theorem seqbasic_append_mem {σ : Type} [TLA.TSeq Int σ]
    (h_nn : ∀ s : σ, 0 ≤ TLA.TSeq.len s)
    (h_len : ∀ (s : σ) (y : Int), TLA.TSeq.len (TLA.TSeq.append s y) = TLA.TSeq.len s + 1)
    (h_before : ∀ (s : σ) (y : Int) (i : Int), 1 ≤ i → i ≤ TLA.TSeq.len s →
      TLA.TSeq.nth (TLA.TSeq.append s y) i = TLA.TSeq.nth s i)
    (h_last : ∀ (s : σ) (y : Int), TLA.TSeq.nth (TLA.TSeq.append s y) (TLA.TSeq.len s + 1) = y)
    (s : σ) (y x : Int) :
    (∃ i : Int, 1 ≤ i ∧ i ≤ TLA.TSeq.len (TLA.TSeq.append s y) ∧ TLA.TSeq.nth (TLA.TSeq.append s y) i = x) ↔
    ((∃ i : Int, 1 ≤ i ∧ i ≤ TLA.TSeq.len s ∧ TLA.TSeq.nth s i = x) ∨ x = y) := by
  have hs := h_nn s
  have hl := h_len s y
  constructor
  · rintro ⟨i, h1, h2, h3⟩
    rw [h_len] at h2
    by_cases h : i ≤ TLA.TSeq.len s
    · left
      refine ⟨i, h1, h, ?_⟩
      rw [← h3, h_before _ _ _ h1 h]
    · right
      have : i = TLA.TSeq.len s + 1 := by omega
      subst this
      exact h3.symm.trans (h_last s y)
  · rintro (⟨i, h1, h2, h3⟩ | h)
    · refine ⟨i, h1, by omega, ?_⟩
      rw [h_before _ _ _ h1 h2]; exact h3
    · exact ⟨TLA.TSeq.len s + 1, by omega, by omega, (h_last s y).trans h.symm⟩

theorem seqbasic_sorted_concat {σ : Type} [TLA.TSeq Int σ]
    (h_nn : ∀ s : σ, 0 ≤ TLA.TSeq.len s)
    (h_len : ∀ s t : σ, TLA.TSeq.len (TLA.TSeq.concat s t) = TLA.TSeq.len s + TLA.TSeq.len t)
    (h_left : ∀ (s t : σ) (i : Int), 1 ≤ i → i ≤ TLA.TSeq.len s →
      TLA.TSeq.nth (TLA.TSeq.concat s t) i = TLA.TSeq.nth s i)
    (h_right : ∀ (s t : σ) (i : Int), TLA.TSeq.len s < i → i ≤ TLA.TSeq.len s + TLA.TSeq.len t →
      TLA.TSeq.nth (TLA.TSeq.concat s t) i = TLA.TSeq.nth t (i - TLA.TSeq.len s))
    (s t : σ)
    (hs : ∀ i : Int, 1 ≤ i → i < TLA.TSeq.len s → TLA.TSeq.nth s i < TLA.TSeq.nth s (i + 1))
    (ht : ∀ i : Int, 1 ≤ i → i < TLA.TSeq.len t → TLA.TSeq.nth t i < TLA.TSeq.nth t (i + 1))
    (hst : ∀ i k : Int, 1 ≤ i → i ≤ TLA.TSeq.len s → 1 ≤ k → k ≤ TLA.TSeq.len t →
      TLA.TSeq.nth s i < TLA.TSeq.nth t k) :
    ∀ i : Int, 1 ≤ i → i < TLA.TSeq.len (TLA.TSeq.concat s t) →
      TLA.TSeq.nth (TLA.TSeq.concat s t) i < TLA.TSeq.nth (TLA.TSeq.concat s t) (i + 1) := by
  have hns := h_nn s
  have hnt := h_nn t
  intro i h1 h2
  rw [h_len] at h2
  by_cases ha : i + 1 ≤ TLA.TSeq.len s
  · rw [h_left s t i h1 (by omega), h_left s t (i+1) (by omega) ha]
    exact hs i h1 (by omega)
  · by_cases hb : i = TLA.TSeq.len s
    · subst hb
      rw [h_left s t _ h1 (le_refl _), h_right s t (TLA.TSeq.len s + 1) (by omega) (by omega)]
      rw [show TLA.TSeq.len s + 1 - TLA.TSeq.len s = 1 by omega]
      exact hst _ 1 h1 (le_refl _) (le_refl _) (by omega)
    · rw [h_right s t i (by omega) (by omega), h_right s t (i+1) (by omega) (by omega)]
      rw [show i + 1 - TLA.TSeq.len s = (i - TLA.TSeq.len s) + 1 by omega]
      exact ht _ (by omega) (by omega)

theorem seqbasic_sorted_append {σ : Type} [TLA.TSeq Int σ]
    (h_nn : ∀ s : σ, 0 ≤ TLA.TSeq.len s)
    (h_len : ∀ (s : σ) (y : Int), TLA.TSeq.len (TLA.TSeq.append s y) = TLA.TSeq.len s + 1)
    (h_before : ∀ (s : σ) (y : Int) (i : Int), 1 ≤ i → i ≤ TLA.TSeq.len s →
      TLA.TSeq.nth (TLA.TSeq.append s y) i = TLA.TSeq.nth s i)
    (h_last : ∀ (s : σ) (y : Int), TLA.TSeq.nth (TLA.TSeq.append s y) (TLA.TSeq.len s + 1) = y)
    (s : σ) (y : Int)
    (hs : ∀ i : Int, 1 ≤ i → i < TLA.TSeq.len s → TLA.TSeq.nth s i < TLA.TSeq.nth s (i + 1))
    (hy : ∀ i : Int, 1 ≤ i → i ≤ TLA.TSeq.len s → TLA.TSeq.nth s i < y) :
    ∀ i : Int, 1 ≤ i → i < TLA.TSeq.len (TLA.TSeq.append s y) →
      TLA.TSeq.nth (TLA.TSeq.append s y) i < TLA.TSeq.nth (TLA.TSeq.append s y) (i + 1) := by
  have hns := h_nn s
  intro i h1 h2
  rw [h_len] at h2
  by_cases ha : i + 1 ≤ TLA.TSeq.len s
  · rw [h_before s y i h1 (by omega), h_before s y (i+1) (by omega) ha]
    exact hs i h1 (by omega)
  · have hb : i = TLA.TSeq.len s := by omega
    subst hb
    rw [h_before s y _ h1 (le_refl _), h_last]
    exact hy _ h1 (le_refl _)

theorem seqbasic_sorted_le_last {σ : Type} [TLA.TSeq Int σ] (s : σ)
    (hs : ∀ i : Int, 1 ≤ i → i < TLA.TSeq.len s → TLA.TSeq.nth s i < TLA.TSeq.nth s (i + 1))
    (i : Int) (h1 : 1 ≤ i) (h2 : i ≤ TLA.TSeq.len s) :
    TLA.TSeq.nth s i ≤ TLA.TSeq.nth s (TLA.TSeq.len s) := by
  by_cases h : i = TLA.TSeq.len s
  · subst h; exact le_refl _
  · have := seqsel_sorted_lt s hs i h1 (TLA.TSeq.len s) (by omega) (le_refl _)
    omega
end

-- lemma module SeqList
section
theorem seqlist_concat_mem (s t : List Int) (x : Int) :
    (∃ i : Int, 1 ≤ i ∧ i ≤ ((s ++ t).length : Int) ∧ TLA.listNth (s ++ t) i = x) ↔
    ((∃ i : Int, 1 ≤ i ∧ i ≤ (s.length : Int) ∧ TLA.listNth s i = x) ∨
     (∃ i : Int, 1 ≤ i ∧ i ≤ (t.length : Int) ∧ TLA.listNth t i = x)) :=
  seqbasic_concat_mem (σ := List Int) TLA.LawfulTSeq.len_nonneg TLA.LawfulTSeq.len_concat
    TLA.LawfulTSeq.nth_concat_left TLA.LawfulTSeq.nth_concat_right s t x

theorem seqlist_append_mem (s : List Int) (y x : Int) :
    (∃ i : Int, 1 ≤ i ∧ i ≤ ((s ++ [y]).length : Int) ∧ TLA.listNth (s ++ [y]) i = x) ↔
    ((∃ i : Int, 1 ≤ i ∧ i ≤ (s.length : Int) ∧ TLA.listNth s i = x) ∨ x = y) :=
  seqbasic_append_mem (σ := List Int) TLA.LawfulTSeq.len_nonneg TLA.LawfulTSeq.len_append
    TLA.LawfulTSeq.nth_append_lt TLA.LawfulTSeq.nth_append_last s y x

theorem seqlist_sorted_concat (s t : List Int)
    (hs : ∀ i : Int, 1 ≤ i → i < (s.length : Int) → TLA.listNth s i < TLA.listNth s (i + 1))
    (ht : ∀ i : Int, 1 ≤ i → i < (t.length : Int) → TLA.listNth t i < TLA.listNth t (i + 1))
    (hst : ∀ i k : Int, 1 ≤ i → i ≤ (s.length : Int) → 1 ≤ k → k ≤ (t.length : Int) →
      TLA.listNth s i < TLA.listNth t k) :
    ∀ i : Int, 1 ≤ i → i < ((s ++ t).length : Int) →
      TLA.listNth (s ++ t) i < TLA.listNth (s ++ t) (i + 1) :=
  seqbasic_sorted_concat (σ := List Int) TLA.LawfulTSeq.len_nonneg TLA.LawfulTSeq.len_concat
    TLA.LawfulTSeq.nth_concat_left TLA.LawfulTSeq.nth_concat_right s t hs ht hst

theorem seqlist_sorted_append (s : List Int) (y : Int)
    (hs : ∀ i : Int, 1 ≤ i → i < (s.length : Int) → TLA.listNth s i < TLA.listNth s (i + 1))
    (hy : ∀ i : Int, 1 ≤ i → i ≤ (s.length : Int) → TLA.listNth s i < y) :
    ∀ i : Int, 1 ≤ i → i < ((s ++ [y]).length : Int) →
      TLA.listNth (s ++ [y]) i < TLA.listNth (s ++ [y]) (i + 1) :=
  seqbasic_sorted_append (σ := List Int) TLA.LawfulTSeq.len_nonneg TLA.LawfulTSeq.len_append
    TLA.LawfulTSeq.nth_append_lt TLA.LawfulTSeq.nth_append_last s y hs hy

theorem seqlist_sorted_le_last (s : List Int)
    (hs : ∀ i : Int, 1 ≤ i → i < (s.length : Int) → TLA.listNth s i < TLA.listNth s (i + 1))
    (i : Int) (h1 : 1 ≤ i) (h2 : i ≤ (s.length : Int)) :
    TLA.listNth s i ≤ TLA.listNth s (s.length : Int) :=
  seqbasic_sorted_le_last (σ := List Int) s hs i h1 h2

theorem seqlist_sel_mem_true
    (sel : List Int → Int → Int → Bool → List Int) (rank : List Int → Int → Int → Bool → Int → Int)
    (hz : ∀ (s : List Int) (lo hi : Int), rank s lo hi false 0 = 0 ∧ rank s lo hi true 0 = 0)
    (hstep : ∀ (s : List Int) (lo hi : Int),
      (∀ i : Int, 1 ≤ i → i ≤ (s.length : Int) →
        rank s lo hi false i = rank s lo hi false (i - 1) + if lo < TLA.listNth s i then 1 else 0) ∧
      (∀ i : Int, 1 ≤ i → i ≤ (s.length : Int) →
        rank s lo hi true i = rank s lo hi true (i - 1) +
          if lo < TLA.listNth s i ∧ TLA.listNth s i < hi then 1 else 0))
    (hlen : ∀ (s : List Int) (lo hi : Int),
      ((sel s lo hi false).length : Int) = rank s lo hi false (s.length : Int) ∧
      ((sel s lo hi true).length : Int) = rank s lo hi true (s.length : Int))
    (hentry : ∀ (s : List Int) (lo hi : Int),
      (∀ i : Int, 1 ≤ i → i ≤ (s.length : Int) → lo < TLA.listNth s i →
        TLA.listNth (sel s lo hi false) (rank s lo hi false i) = TLA.listNth s i) ∧
      (∀ i : Int, 1 ≤ i → i ≤ (s.length : Int) → lo < TLA.listNth s i → TLA.listNth s i < hi →
        TLA.listNth (sel s lo hi true) (rank s lo hi true i) = TLA.listNth s i))
    (s : List Int) (lo hi x : Int) :
    (∃ j : Int, 1 ≤ j ∧ j ≤ ((sel s lo hi true).length : Int) ∧ TLA.listNth (sel s lo hi true) j = x) ↔
    ((∃ i : Int, 1 ≤ i ∧ i ≤ (s.length : Int) ∧ TLA.listNth s i = x) ∧ lo < x ∧ x < hi) := by
  have := seqsel_mem_iff (σ := List Int) sel rank TLA.LawfulTSeq.len_nonneg
    (fun s lo hi b => by cases b; exacts [(hz s lo hi).1, (hz s lo hi).2])
    (fun s lo hi b i h1 h2 => by
      cases b
      · have := (hstep s lo hi).1 i h1 h2; simpa using this
      · have := (hstep s lo hi).2 i h1 h2; simpa using this)
    (fun s lo hi b => by cases b; exacts [(hlen s lo hi).1, (hlen s lo hi).2])
    (fun s lo hi b i h1 h2 h3 h4 => by
      cases b
      · exact (hentry s lo hi).1 i h1 h2 h3
      · exact (hentry s lo hi).2 i h1 h2 h3 (h4.resolve_left (by simp)))
    s lo hi true x
  simpa using this

theorem seqlist_sel_mem_false
    (sel : List Int → Int → Int → Bool → List Int) (rank : List Int → Int → Int → Bool → Int → Int)
    (hz : ∀ (s : List Int) (lo hi : Int), rank s lo hi false 0 = 0 ∧ rank s lo hi true 0 = 0)
    (hstep : ∀ (s : List Int) (lo hi : Int),
      (∀ i : Int, 1 ≤ i → i ≤ (s.length : Int) →
        rank s lo hi false i = rank s lo hi false (i - 1) + if lo < TLA.listNth s i then 1 else 0) ∧
      (∀ i : Int, 1 ≤ i → i ≤ (s.length : Int) →
        rank s lo hi true i = rank s lo hi true (i - 1) +
          if lo < TLA.listNth s i ∧ TLA.listNth s i < hi then 1 else 0))
    (hlen : ∀ (s : List Int) (lo hi : Int),
      ((sel s lo hi false).length : Int) = rank s lo hi false (s.length : Int) ∧
      ((sel s lo hi true).length : Int) = rank s lo hi true (s.length : Int))
    (hentry : ∀ (s : List Int) (lo hi : Int),
      (∀ i : Int, 1 ≤ i → i ≤ (s.length : Int) → lo < TLA.listNth s i →
        TLA.listNth (sel s lo hi false) (rank s lo hi false i) = TLA.listNth s i) ∧
      (∀ i : Int, 1 ≤ i → i ≤ (s.length : Int) → lo < TLA.listNth s i → TLA.listNth s i < hi →
        TLA.listNth (sel s lo hi true) (rank s lo hi true i) = TLA.listNth s i))
    (s : List Int) (lo hi x : Int) :
    (∃ j : Int, 1 ≤ j ∧ j ≤ ((sel s lo hi false).length : Int) ∧ TLA.listNth (sel s lo hi false) j = x) ↔
    ((∃ i : Int, 1 ≤ i ∧ i ≤ (s.length : Int) ∧ TLA.listNth s i = x) ∧ lo < x) := by
  have := seqsel_mem_iff (σ := List Int) sel rank TLA.LawfulTSeq.len_nonneg
    (fun s lo hi b => by cases b; exacts [(hz s lo hi).1, (hz s lo hi).2])
    (fun s lo hi b i h1 h2 => by
      cases b
      · have := (hstep s lo hi).1 i h1 h2; simpa using this
      · have := (hstep s lo hi).2 i h1 h2; simpa using this)
    (fun s lo hi b => by cases b; exacts [(hlen s lo hi).1, (hlen s lo hi).2])
    (fun s lo hi b i h1 h2 h3 h4 => by
      cases b
      · exact (hentry s lo hi).1 i h1 h2 h3
      · exact (hentry s lo hi).2 i h1 h2 h3 (h4.resolve_left (by simp)))
    s lo hi false x
  simpa using this

theorem seqlist_sel_sorted_true
    (sel : List Int → Int → Int → Bool → List Int) (rank : List Int → Int → Int → Bool → Int → Int)
    (hz : ∀ (s : List Int) (lo hi : Int), rank s lo hi false 0 = 0 ∧ rank s lo hi true 0 = 0)
    (hstep : ∀ (s : List Int) (lo hi : Int),
      (∀ i : Int, 1 ≤ i → i ≤ (s.length : Int) →
        rank s lo hi false i = rank s lo hi false (i - 1) + if lo < TLA.listNth s i then 1 else 0) ∧
      (∀ i : Int, 1 ≤ i → i ≤ (s.length : Int) →
        rank s lo hi true i = rank s lo hi true (i - 1) +
          if lo < TLA.listNth s i ∧ TLA.listNth s i < hi then 1 else 0))
    (hlen : ∀ (s : List Int) (lo hi : Int),
      ((sel s lo hi false).length : Int) = rank s lo hi false (s.length : Int) ∧
      ((sel s lo hi true).length : Int) = rank s lo hi true (s.length : Int))
    (hentry : ∀ (s : List Int) (lo hi : Int),
      (∀ i : Int, 1 ≤ i → i ≤ (s.length : Int) → lo < TLA.listNth s i →
        TLA.listNth (sel s lo hi false) (rank s lo hi false i) = TLA.listNth s i) ∧
      (∀ i : Int, 1 ≤ i → i ≤ (s.length : Int) → lo < TLA.listNth s i → TLA.listNth s i < hi →
        TLA.listNth (sel s lo hi true) (rank s lo hi true i) = TLA.listNth s i))
    (s : List Int) (lo hi : Int)
    (hs : ∀ i : Int, 1 ≤ i → i < (s.length : Int) → TLA.listNth s i < TLA.listNth s (i + 1)) :
    ∀ j : Int, 1 ≤ j → j < ((sel s lo hi true).length : Int) →
      TLA.listNth (sel s lo hi true) j < TLA.listNth (sel s lo hi true) (j + 1) :=
  seqsel_sorted (σ := List Int) sel rank TLA.LawfulTSeq.len_nonneg
    (fun s lo hi b => by cases b; exacts [(hz s lo hi).1, (hz s lo hi).2])
    (fun s lo hi b i h1 h2 => by
      cases b
      · have := (hstep s lo hi).1 i h1 h2; simpa using this
      · have := (hstep s lo hi).2 i h1 h2; simpa using this)
    (fun s lo hi b => by cases b; exacts [(hlen s lo hi).1, (hlen s lo hi).2])
    (fun s lo hi b i h1 h2 h3 h4 => by
      cases b
      · exact (hentry s lo hi).1 i h1 h2 h3
      · exact (hentry s lo hi).2 i h1 h2 h3 (h4.resolve_left (by simp)))
    s lo hi true hs

theorem seqlist_sel_sorted_false
    (sel : List Int → Int → Int → Bool → List Int) (rank : List Int → Int → Int → Bool → Int → Int)
    (hz : ∀ (s : List Int) (lo hi : Int), rank s lo hi false 0 = 0 ∧ rank s lo hi true 0 = 0)
    (hstep : ∀ (s : List Int) (lo hi : Int),
      (∀ i : Int, 1 ≤ i → i ≤ (s.length : Int) →
        rank s lo hi false i = rank s lo hi false (i - 1) + if lo < TLA.listNth s i then 1 else 0) ∧
      (∀ i : Int, 1 ≤ i → i ≤ (s.length : Int) →
        rank s lo hi true i = rank s lo hi true (i - 1) +
          if lo < TLA.listNth s i ∧ TLA.listNth s i < hi then 1 else 0))
    (hlen : ∀ (s : List Int) (lo hi : Int),
      ((sel s lo hi false).length : Int) = rank s lo hi false (s.length : Int) ∧
      ((sel s lo hi true).length : Int) = rank s lo hi true (s.length : Int))
    (hentry : ∀ (s : List Int) (lo hi : Int),
      (∀ i : Int, 1 ≤ i → i ≤ (s.length : Int) → lo < TLA.listNth s i →
        TLA.listNth (sel s lo hi false) (rank s lo hi false i) = TLA.listNth s i) ∧
      (∀ i : Int, 1 ≤ i → i ≤ (s.length : Int) → lo < TLA.listNth s i → TLA.listNth s i < hi →
        TLA.listNth (sel s lo hi true) (rank s lo hi true i) = TLA.listNth s i))
    (s : List Int) (lo hi : Int)
    (hs : ∀ i : Int, 1 ≤ i → i < (s.length : Int) → TLA.listNth s i < TLA.listNth s (i + 1)) :
    ∀ j : Int, 1 ≤ j → j < ((sel s lo hi false).length : Int) →
      TLA.listNth (sel s lo hi false) j < TLA.listNth (sel s lo hi false) (j + 1) :=
  seqsel_sorted (σ := List Int) sel rank TLA.LawfulTSeq.len_nonneg
    (fun s lo hi b => by cases b; exacts [(hz s lo hi).1, (hz s lo hi).2])
    (fun s lo hi b i h1 h2 => by
      cases b
      · have := (hstep s lo hi).1 i h1 h2; simpa using this
      · have := (hstep s lo hi).2 i h1 h2; simpa using this)
    (fun s lo hi b => by cases b; exacts [(hlen s lo hi).1, (hlen s lo hi).2])
    (fun s lo hi b i h1 h2 h3 h4 => by
      cases b
      · exact (hentry s lo hi).1 i h1 h2 h3
      · exact (hentry s lo hi).2 i h1 h2 h3 (h4.resolve_left (by simp)))
    s lo hi false hs
end

-- lemma module chain_derive_lemmas
section
theorem cd_modK_in (j K : Int) (hK : 1 ≤ K) : 1 ≤ modK j K ∧ modK j K ≤ K := by
  unfold modK
  have h1 := Int.emod_nonneg j (by omega : K ≠ 0)
  have h2 := Int.emod_lt_of_pos j (by omega : 0 < K)
  split_ifs with h <;> omega

theorem cd_modK_id (j K : Int) (h1 : 1 ≤ j) (h2 : j ≤ K) : modK j K = j := by
  unfold modK
  by_cases h : j = K
  · subst h; simp
  · have : j % K = j := Int.emod_eq_of_lt (by omega) (by omega)
    rw [this]; split_ifs <;> omega

theorem cd_modK_zero (K : Int) (hK : 1 ≤ K) : modK 0 K = K := by
  unfold modK; simp

theorem cd_modK_add (j K : Int) : modK (j + K) K = modK j K := by
  unfold modK; rw [Int.add_emod_right]

theorem cd_modK_over (F K : Int) (h1 : K < F) (h2 : F ≤ 2 * K) : modK F K = F - K := by
  have e := cd_modK_add (F - K) K
  rw [Int.sub_add_cancel] at e
  rw [e, cd_modK_id (F - K) K (by omega) (by omega)]

theorem cd_modK_ne (j k K : Int) (hK : 1 ≤ K) (hd : ¬ K ∣ (j - k)) : modK j K ≠ modK k K := by
  intro h
  have e1 : modK j K % K = j % K := by
    unfold modK
    split_ifs with h0
    · simp [h0]
    · exact Int.emod_emod_of_dvd _ (dvd_refl K)
  have e2 : modK k K % K = k % K := by
    unfold modK
    split_ifs with h0
    · simp [h0]
    · exact Int.emod_emod_of_dvd _ (dvd_refl K)
  have h4 : j % K = k % K := by rw [← e1, ← e2, h]
  have h3 : (j - k) % K = 0 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h4
  exact hd (Int.dvd_of_emod_eq_zero h3)

theorem cd_modK_succ_ne (j K : Int) (hK : 2 ≤ K) : modK j K ≠ modK (j+1) K := by
  apply cd_modK_ne _ _ _ (by omega)
  intro h
  have e : j - (j + 1) = -1 := by omega
  rw [e] at h
  have := Int.le_of_dvd (by omega) ((Int.dvd_neg).mp h)
  omega

theorem cd_modK_succ2_ne (j K : Int) (hK : 3 ≤ K) : modK j K ≠ modK (j+2) K := by
  apply cd_modK_ne _ _ _ (by omega)
  intro h
  have e : j - (j + 2) = -2 := by omega
  rw [e] at h
  have := Int.le_of_dvd (by omega) ((Int.dvd_neg).mp h)
  omega

theorem cd_a_inj (K minF maxF x y : Int) (hD : 1 ≤ maxF - minF)
    (hf : 1 ≤ (K - 1) / (maxF - minF)) (hx1 : minF ≤ x) (hx2 : x ≤ maxF)
    (hy1 : minF ≤ y) (hy2 : y ≤ maxF)
    (h : modK ((((K - 1) / (maxF - minF)) * (x - minF + 1)) + 0) K
       = modK ((((K - 1) / (maxF - minF)) * (y - minF + 1)) + 0) K) : x = y := by
  generalize hh : (K - 1) / (maxF - minF) = f at *
  have hfD : f * (maxF - minF) ≤ K - 1 := by
    rw [← hh]; exact Int.ediv_mul_le _ (by omega)
  have ux1 : f * 1 ≤ f * (x - minF + 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have uy1 : f * 1 ≤ f * (y - minF + 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have ux2 : f * (x - minF + 1) ≤ f * ((maxF - minF) + 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have uy2 : f * (y - minF + 1) ≤ f * ((maxF - minF) + 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have uD : f * 1 ≤ f * (maxF - minF) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have e : f * ((maxF - minF) + 1) = f * (maxF - minF) + f := by rw [Int.mul_add, Int.mul_one]
  generalize hFx : f * (x - minF + 1) = Fx at *
  generalize hFy : f * (y - minF + 1) = Fy at *
  have hKK : K ≥ 2 := by omega
  have key : Fx = Fy := by
    simp only [Int.add_zero] at h
    by_cases cx : Fx ≤ K <;> by_cases cy : Fy ≤ K
    · rw [cd_modK_id _ _ (by omega) cx, cd_modK_id _ _ (by omega) cy] at h; exact h
    · rw [cd_modK_id _ _ (by omega) cx, cd_modK_over Fy K (by omega) (by omega)] at h
      omega
    · rw [cd_modK_id _ _ (by omega) cy, cd_modK_over Fx K (by omega) (by omega)] at h
      omega
    · rw [cd_modK_over Fx K (by omega) (by omega), cd_modK_over Fy K (by omega) (by omega)] at h
      omega
  have h5 : f * (x - minF + 1) = f * (y - minF + 1) := by rw [hFx, hFy]; exact key
  have := Int.eq_of_mul_eq_mul_left (by omega) h5
  omega
end

-- lemma module SeqList2
section
theorem seqlist_sorted_concat_sum (s t : List Int)
    (hs : ∀ i : Int, 1 ≤ i → i < (s.length : Int) → TLA.listNth s i < TLA.listNth s (i + 1))
    (ht : ∀ i : Int, 1 ≤ i → i < (t.length : Int) → TLA.listNth t i < TLA.listNth t (i + 1))
    (hst : ∀ i k : Int, 1 ≤ i → i ≤ (s.length : Int) → 1 ≤ k → k ≤ (t.length : Int) →
      TLA.listNth s i < TLA.listNth t k) :
    ∀ i : Int, 1 ≤ i → i < (s.length : Int) + (t.length : Int) →
      TLA.listNth (s ++ t) i < TLA.listNth (s ++ t) (i + 1) := by
  intro i h1 h2
  exact seqlist_sorted_concat s t hs ht hst i h1
    (by simp only [List.length_append]; push_cast; omega)

theorem seqlist_sorted_cat_snoc (s t : List Int) (v : Int)
    (hs : ∀ i : Int, 1 ≤ i → i < (s.length : Int) → TLA.listNth s i < TLA.listNth s (i + 1))
    (ht : ∀ i : Int, 1 ≤ i → i < (t.length : Int) → TLA.listNth t i < TLA.listNth t (i + 1))
    (hv : ∀ k : Int, 1 ≤ k → k ≤ (t.length : Int) → TLA.listNth t k < v)
    (hst : ∀ i k : Int, 1 ≤ i → i ≤ (s.length : Int) → 1 ≤ k → k ≤ (t.length : Int) →
      TLA.listNth s i < TLA.listNth t k)
    (hsv : ∀ i : Int, 1 ≤ i → i ≤ (s.length : Int) → TLA.listNth s i < v) :
    ∀ i : Int, 1 ≤ i → i < (s.length : Int) + ((t.length : Int) + 1) →
      TLA.listNth (s ++ (t ++ [v])) i < TLA.listNth (s ++ (t ++ [v])) (i + 1) := by
  intro i h1 h2
  exact seqlist_sorted_concat s (t ++ [v]) hs (seqlist_sorted_append t v ht hv)
    (by
      intro i k hi1 hi2 hk1 hk2
      have hk := (seqlist_append_mem t v (TLA.listNth (t ++ [v]) k)).1 ⟨k, hk1, hk2, rfl⟩
      rcases hk with ⟨j, hj1, hj2, hj3⟩ | hk
      · rw [← hj3]; exact hst i j hi1 hi2 hj1 hj2
      · rw [hk]; exact hsv i hi1 hi2) i h1
    (by simp only [List.length_append, List.length_singleton]; push_cast; omega)
end

-- lemma module PcDistinctT
section
theorem pc_distinct_all {pcT : Type} [pcT_Enum : pcT_EnumClass pcT] :
    ¬ ((PcPick : pcT) = PcCntns) ∧ ¬ ((PcInsrt : pcT) = PcCntns) ∧
    ¬ ((PcPick : pcT) = PcOnSnc) ∧ ¬ ((PcInsrt : pcT) = PcOnSnc) ∧
    ¬ ((PcCas : pcT) = PcPick) ∧ ¬ ((PcCas : pcT) = PcDone) := by
  have h := pcT_Enum.distinct
  simp [distinctN, andN, distinctPairs] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> grind
end

-- lemma module CntnsAux
section
theorem minI_le_aux (e i P : ℤ) (h : P < i → e ≤ P) : minI e i ≤ P := by
  unfold minI
  split <;> omega

theorem le_aux_cases (e i P : ℤ) (h : P < i → e ≤ P) : e ≤ P ∨ i ≤ P := by
  omega
end

-- lemma module CntnsAux2
section
theorem probe_lt_aux (tblK capL q : ℤ) (inst : Decidable (q = tblK))
    (h : q = tblK ∨ (1 ≤ q ∧ q < capL)) (hc : q = tblK → 0 < capL) :
    (if q = tblK then (0:ℤ) else q) < capL := by
  by_cases hq : q = tblK
  · rw [if_pos hq]; exact hc hq
  · rw [if_neg hq]
    rcases h with h | h
    · exact absurd h hq
    · exact h.2

theorem pos_a (Q : Prop) (e i P k : ℤ) (hmin : minI e i ≤ k) (hk : k < P)
    (hahead : P < i → e ≤ P) (hpos : P < i → e ≤ k → k < P → Q) (hcontra : i ≤ P → False) : Q := by
  by_cases hlt : P < i
  · have he := hahead hlt
    unfold minI at hmin
    split at hmin
    · exact hpos hlt hmin hk
    · omega
  · exact (hcontra (not_lt.mp hlt)).elim

theorem ge_contra (E : ℤ → Bool) (tblK capL i q : ℤ) (inst : Decidable (q = tblK))
    (h2l : 2 * capL ≤ tblK) (hl0 : 0 ≤ capL) (hi0 : 0 ≤ i) (hi : i < capL)
    (hmodzero : modK 0 tblK = tblK) (hmodid : ∀ j : ℤ, 1 ≤ j → j ≤ tblK → modK j tblK = j)
    (hcells : q = tblK ∨ (1 ≤ q ∧ q < capL)) (hqne : E q = false) (hce : E (modK i tblK) = true)
    (hpre : ∀ p q : ℤ, 1 ≤ p → p < q → q < capL → E q = false → E p = false)
    (hpreK : ∀ p : ℤ, 1 ≤ p → p < capL → E p = false → E tblK = false)
    (hge : i ≤ (if q = tblK then (0:ℤ) else q)) : False := by
  by_cases hqK : q = tblK
  · rw [if_pos hqK] at hge
    have h0 : i = 0 := by omega
    subst h0
    rw [hmodzero] at hce
    rw [hqK] at hqne
    rw [hqne] at hce
    exact absurd hce (by simp)
  · rw [if_neg hqK] at hge
    rcases hcells with h | h
    · exact hqK h
    obtain ⟨hq1, hq2⟩ := h
    rcases eq_or_lt_of_le hi0 with h0 | h1
    · subst h0
      rw [hmodzero] at hce
      have := hpreK q hq1 hq2 hqne
      rw [this] at hce
      exact absurd hce (by simp)
    · rcases eq_or_lt_of_le hge with h | h
      · rw [hmodid i (by omega) (by omega)] at hce
        subst h
        rw [hqne] at hce
        exact absurd hce (by simp)
      · have := hpre i q (by omega) h hq2 hqne
        rw [hmodid i (by omega) (by omega)] at hce
        rw [this] at hce
        exact absurd hce (by simp)
end

-- lemma module PcDistinct2
section
theorem pc_cntns_ne_onsnc {pcT : Type} [pcT_Enum : pcT_EnumClass pcT] : ¬ ((PcCntns : pcT) = PcOnSnc) := by
  have h := pcT_Enum.distinct
  simp [distinctN, andN, distinctPairs] at h
  intro e
  grind
end

-- The build's draft invariant
-- Draft invariant for OpenAddress (version 0).
-- hf := (tblK - 1) / (maxFp - minFp) is the hash factor.
--   hf ≥ 1 (case A): homes are injective on fps; inserts land at home; no eviction when L ≥ 1.
--   capL = 0 (case B): nothing is ever inserted.
--   hf = 0 (case C): every home is tblK; cells used are {tblK} ∪ [1, capL-1];
--                    the eviction sort only permutes those cells.

-- ===================== control flow / representation =====================
-- components: ctl
invariant [idx_ne] ∀ w : writer, ¬ idxEmpty w
-- components: ctl
invariant [exp_ne] ∀ w : writer, (pcOf w = PcChkSnc ∨ pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → ¬ expectedEmpty w
-- components: ctl
invariant [stack_full] ∀ w : writer,
  (pcOf w = PcStrIns ∨ pcOf w = PcNestedIns ∨ pcOf w = PcSet ∨ pcOf w = PcFlush ∨ pcOf w = PcRtrn) → stackFull w
-- components: ctl
invariant [hist_fps] ∀ e : Int, history e → inFps e
-- components: ctl
invariant [fp_fps] ∀ w : writer, pcOf w ≠ PcPick → pcOf w ≠ PcDone → inFps (fpOf w)
-- components: ctl
invariant [done_all] ∀ w : writer, ∀ e : Int, pcOf w = PcDone → inFps e → history e
-- components: ctl
invariant [idx_nonneg] ∀ w : writer, (0 : Int) ≤ idxOfW w
-- components: ctl
invariant [exp_nonneg] ∀ w : writer, (pcOf w = PcChkSnc ∨ pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → (0 : Int) ≤ expectedOf w
-- components: ctl
invariant [exp_le_cap] ∀ w : writer, (pcOf w = PcChkSnc ∨ pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → expectedOf w ≤ capL
-- components: ctl
invariant [chk_idx0] ∀ w : writer, pcOf w = PcChkSnc → idxOfW w = 0
-- components: ctl
invariant [cnt_idx_le] ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc ∨ pcOf w = PcInsrt) → idxOfW w ≤ capL
-- components: ctl
invariant [onsnc_exp_le] ∀ w : writer, pcOf w = PcOnSnc → expectedOf w ≤ idxOfW w
-- components: ctl
invariant [idx_below] ∀ w : writer, (pcOf w = PcCas ∨ pcOf w = PcIsMth) → idxOfW w < capL

-- ===================== eviction exclusivity =====================
-- components: ev
invariant [ev_evict] ∀ w : writer,
  (pcOf w = PcWaitIns ∨ pcOf w = PcStrIns ∨ pcOf w = PcNestedIns ∨ pcOf w = PcSet ∨
   pcOf w = PcFlush ∨ pcOf w = PcRtrn ∨ pcOf w = PcEndEv) → evict
-- components: ev
invariant [ev_unique] ∀ w v : writer,
  (pcOf w = PcWaitIns ∨ pcOf w = PcStrIns ∨ pcOf w = PcNestedIns ∨ pcOf w = PcSet ∨
   pcOf w = PcFlush ∨ pcOf w = PcRtrn ∨ pcOf w = PcEndEv) →
  (pcOf v = PcWaitIns ∨ pcOf v = PcStrIns ∨ pcOf v = PcNestedIns ∨ pcOf v = PcSet ∨
   pcOf v = PcFlush ∨ pcOf v = PcRtrn ∨ pcOf v = PcEndEv) → w = v
-- Needs the waitCnt counting argument at WaitIns.
-- components: ev
invariant [ev_excl] ∀ w v : writer,
  (pcOf w = PcStrIns ∨ pcOf w = PcNestedIns ∨ pcOf w = PcSet ∨
   pcOf w = PcFlush ∨ pcOf w = PcRtrn ∨ pcOf w = PcEndEv) →
  v ≠ w → (pcOf v = PcWaitEv ∨ pcOf v = PcEndWEv ∨ pcOf v = PcPut)

-- Ghost slot (v1): injective numbering of the writers outside {WaitEv, EndWEv} into
-- [0, cardWriter - waitCnt). With it WaitIns/ev_excl is a 2-element pigeonhole.
-- components: ev
invariant [wc_le] waitCnt ≤ cardWriter
-- components: ev
invariant [sl_range_lo] ∀ v : writer, ¬ (pcOf v = PcWaitEv ∨ pcOf v = PcEndWEv) → (0 : Int) ≤ slot v
-- components: ev
invariant [sl_range_hi] ∀ v : writer, ¬ (pcOf v = PcWaitEv ∨ pcOf v = PcEndWEv) → slot v < cardWriter - waitCnt
-- components: ev
invariant [sl_inj] ∀ v u : writer, ¬ (pcOf v = PcWaitEv ∨ pcOf v = PcEndWEv) →
  ¬ (pcOf u = PcWaitEv ∨ pcOf u = PcEndWEv) → slot v = slot u → v = u

-- ===================== theory facts (derived from the assumptions) =====================
-- components: lem
invariant [hf_nonneg] (0 : Int) ≤ (tblK - 1) / (maxFp - minFp)
derive [hf_nonneg] from []
-- components: lem
invariant [absI_nonneg] ∀ x : Int, 0 ≤ x → absI x = x
derive [absI_nonneg] from []
-- components: lem
invariant [absI_neg] ∀ x : Int, x < 0 → absI x = - x
derive [absI_neg] from []
-- components: lem
invariant [minI_lt] ∀ a b : Int, a < b → minI a b = a
derive [minI_lt] from []
-- components: lem
invariant [minI_ge] ∀ a b : Int, b ≤ a → minI a b = b
derive [minI_ge] from []
-- components: lem
invariant [modK_in] ∀ j : Int, 1 ≤ modK j tblK ∧ modK j tblK ≤ tblK
derive [modK_in] from []
-- components: lem
invariant [modK_id] ∀ j : Int, 1 ≤ j → j ≤ tblK → modK j tblK = j
derive [modK_id] from []
-- components: lem
invariant [modK_zero] modK 0 tblK = tblK
derive [modK_zero] from []
-- components: lem
invariant [modK_succ_ne] (2 : Int) ≤ tblK → ∀ j : Int, modK j tblK ≠ modK (j + 1) tblK
derive [modK_succ_ne] from []
-- components: lem
invariant [modK_succ2_ne] (3 : Int) ≤ tblK → ∀ j : Int, modK j tblK ≠ modK (j + 2) tblK
derive [modK_succ2_ne] from []
-- components: lem
invariant [idx_dom] ∀ x j : Int, 1 ≤ idxOf tblK minFp maxFp x j ∧ idxOf tblK minFp maxFp x j ≤ tblK
derive [idx_dom] from []
-- components: lem
invariant [c_flat] (tblK - 1) / (maxFp - minFp) = 0 → ∀ x j : Int, idxOf tblK minFp maxFp x j = modK j tblK
derive [c_flat] from []
-- components: lem
invariant [a_inj] 1 ≤ (tblK - 1) / (maxFp - minFp) → ∀ x y : Int, inFps x → inFps y →
  idxOf tblK minFp maxFp x 0 = idxOf tblK minFp maxFp y 0 → x = y
derive [a_inj] from []

-- ===================== table / external bookkeeping =====================
-- components: tbl
invariant [cell_nonzero] ∀ p : Int, ¬ tableEmpty p → tableVal p ≠ 0
-- components: tbl
invariant [cell_hist] ∀ p : Int, ¬ tableEmpty p → history (absI (tableVal p))
-- components: tbl
invariant [cell_dom] ∀ p : Int, ¬ tableEmpty p → 1 ≤ p ∧ p ≤ tblK
-- components: tbl
invariant [ext_hist] ∀ e : Int, seqContains external e → history e
-- components: tbl
invariant [newext_hist] ∀ e : Int, seqContains newexternal e → history e
-- components: tbl
invariant [lo_hist] ∀ w : writer, ¬ loEmpty w → lo w ≠ 0 → history (absI (lo w))
-- components: tbl
invariant [savedlo_hist] ∀ w : writer, ¬ savedLoEmpty w → savedLo w ≠ 0 → history (absI (savedLo w))
-- components: tbl
invariant [newext_empty] (∃ w : writer, pcOf w = PcFlush) ∨ TSeq.len newexternal = 0
-- components: tbl
invariant [ext_empty_pos] TSeq.len external = 0 → TSeq.len newexternal = 0 →
  ∀ p : Int, ¬ tableEmpty p → 0 < tableVal p

-- ===================== consistency of table and external =====================
-- components: cons
invariant [pos_not_ext] ∀ p : Int, ¬ tableEmpty p → 0 < tableVal p → ¬ seqContains external (tableVal p)
-- components: cons
invariant [pos_not_newext] ∀ p : Int, ¬ tableEmpty p → 0 < tableVal p → ¬ seqContains newexternal (tableVal p)
-- components: cons
invariant [neg_in_ext] ∀ p : Int, ¬ tableEmpty p → tableVal p < 0 →
  seqContains external (- tableVal p) ∨ seqContains newexternal (- tableVal p)
-- components: cons
invariant [hist_pos_or_ext] ∀ e : Int, history e →
  (∀ p : Int, ¬ (¬ tableEmpty p ∧ tableVal p = e)) →
  seqContains external e ∨ seqContains newexternal e ∨
  (∃ w : writer, (pcOf w = PcNestedIns ∨ pcOf w = PcSet) ∧ ej w < ei w ∧ ¬ loEmpty w ∧ lo w = e)
-- components: cons
invariant [contained_any] ∀ e : Int, history e →
  (∃ p : Int, ¬ tableEmpty p ∧ (tableVal p = e ∨ tableVal p = - e)) ∨ seqContains external e ∨
  (∃ w : writer, (pcOf w = PcNestedIns ∨ pcOf w = PcSet) ∧ ej w < ei w ∧ ¬ loEmpty w ∧ lo w = e)
-- components: cons
invariant [fl_merged] ∀ w : writer, ∀ x : Int, pcOf w = PcFlush → seqContains external x →
  x ≤ largestElem newexternal → seqContains newexternal x
-- components: cons
invariant [nodup_free]
  (∃ w : writer, (pcOf w = PcNestedIns ∨ pcOf w = PcSet) ∧ ej w < ei w) ∨
  ∀ s t : Int, ¬ tableEmpty s → ¬ tableEmpty t → absI (tableVal s) = absI (tableVal t) → s = t

-- ===================== eviction sort =====================
-- components: sort
invariant [lo_nz] ∀ w : writer, (pcOf w = PcNestedIns ∨ pcOf w = PcSet) → ¬ loEmpty w → lo w ≠ 0
-- components: sort
invariant [lo_not_ext] ∀ w : writer, (pcOf w = PcNestedIns ∨ pcOf w = PcSet) → ¬ loEmpty w → 0 < lo w →
  ¬ seqContains external (lo w)
-- components: sort
invariant [st_ej] ∀ w : writer, pcOf w = PcStrIns → ej w = ei w
-- components: sort
invariant [ni_ej_le] ∀ w : writer, (pcOf w = PcNestedIns ∨ pcOf w = PcSet) → ej w ≤ ei w
-- components: sort
invariant [ni_cur_lo] ∀ w : writer, (pcOf w = PcNestedIns ∨ pcOf w = PcSet) → ej w = ei w →
  tableVal (modK (ei w + 1) tblK) = lo w ∧ (tableEmpty (modK (ei w + 1) tblK) ↔ loEmpty w)
-- components: sort
invariant [ni_dup] ∀ w : writer, (pcOf w = PcNestedIns ∨ pcOf w = PcSet) → ej w < ei w →
  ¬ tableEmpty (modK (ej w + 1) tblK) ∧ ¬ tableEmpty (modK (ej w + 2) tblK) ∧
  tableVal (modK (ej w + 1) tblK) = tableVal (modK (ej w + 2) tblK)
-- components: sort
invariant [ni_lo_pos] ∀ w : writer, (pcOf w = PcNestedIns ∨ pcOf w = PcSet) → ej w < ei w →
  ¬ loEmpty w ∧ 0 < lo w
-- components: sort
invariant [ni_lo_out] ∀ w : writer, ∀ p : Int, (pcOf w = PcNestedIns ∨ pcOf w = PcSet) → ej w < ei w →
  ¬ tableEmpty p → absI (tableVal p) ≠ lo w
-- components: sort
invariant [nodup_shift] ∀ w : writer, ∀ s t : Int, (pcOf w = PcNestedIns ∨ pcOf w = PcSet) → ej w < ei w →
  ¬ tableEmpty s → ¬ tableEmpty t → absI (tableVal s) = absI (tableVal t) →
  s = t ∨ (s = modK (ej w + 1) tblK ∧ t = modK (ej w + 2) tblK) ∨
  (s = modK (ej w + 2) tblK ∧ t = modK (ej w + 1) tblK)

-- ===================== insert discipline (CAS) =====================
-- components: cas
invariant [ins_not_ext] ∀ w : writer, (pcOf w = PcInsrt ∨ pcOf w = PcIsMth ∨ pcOf w = PcCas) →
  ¬ seqContains external (fpOf w)
-- components: cas
invariant [ismth_cell] ∀ w : writer, pcOf w = PcIsMth →
  ¬ tableEmpty (idxOf tblK minFp maxFp (fpOf w) (idxOfW w)) ∧
  (0 < tableVal (idxOf tblK minFp maxFp (fpOf w) (idxOfW w)) ∨
   tableVal (idxOf tblK minFp maxFp (fpOf w) (idxOfW w)) = - fpOf w)
-- components: cas
invariant [cas_expected] ∀ w : writer, pcOf w = PcCas →
  expectedEmpty w ∨ (expectedOf w < 0 ∧ expectedOf w ≠ - fpOf w)

-- ===================== case B: capL = 0 =====================
-- components: caseB
invariant [b_empty] capL = 0 → ∀ p : Int, tableEmpty p
-- components: caseB
invariant [b_nohist] capL = 0 → ∀ e : Int, ¬ history e
-- components: caseB
invariant [b_lo_empty] capL = 0 → ∀ w : writer, (pcOf w = PcNestedIns ∨ pcOf w = PcSet) → loEmpty w

-- ===================== case A: hf ≥ 1 =====================
-- components: caseA
invariant [a_home] 1 ≤ (tblK - 1) / (maxFp - minFp) →
  ∀ p : Int, ¬ tableEmpty p → p = idxOf tblK minFp maxFp (tableVal p) 0
-- components: caseA
invariant [a_pos] 1 ≤ (tblK - 1) / (maxFp - minFp) → ∀ p : Int, ¬ tableEmpty p → 0 < tableVal p
-- components: caseA
invariant [a_idx] 1 ≤ (tblK - 1) / (maxFp - minFp) → ∀ w : writer, idxOfW w = 0
-- components: caseA
invariant [a_ext] 1 ≤ (tblK - 1) / (maxFp - minFp) → TSeq.len external = 0
-- components: caseA
invariant [a_newext] 1 ≤ (tblK - 1) / (maxFp - minFp) → TSeq.len newexternal = 0
-- components: caseA
invariant [a_nocnt] 1 ≤ (tblK - 1) / (maxFp - minFp) → ∀ w : writer, pcOf w ≠ PcCntns ∧ pcOf w ≠ PcOnSnc
-- components: caseA
invariant [a_notryev] 1 ≤ (tblK - 1) / (maxFp - minFp) → 1 ≤ capL → ∀ w : writer, pcOf w ≠ PcTryEv
-- components: caseA
invariant [a_noev] 1 ≤ (tblK - 1) / (maxFp - minFp) → 1 ≤ capL → ¬ evict

-- ===================== case C: hf = 0 =====================
-- components: caseC
invariant [c_cells] (tblK - 1) / (maxFp - minFp) = 0 →
  ∀ p : Int, ¬ tableEmpty p → p = tblK ∨ (1 ≤ p ∧ p < capL)
-- components: caseC
invariant [c_prefix_K] (tblK - 1) / (maxFp - minFp) = 0 →
  ∀ p : Int, 1 ≤ p → p < capL → ¬ tableEmpty p → ¬ tableEmpty tblK
-- components: caseC
invariant [c_prefix] (tblK - 1) / (maxFp - minFp) = 0 →
  ∀ p q : Int, 1 ≤ p → p < q → q < capL → ¬ tableEmpty q → ¬ tableEmpty p
-- Probe k of every fp is cell (modK k tblK); cell q has probe index (if q = tblK then 0 else q).
-- components: caseC
invariant [c_ins_scan] (tblK - 1) / (maxFp - minFp) = 0 → ∀ w : writer, ∀ k : Int,
  (pcOf w = PcInsrt ∨ pcOf w = PcIsMth ∨ pcOf w = PcCas) → 0 ≤ k → k < idxOfW w →
  ¬ tableEmpty (modK k tblK) ∧ 0 < tableVal (modK k tblK) ∧ tableVal (modK k tblK) ≠ fpOf w
-- components: caseC
invariant [c_cnt_scan] (tblK - 1) / (maxFp - minFp) = 0 → ∀ w : writer, ∀ k : Int,
  (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → 0 ≤ k → k < idxOfW w → k < expectedOf w →
  ¬ tableEmpty (modK k tblK) ∧ 0 < tableVal (modK k tblK) ∧ tableVal (modK k tblK) ≠ fpOf w
-- components: caseC
invariant [c_cnt_ahead] (tblK - 1) / (maxFp - minFp) = 0 → ∀ w : writer, ∀ q : Int,
  pcOf w = PcCntns → ¬ tableEmpty q → tableVal q = fpOf w →
  (if q = tblK then (0 : Int) else q) < idxOfW w → expectedOf w ≤ (if q = tblK then (0 : Int) else q)
-- components: caseC
invariant [c_cnt_ahead_pos] (tblK - 1) / (maxFp - minFp) = 0 → ∀ w : writer, ∀ q k : Int,
  pcOf w = PcCntns → ¬ tableEmpty q → tableVal q = fpOf w →
  (if q = tblK then (0 : Int) else q) < idxOfW w → expectedOf w ≤ k → k < (if q = tblK then (0 : Int) else q) →
  ¬ tableEmpty (modK k tblK) ∧ 0 < tableVal (modK k tblK)
-- components: caseC
invariant [c_onsnc_ahead] (tblK - 1) / (maxFp - minFp) = 0 → ∀ w : writer, ∀ q : Int,
  pcOf w = PcOnSnc → ¬ tableEmpty q → tableVal q = fpOf w → expectedOf w ≤ (if q = tblK then (0 : Int) else q)
-- components: caseC
invariant [c_onsnc_ahead_pos] (tblK - 1) / (maxFp - minFp) = 0 → ∀ w : writer, ∀ q k : Int,
  pcOf w = PcOnSnc → ¬ tableEmpty q → tableVal q = fpOf w →
  expectedOf w ≤ k → k < (if q = tblK then (0 : Int) else q) →
  ¬ tableEmpty (modK k tblK) ∧ 0 < tableVal (modK k tblK)
-- components: caseC
invariant [c_ins_ahead] (tblK - 1) / (maxFp - minFp) = 0 → ∀ w : writer, ∀ q : Int,
  (pcOf w = PcInsrt ∨ pcOf w = PcIsMth ∨ pcOf w = PcCas) → ¬ tableEmpty q → tableVal q = fpOf w →
  idxOfW w ≤ (if q = tblK then (0 : Int) else q)
-- components: caseC
invariant [c_ins_ahead_pos] (tblK - 1) / (maxFp - minFp) = 0 → ∀ w : writer, ∀ q k : Int,
  (pcOf w = PcInsrt ∨ pcOf w = PcIsMth ∨ pcOf w = PcCas) → ¬ tableEmpty q → tableVal q = fpOf w →
  idxOfW w ≤ k → k < (if q = tblK then (0 : Int) else q) →
  ¬ tableEmpty (modK k tblK) ∧ 0 < tableVal (modK k tblK)

-- ===================== safety clauses from the supporting clauses =====================
derive [CompleteAsSafety] from [hist_fps, done_all]
derive [Duplicates] from [nodup_free, ev_evict]
derive [Consistent] from [pos_not_ext, neg_in_ext, hist_pos_or_ext, newext_empty, ev_evict, hist_fps,
  cell_dom, cell_nonzero, hf_nonneg, a_home, a_pos, c_cells, c_flat, modK_id, modK_zero]
derive [Contains] from [contained_any, cell_hist, ext_hist, lo_hist, hist_fps, ev_evict,
  cell_dom, cell_nonzero, hf_nonneg, a_home, a_pos, c_cells, c_flat, modK_id, modK_zero]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem Flush_newext_hist (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ] :
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Flush.ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub)
        (@newext_hist ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub) := by
  unveil_named [newext_hist, ext_hist, cell_hist, hist_fps]
  obtain ⟨-, -, -, -, -, hz, hstep, hlen, hentry, -, -, -, hfpos, -⟩ := has
  intro hpc
  generalize hL : (if st.newexternal = [] then (0:Int) else listNth st.newexternal ↑(List.length st.newexternal)) = L
  have hL0 : 0 ≤ L := by
    by_cases hn : st.newexternal = []
    · simp [hn] at hL; omega
    · simp [hn] at hL
      have hl : 1 ≤ ((List.length st.newexternal : Nat) : Int) := by
        have := List.length_pos_iff.mpr hn
        omega
      have := h_hist_fps _ (h_newext_hist _ _ hl (le_refl _) hL)
      have := hfpos _ this
      omega
  generalize hv : (st.tableVal (modK (st.ei w) th.tblK) : ℤ) = v
  split_ifs with hA hB
  rotate_left
  · exact h_newext_hist
  · intro e x hx1 hx2 hx3
    omega
  · obtain ⟨hne, hgt, -⟩ := hB
    intro e x hx1 hx2 hx3
    have hh := h_cell_hist _ hne
    rw [hv] at hh
    have hmem : ∃ i : Int, 1 ≤ i ∧ i ≤ ((st.newexternal ++ (th.seqSelect st.external L v true ++ [v])).length : Int) ∧
        listNth (st.newexternal ++ (th.seqSelect st.external L v true ++ [v])) i = e :=
      ⟨x, hx1, by simp only [List.length_append, List.length_cons, List.length_nil]; push_cast; omega, hx3⟩
    rw [seqlist_concat_mem] at hmem
    rcases hmem with hm | hm
    · obtain ⟨i, h1, h2, h3⟩ := hm
      exact h_newext_hist e i h1 h2 h3
    · rw [seqlist_append_mem] at hm
      rcases hm with hm | hm
      · have := (seqlist_sel_mem_true th.seqSelect th.seqRank hz hstep hlen hentry st.external L v e).1 hm
        obtain ⟨⟨i, h1, h2, h3⟩, -, -⟩ := this
        exact h_ext_hist e i h1 h2 h3
      · subst hm
        have hab : absI e = e := by
          unfold absI; rw [if_neg (by omega)]
        rw [hab] at hh
        exact hh

@[veil]
theorem Flush_ext_hist (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ] :
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Flush.ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub)
        (@ext_hist ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub) := by
  unveil_named [newext_hist, ext_hist]
  obtain ⟨-, -, -, -, -, hz, hstep, hlen, hentry, -⟩ := has
  intro hpc
  by_cases hA : st.ei w ≤ th.tblK + th.capL
  · rw [if_pos hA]; exact h_ext_hist
  · rw [if_neg hA]
    intro e x hx1 hx2 hx3
    by_cases hn : st.newexternal = []
    · simp only [if_pos hn] at hx2 hx3
      have hmem : ∃ i : Int, 1 ≤ i ∧ i ≤ ((st.newexternal ++ st.external).length : Int) ∧
          listNth (st.newexternal ++ st.external) i = e :=
        ⟨x, hx1, by simp only [List.length_append]; push_cast; omega, hx3⟩
      rw [seqlist_concat_mem] at hmem
      rcases hmem with ⟨i, h1, h2, h3⟩ | ⟨i, h1, h2, h3⟩
      · exact h_newext_hist e i h1 h2 h3
      · exact h_ext_hist e i h1 h2 h3
    · simp only [if_neg hn] at hx2 hx3
      have hmem : ∃ i : Int, 1 ≤ i ∧ i ≤ ((st.newexternal ++ th.seqSelect st.external
          (listNth st.newexternal ↑(List.length st.newexternal)) 0 false).length : Int) ∧
          listNth (st.newexternal ++ th.seqSelect st.external
          (listNth st.newexternal ↑(List.length st.newexternal)) 0 false) i = e :=
        ⟨x, hx1, by simp only [List.length_append]; push_cast; omega, hx3⟩
      rw [seqlist_concat_mem] at hmem
      rcases hmem with ⟨i, h1, h2, h3⟩ | hm
      · exact h_newext_hist e i h1 h2 h3
      · have := (seqlist_sel_mem_false th.seqSelect th.seqRank hz hstep hlen hentry st.external
          (listNth st.newexternal ↑(List.length st.newexternal)) 0 e).1 hm
        obtain ⟨⟨i, h1, h2, h3⟩, -⟩ := this
        exact h_ext_hist e i h1 h2 h3

@[veil]
theorem hf_nonneg_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited) (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT
          pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub th) →
        (@hf_nonneg ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub th st) := by
  unveil_named
  obtain ⟨_,_,_,_,_,_,_,_,_,hk,_,_,hpos,hex,hminm,hminle,hmaxm,hmaxge,_⟩ := has
  exact Int.ediv_nonneg (by omega) (by have := hminle _ hmaxm; omega)

@[veil]
theorem modK_zero_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited) (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT
          pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub th) →
        (@modK_zero ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub th st) := by
  unveil_named
  obtain ⟨_,_,_,_,_,_,_,_,_,hk,_⟩ := has
  exact cd_modK_zero _ hk

@[veil]
theorem absI_neg_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited) (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT
          pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub th) →
        (@absI_neg ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub th st) := by
  unveil_named
  unfold absI
  split_ifs <;> omega

@[veil]
theorem minI_lt_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited) (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT
          pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub th) →
        (@minI_lt ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited) (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT
          pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  unfold minI
  split_ifs <;> omega

@[veil]
theorem absI_nonneg_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited) (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT
          pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub th) →
        (@absI_nonneg ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub th st) := by
  unveil_named
  unfold absI
  split_ifs <;> omega

@[veil]
theorem minI_ge_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited) (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT
          pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub th) →
        (@minI_ge ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited) (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT
          pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  unfold minI
  split_ifs <;> omega

@[veil]
theorem modK_in_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited) (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT
          pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub th) →
        (@modK_in ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited) (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT
          pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  obtain ⟨_,_,_,_,_,_,_,_,_,hk,_⟩ := has
  exact cd_modK_in _ _ hk

@[veil]
theorem modK_id_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited) (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT
          pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub th) →
        (@modK_id ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited) (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT
          pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  apply cd_modK_id <;> assumption

@[veil]
theorem modK_succ2_ne_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited) (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT
          pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub th) →
        (@modK_succ2_ne ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub th st) := by
  unveil_named
  intro h j
  exact cd_modK_succ2_ne _ _ h

@[veil]
theorem modK_succ_ne_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited) (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT
          pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub th) →
        (@modK_succ_ne ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub th st) := by
  unveil_named
  intro h j
  exact cd_modK_succ_ne _ _ h

@[veil]
theorem idx_dom_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited) (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT
          pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub th) →
        (@idx_dom ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited) (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT
          pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  obtain ⟨_,_,_,_,_,_,_,_,_,hk,_⟩ := has
  unfold idxOf
  exact cd_modK_in _ _ hk

@[veil]
theorem c_flat_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited) (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT
          pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub th) →
        (@c_flat ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited) (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT
          pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  intro h x j
  unfold idxOf
  simp [h]

@[veil]
theorem a_inj_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited) (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT
          pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub th) →
        (@a_inj ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited) (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT
          pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  obtain ⟨_,_,_,_,_,_,_,_,_,hk,_,_,hpos,hex,hminm,hminle,hmaxm,hmaxge,_⟩ := has
  intro hf x y hx hy he
  unfold idxOf at he
  obtain ⟨a, b, hab, ha, hb⟩ := hex
  have h1 := hminle a ha
  have h2 := hmaxge a ha
  have h3 := hminle b hb
  have h4 := hmaxge b hb
  exact cd_a_inj _ _ _ x y (by omega) hf (hminle x hx) (hmaxge x hx) (hminle y hy) (hmaxge y hy) he

@[veil]
theorem Flush_fl_merged (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ] :
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Flush.ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub)
        (@fl_merged ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub) := by
  unveil_named [fl_merged, newext_hist, pos_not_ext, hist_fps, ev_unique]
  obtain ⟨-, -, -, -, -, hz, hstep, hlen, hentry, -, -, -, hfpos, -⟩ := has
  intro hpc
  generalize hL : (if st.newexternal = [] then (0:Int) else listNth st.newexternal ↑(List.length st.newexternal)) = L
  have hL0 : 0 ≤ L := by
    by_cases hn : st.newexternal = []
    · simp [hn] at hL; omega
    · simp [hn] at hL
      have hl : 1 ≤ ((List.length st.newexternal : Nat) : Int) := by
        have := List.length_pos_iff.mpr hn
        omega
      have := h_hist_fps _ (h_newext_hist _ _ hl (le_refl _) hL)
      have := hfpos _ this
      omega
  generalize hv : (st.tableVal (modK (st.ei w) th.tblK) : ℤ) = v
  by_cases hA : st.ei w ≤ th.tblK + th.capL
  swap
  · rw [if_neg hA]
    intro w1 x hpc1
    by_cases heq : w = w1
    · subst heq
      simp at hpc1
      exfalso
      have h := pcT_EnumClass.distinct (pcT := pcT)
      simp [distinctN, andN, distinctPairs] at h
      have h2 : (PcFlush : pcT) = PcRtrn := hpc1.symm
      simp [h] at h2
    · rw [if_neg heq] at hpc1
      exfalso
      exact heq (h_ev_unique w w1 (by simp [hpc]) (by simp [hpc1]))
  · rw [if_pos hA]
    by_cases hB : st.tableEmpty (modK (st.ei w) th.tblK) = false ∧ L < v ∧
        ((st.ei w ≤ th.tblK ∧ wrappedAt th.tblK th.minFp th.maxFp v (st.ei w) = false) ∨
         (th.tblK < st.ei w ∧ wrappedAt th.tblK th.minFp th.maxFp v (st.ei w) = true))
    swap
    · rw [if_neg hB]
      intro w1 x hw1 x1 h1 h2 h3 hxle
      have hw1' : st.pcOf w1 = PcFlush := by
        by_cases heq : w = w1
        · subst heq; exact hpc
        · exact hw1 heq
      exact h_fl_merged w1 x hw1' x1 h1 h2 h3 (by rw [hL]; exact hxle)
    · rw [if_pos hB]
      obtain ⟨hne, hgt, -⟩ := hB
      have hvpos : (0:ℤ) < v := by omega
      intro w1 x hw1 x1 h1 h2 h3 hxle
      have hw1' : st.pcOf w1 = PcFlush := by
        by_cases heq : w = w1
        · subst heq; exact hpc
        · exact hw1 heq
      have hlast : listNth (st.newexternal ++ (th.seqSelect st.external L v true ++ [v]))
          ((st.newexternal.length : Int) + ((th.seqSelect st.external L v true).length + 1)) = v := by
        rw [← List.append_assoc]
        rw [show ((st.newexternal.length : Int) + ((th.seqSelect st.external L v true).length + 1)) =
          (((st.newexternal ++ th.seqSelect st.external L v true).length : Nat) : Int) + 1 by
            simp only [List.length_append]; push_cast; omega]
        exact TLA.LawfulTSeq.nth_append_last (σ := List Int) (st.newexternal ++ th.seqSelect st.external L v true) v
      rw [if_neg (show ¬ ((st.newexternal.length : Int) + ((th.seqSelect st.external L v true).length + 1) = 0) by omega)] at hxle
      rw [hlast] at hxle
      have key : ∃ i : Int, 1 ≤ i ∧ i ≤ ((st.newexternal ++ (th.seqSelect st.external L v true ++ [v])).length : Int) ∧
          listNth (st.newexternal ++ (th.seqSelect st.external L v true ++ [v])) i = x := by
        rw [seqlist_concat_mem]
        by_cases hxL : x ≤ L
        · left
          exact h_fl_merged w1 x hw1' x1 h1 h2 h3 (by rw [hL]; exact hxL)
        · right
          rw [seqlist_append_mem]
          by_cases hxv : x = v
          · exfalso
            have := h_pos_not_ext _ hne (by rw [hv]; exact hvpos) x1 h1 h2
            rw [hv] at this
            exact this (by rw [h3, hxv])
          · left
            exact (seqlist_sel_mem_true th.seqSelect th.seqRank hz hstep hlen hentry st.external L v x).2
              ⟨⟨x1, h1, h2, h3⟩, by omega, by omega⟩
      obtain ⟨i, a, b, c⟩ := key
      refine ⟨i, a, ?_, c⟩
      simp only [List.length_append, List.length_cons, List.length_nil] at b
      push_cast at b
      omega

@[veil]
theorem Consistent_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited) (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT
          pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub th) →
        (@pos_not_ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
            (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
            (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
            σ_sub ρ_sub th st) →
          (@neg_in_ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
              (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
              (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) →
            (@hist_pos_or_ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
                (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
                (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) →
              (@newext_empty ρ σ writer writer_dec_eq writer_inhabited (List Int)
                  (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
                  (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) →
                (@ev_evict ρ σ writer writer_dec_eq writer_inhabited (List Int)
                    (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
                    (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
                    (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                    χ_rep_lawful σ_sub ρ_sub th st) →
                  (@hist_fps ρ σ writer writer_dec_eq writer_inhabited (List Int)
                      (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
                      (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
                      (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                      χ_rep_lawful σ_sub ρ_sub th st) →
                    (@cell_dom ρ σ writer writer_dec_eq writer_inhabited (List Int)
                        (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
                        (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
                        (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                        χ_rep_lawful σ_sub ρ_sub th st) →
                      (@cell_nonzero ρ σ writer writer_dec_eq writer_inhabited (List Int)
                          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
                          (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
                          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                          χ_rep_lawful σ_sub ρ_sub th st) →
                        (@hf_nonneg ρ σ writer writer_dec_eq writer_inhabited (List Int)
                            (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
                            (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
                            (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ
                            χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                          (@a_home ρ σ writer writer_dec_eq writer_inhabited (List Int)
                              (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
                              (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
                              (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ
                              χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                            (@a_pos ρ σ writer writer_dec_eq writer_inhabited (List Int)
                                (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
                                (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
                                (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ
                                χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                              (@c_cells ρ σ writer writer_dec_eq writer_inhabited (List Int)
                                  (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
                                  (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
                                  (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum
                                  χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                (@c_flat ρ σ writer writer_dec_eq writer_inhabited (List Int)
                                    (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
                                    (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
                                    (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited
                                    pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                  (@modK_id ρ σ writer writer_dec_eq writer_inhabited (List Int)
                                      (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
                                      (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
                                      (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited
                                      pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                    (@modK_zero ρ σ writer writer_dec_eq writer_inhabited (List Int)
                                        (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
                                        (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
                                        (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited
                                        pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                      (@Consistent ρ σ writer writer_dec_eq writer_inhabited (List Int)
                                        (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
                                        (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
                                        (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited
                                        pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  obtain ⟨_,_,_,_,_,_,_,_,_,hk,hl,h2l,hfps,_⟩ := has
  have key : ∀ e : ℤ, 1 ≤ e → ∀ p, st.tableEmpty p = false → (st.tableVal p = e ∨ st.tableVal p = -e) → ∃ l, 0 ≤ l ∧ l ≤ th.capL ∧ idxOf th.tblK th.minFp th.maxFp e l = p := by
    intro e he p hp hv
    have hdom := h_cell_dom p hp
    by_cases hf1 : 1 ≤ (th.tblK - 1) / (th.maxFp - th.minFp)
    · have hpos := h_a_pos hf1 p hp
      have hv' : st.tableVal p = e := by rcases hv with h | h <;> omega
      refine ⟨0, le_refl _, hl, ?_⟩
      have := h_a_home hf1 p hp
      rw [hv'] at this
      exact this.symm
    · have hf0 : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 := by omega
      rcases h_c_cells hf0 p hp with h | ⟨h1, h2⟩
      · refine ⟨0, le_refl _, hl, ?_⟩
        rw [h_c_flat hf0, h_modK_zero]
        exact h.symm
      · refine ⟨p, by omega, by omega, ?_⟩
        rw [h_c_flat hf0, h_modK_id p h1 (by omega)]
  intro hne e he
  have he1 : 1 ≤ e := hfps e (h_hist_fps e he)
  have ha1 : absI e = e := by unfold absI; split <;> omega
  have ha2 : absI (-e) = e := by unfold absI; split <;> omega
  have hnew : ∀ i, 1 ≤ i → i ≤ (st.newexternal.length : ℤ) → listNth st.newexternal i = e → False := by
    intro i hi1 hi2 _
    rcases h_newext_empty with ⟨w, hw⟩ | hn
    · have := h_ev_evict w (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hw)))))
      rw [hne] at this
      exact Bool.noConfusion this
    · rw [hn] at hi2
      simp at hi2
      omega
  simp only [ha1, ha2]
  refine ⟨?_, ?_, ?_⟩
  · intro l hl1 hl2 hne' hv x hx1 hx2
    have := h_pos_not_ext _ hne' (by rw [hv]; omega) x hx1 hx2
    rwa [hv] at this
  · intro l _ _ hne' hv
    have := h_neg_in_ext _ hne' (by rw [hv]; omega)
    rw [hv, neg_neg] at this
    rcases this with h | ⟨i, hi1, hi2, hi3⟩
    · exact h
    · exact (hnew i hi1 hi2 hi3).elim
  · intro hno
    have h3 := h_hist_pos_or_ext e he (fun p hp hv => by
      obtain ⟨l, hl0, hlc, hidx⟩ := key e he1 p hp (Or.inl hv)
      exact hno l hl0 hlc (by rw [hidx]; exact hp) (by rw [hidx]; exact hv))
    rcases h3 with h | ⟨i, hi1, hi2, hi3⟩ | ⟨w, hw, _⟩
    · exact h
    · exact (hnew i hi1 hi2 hi3).elim
    · have := h_ev_evict w (by rcases hw with h | h
                               · exact Or.inr (Or.inr (Or.inl h))
                               · exact Or.inr (Or.inr (Or.inr (Or.inl h))))
      rw [hne] at this
      exact absurd this (by simp)

@[veil]
theorem Contains_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ] :
    ∀ (th : ρ) (st : σ),
      (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited) (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT
          pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub th) →
        (@contained_any ρ σ writer writer_dec_eq writer_inhabited (List Int)
            (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
            (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
            σ_sub ρ_sub th st) →
          (@cell_hist ρ σ writer writer_dec_eq writer_inhabited (List Int)
              (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
              (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) →
            (@ext_hist ρ σ writer writer_dec_eq writer_inhabited (List Int)
                (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
                (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) →
              (@lo_hist ρ σ writer writer_dec_eq writer_inhabited (List Int)
                  (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
                  (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) →
                (@hist_fps ρ σ writer writer_dec_eq writer_inhabited (List Int)
                    (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
                    (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
                    (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                    χ_rep_lawful σ_sub ρ_sub th st) →
                  (@ev_evict ρ σ writer writer_dec_eq writer_inhabited (List Int)
                      (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
                      (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
                      (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                      χ_rep_lawful σ_sub ρ_sub th st) →
                    (@cell_dom ρ σ writer writer_dec_eq writer_inhabited (List Int)
                        (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
                        (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
                        (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                        χ_rep_lawful σ_sub ρ_sub th st) →
                      (@cell_nonzero ρ σ writer writer_dec_eq writer_inhabited (List Int)
                          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
                          (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
                          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                          χ_rep_lawful σ_sub ρ_sub th st) →
                        (@hf_nonneg ρ σ writer writer_dec_eq writer_inhabited (List Int)
                            (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
                            (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
                            (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ
                            χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                          (@a_home ρ σ writer writer_dec_eq writer_inhabited (List Int)
                              (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
                              (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
                              (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ
                              χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                            (@a_pos ρ σ writer writer_dec_eq writer_inhabited (List Int)
                                (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
                                (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
                                (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ
                                χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                              (@c_cells ρ σ writer writer_dec_eq writer_inhabited (List Int)
                                  (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
                                  (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
                                  (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum
                                  χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                (@c_flat ρ σ writer writer_dec_eq writer_inhabited (List Int)
                                    (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
                                    (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
                                    (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited
                                    pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                  (@modK_id ρ σ writer writer_dec_eq writer_inhabited (List Int)
                                      (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
                                      (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
                                      (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited
                                      pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                    (@modK_zero ρ σ writer writer_dec_eq writer_inhabited (List Int)
                                        (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
                                        (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
                                        (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited
                                        pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                      (@Contains ρ σ writer writer_dec_eq writer_inhabited (List Int)
                                        (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
                                        (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
                                        (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited
                                        pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  obtain ⟨_,_,_,_,_,_,_,_,_,hk,hl,h2l,hfps,_⟩ := has
  have key : ∀ e : ℤ, 1 ≤ e → ∀ p, st.tableEmpty p = false → (st.tableVal p = e ∨ st.tableVal p = -e) → ∃ l, 0 ≤ l ∧ l ≤ th.capL ∧ idxOf th.tblK th.minFp th.maxFp e l = p := by
    intro e he p hp hv
    have hdom := h_cell_dom p hp
    by_cases hf1 : 1 ≤ (th.tblK - 1) / (th.maxFp - th.minFp)
    · have hpos := h_a_pos hf1 p hp
      have hv' : st.tableVal p = e := by rcases hv with h | h <;> omega
      refine ⟨0, le_refl _, hl, ?_⟩
      have := h_a_home hf1 p hp
      rw [hv'] at this
      exact this.symm
    · have hf0 : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 := by omega
      rcases h_c_cells hf0 p hp with h | ⟨h1, h2⟩
      · refine ⟨0, le_refl _, hl, ?_⟩
        rw [h_c_flat hf0, h_modK_zero]
        exact h.symm
      · refine ⟨p, by omega, by omega, ?_⟩
        rw [h_c_flat hf0, h_modK_id p h1 (by omega)]
  have abs1 : ∀ e : ℤ, 1 ≤ e → absI e = e := by
    intro e he; unfold absI; split <;> omega
  have abs2 : ∀ e : ℤ, 1 ≤ e → absI (-e) = e := by
    intro e he; unfold absI; split <;> omega
  refine ⟨?_, ?_⟩
  · intro e he
    have he1 : 1 ≤ e := hfps e (h_hist_fps e he)
    rcases h_contained_any e he with ⟨p, hp, hv⟩ | h | ⟨w, hw, _, hlo, hlow⟩
    · obtain ⟨l, hl0, hlc, hidx⟩ := key e he1 p hp hv
      left
      exact ⟨l, hl0, hlc, by rw [hidx]; exact hp, by rw [hidx]; exact hv⟩
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨⟨w, hlo, hlow⟩, by omega, ?_⟩)
      exact h_ev_evict w (by rcases hw with h | h
                             · exact Or.inr (Or.inr (Or.inl h))
                             · exact Or.inr (Or.inr (Or.inr (Or.inl h))))
  · intro e hfp hh
    have he1 : 1 ≤ e := hfps e hfp
    refine ⟨?_, ?_, ?_⟩
    · intro x _ _ hp
      constructor
      · intro hv
        have := h_cell_hist _ hp
        rw [hv, abs1 e he1, hh] at this
        exact Bool.noConfusion this
      · intro hv
        have := h_cell_hist _ hp
        rw [hv, abs2 e he1, hh] at this
        exact Bool.noConfusion this
    · intro x hx1 hx2 hv
      have := h_ext_hist e x hx1 hx2 hv
      rw [hh] at this
      exact Bool.noConfusion this
    · intro w hlo hlw hne0
      have := h_lo_hist w hlo (by rw [hlw]; exact hne0)
      rw [hlw, abs1 e he1, hh] at this
      exact Bool.noConfusion this

@[veil]
theorem Flush_Sorted (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ] :
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Flush.ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub)
        (@Sorted ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited) (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT
          pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [Sorted]
  obtain ⟨-, -, -, -, -, hz, hstep, hlen, hentry, -⟩ := has
  intro hpc
  obtain ⟨h_ext, h_new⟩ := h_Sorted
  generalize hL : (if st.newexternal = [] then (0:Int) else listNth st.newexternal ↑(List.length st.newexternal)) = L
  have hnewL : ∀ i : Int, 1 ≤ i → i ≤ (st.newexternal.length : Int) → listNth st.newexternal i ≤ L := by
    intro i h1 h2
    by_cases hn : st.newexternal = []
    · rw [hn] at h2; simp at h2; omega
    · have := seqlist_sorted_le_last st.newexternal h_new i h1 h2
      rw [← hL, if_neg hn]; exact this
  generalize hv : (st.tableVal (modK (st.ei w) th.tblK) : ℤ) = v
  by_cases hA : st.ei w ≤ th.tblK + th.capL
  swap
  · rw [if_neg hA]
    refine ⟨?_, fun i h1 h2 => by omega⟩
    by_cases hn : st.newexternal = []
    · simp only [if_pos hn]
      apply seqlist_sorted_concat_sum _ _ h_new h_ext
      intro i k h1 h2 h3 h4
      exfalso
      rw [hn] at h2; simp at h2; omega
    · simp only [if_neg hn]
      apply seqlist_sorted_concat_sum _ _ h_new
        (seqlist_sel_sorted_false th.seqSelect th.seqRank hz hstep hlen hentry st.external L 0 h_ext)
      intro i k h1 h2 h3 h4
      have hl := hnewL i h1 h2
      have := (seqlist_sel_mem_false th.seqSelect th.seqRank hz hstep hlen hentry st.external L 0
        (listNth (th.seqSelect st.external L 0 false) k)).1 ⟨k, h3, h4, rfl⟩
      obtain ⟨-, hlt⟩ := this
      omega
  · rw [if_pos hA]
    by_cases hB : st.tableEmpty (modK (st.ei w) th.tblK) = false ∧ L < v ∧
        ((st.ei w ≤ th.tblK ∧ wrappedAt th.tblK th.minFp th.maxFp v (st.ei w) = false) ∨
         (th.tblK < st.ei w ∧ wrappedAt th.tblK th.minFp th.maxFp v (st.ei w) = true))
    swap
    · rw [if_neg hB]
      exact ⟨h_ext, h_new⟩
    · rw [if_pos hB]
      obtain ⟨hne, hgt, -⟩ := hB
      refine ⟨h_ext, ?_⟩
      apply seqlist_sorted_cat_snoc _ _ _ h_new
        (seqlist_sel_sorted_true th.seqSelect th.seqRank hz hstep hlen hentry st.external L v h_ext)
      · intro k h1 h2
        have := (seqlist_sel_mem_true th.seqSelect th.seqRank hz hstep hlen hentry st.external L v
          (listNth (th.seqSelect st.external L v true) k)).1 ⟨k, h1, h2, rfl⟩
        obtain ⟨-, -, hlt⟩ := this
        exact hlt
      · intro i k h1 h2 h3 h4
        have hl := hnewL i h1 h2
        have := (seqlist_sel_mem_true th.seqSelect th.seqRank hz hstep hlen hentry st.external L v
          (listNth (th.seqSelect st.external L v true) k)).1 ⟨k, h3, h4, rfl⟩
        obtain ⟨-, hlt, -⟩ := this
        omega
      · intro i h1 h2
        have hl := hnewL i h1 h2
        omega

@[veil]
theorem Flush_contained_any (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ] :
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Flush.ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub)
        (@contained_any ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub) := by
  unveil_named [contained_any, fl_merged, ev_unique]
  obtain ⟨-, -, -, -, -, hz, hstep, hlen, hentry, -⟩ := has
  intro hpc
  have hno : ∀ w1 : writer, (st.pcOf w1 = PcNestedIns ∨ st.pcOf w1 = PcSet) → False := by
    intro w1 h1
    have hw : w = w1 := by
      apply h_ev_unique w w1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc))))
      · rcases h1 with h1 | h1
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    subst hw
    have h := pcT_EnumClass.distinct
    simp [distinctN, andN, distinctPairs] at h
    rcases h1 with h1 | h1
    · have h2 : PcNestedIns = PcFlush := h1.symm.trans hpc
      simp [h] at h2
    · have h2 : PcSet = PcFlush := h1.symm.trans hpc
      simp [h] at h2
  generalize hL : (if st.newexternal = [] then (0:Int) else listNth st.newexternal ↑(List.length st.newexternal)) = L at h_fl_merged ⊢
  generalize hv : (st.tableVal (modK (st.ei w) th.tblK) : ℤ) = v
  by_cases hA : st.ei w ≤ th.tblK + th.capL
  swap
  · rw [if_neg hA]
    generalize hT : (if st.newexternal = [] then st.external else th.seqSelect st.external L 0 false) = T
    intro e he
    rcases h_contained_any e he with hp | hext | ⟨w1, h1, -⟩
    · exact Or.inl hp
    swap
    · exact (hno w1 h1).elim
    right; left
    obtain ⟨i, h1, h2, h3⟩ := hext
    have hcover : (∃ i : Int, 1 ≤ i ∧ i ≤ (st.newexternal.length : Int) ∧ listNth st.newexternal i = e) ∨
        (∃ i : Int, 1 ≤ i ∧ i ≤ (T.length : Int) ∧ listNth T i = e) := by
      by_cases hn : st.newexternal = []
      · rw [if_pos hn] at hT
        subst hT
        exact Or.inr ⟨i, h1, h2, h3⟩
      · rw [if_neg hn] at hT
        subst hT
        by_cases hle : e ≤ L
        · exact Or.inl (h_fl_merged w e hpc i h1 h2 h3 hle)
        · right
          exact (seqlist_sel_mem_false th.seqSelect th.seqRank hz hstep hlen hentry st.external L 0 e).2
            ⟨⟨i, h1, h2, h3⟩, by omega⟩
    have := (seqlist_concat_mem st.newexternal T e).2 hcover
    obtain ⟨j, a, b, c⟩ := this
    refine ⟨j, a, ?_, c⟩
    rw [List.length_append] at b
    push_cast at b
    exact b
  · rw [if_pos hA]
    by_cases hB : st.tableEmpty (modK (st.ei w) th.tblK) = false ∧ L < v ∧
        ((st.ei w ≤ th.tblK ∧ wrappedAt th.tblK th.minFp th.maxFp v (st.ei w) = false) ∨
         (th.tblK < st.ei w ∧ wrappedAt th.tblK th.minFp th.maxFp v (st.ei w) = true))
    swap
    · rw [if_neg hB]
      intro e he
      rcases h_contained_any e he with hp | hext | ⟨w1, h1, -⟩
      · exact Or.inl hp
      · exact Or.inr (Or.inl hext)
      · exact (hno w1 h1).elim
    · rw [if_pos hB]
      intro e he
      rcases h_contained_any e he with ⟨p, hpe, h⟩ | hext | ⟨w1, h1, -⟩
      · left
        refine ⟨p, hpe, ?_⟩
        by_cases hp : modK (st.ei w) th.tblK = p
        · subst hp
          have e1 : (if modK (st.ei w) th.tblK = modK (st.ei w) th.tblK then -v else st.tableVal (modK (st.ei w) th.tblK)) = -v := if_pos rfl
          rw [e1]
          rw [hv] at h
          rcases h with h | h
          · right; rw [h]
          · left; rw [h, neg_neg]
        · simp only [if_neg hp]
          exact h
      · exact Or.inr (Or.inl hext)
      · exact (hno w1 h1).elim

@[veil]
theorem Cas_c_cnt_ahead_pos (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ] :
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Cas.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited) (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT
          pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub)
        (@c_cnt_ahead_pos ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub) := by
  unveil_named [idx_ne, c_flat, idx_below, idx_nonneg, c_ins_scan, c_cnt_ahead_pos, fp_fps, exp_nonneg, modK_zero, modK_id]
  obtain ⟨-, -, -, -, -, -, -, -, -, hk1, hl0, h2l, hfpos, -⟩ := has
  obtain ⟨hPC, hIC, hPO, hIO, hCP, hCD⟩ := pc_distinct_all (pcT := pcT)
  intro hpc anyPos anyCellVal
  have hi := h_idx_ne w
  simp only [hi, Bool.false_eq_true, false_imp_iff, if_false, true_imp_iff, if_true, ite_true, imp_self, forall_const]
  refine ⟨?_, ?_⟩ <;> split_ifs <;> intro hf w1 q k hpc1 <;> first
    | (rcases eq_or_ne w w1 with rfl | hw
       · rw [if_pos rfl] at hpc1
         exact absurd hpc1 hPC
       · rw [if_neg hw] at hpc1
         intro hq hv hlt hle hk
         rw [h_c_flat hf (st.fpOf w) (st.idxOfW w)] at hq hv ⊢
         have hfp : 1 ≤ st.fpOf w := hfpos _ (h_fp_fps w (fun e => hCP (hpc.symm.trans e)) (fun e => hCD (hpc.symm.trans e)))
         have hex := h_exp_nonneg w1 (Or.inr (Or.inl hpc1))
         have hbel := h_idx_below w (Or.inl hpc)
         have hnn := h_idx_nonneg w
         by_cases hpq : modK (st.idxOfW w) th.tblK = q
         · subst hpq
           have hk' : k < st.idxOfW w := by
             split at hk
             · omega
             · rename_i hK
               rcases eq_or_lt_of_le hnn with h0 | h1
               · exfalso; apply hK; rw [← h0, h_modK_zero]
               · rw [h_modK_id _ (by omega) (by omega)] at hk; exact hk
           have hsc := h_c_ins_scan hf w k (Or.inr (Or.inr hpc)) (by omega) hk'
           refine ⟨fun _ => hsc.1, ?_⟩
           split
           · exact hfp
           · exact hsc.2.1
         · rw [if_neg hpq] at hv
           have hh := h_c_cnt_ahead_pos hf w1 q k hpc1 (hq hpq) hv hlt hle hk
           refine ⟨fun _ => hh.1, ?_⟩
           split
           · exact hfp
           · exact hh.2)
    | (rcases eq_or_ne w w1 with rfl | hw
       · rw [if_pos rfl] at hpc1
         exact absurd hpc1 hIC
       · rw [if_neg hw] at hpc1
         intro hq hv hlt hle hk
         exact h_c_cnt_ahead_pos hf w1 q k hpc1 hq hv hlt hle hk)

@[veil]
theorem Cas_c_onsnc_ahead_pos (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ] :
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Cas.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited) (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT
          pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub)
        (@c_onsnc_ahead_pos ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub) := by
  unveil_named [idx_ne, c_flat, idx_below, idx_nonneg, c_ins_scan, c_onsnc_ahead_pos, fp_fps, exp_nonneg, modK_zero, modK_id]
  obtain ⟨-, -, -, -, -, -, -, -, -, hk1, hl0, h2l, hfpos, -⟩ := has
  obtain ⟨hPC, hIC, hPO, hIO, hCP, hCD⟩ := pc_distinct_all (pcT := pcT)
  intro hpc anyPos anyCellVal
  have hi := h_idx_ne w
  simp only [hi, Bool.false_eq_true, false_imp_iff, if_false, true_imp_iff, if_true, ite_true, imp_self, forall_const]
  refine ⟨?_, ?_⟩ <;> split_ifs <;> intro hf w1 q k hpc1 <;> first
    | (rcases eq_or_ne w w1 with rfl | hw
       · rw [if_pos rfl] at hpc1
         exact absurd hpc1 hPO
       · rw [if_neg hw] at hpc1
         intro hq hv hle hk
         rw [h_c_flat hf (st.fpOf w) (st.idxOfW w)] at hq hv ⊢
         have hfp : 1 ≤ st.fpOf w := hfpos _ (h_fp_fps w (fun e => hCP (hpc.symm.trans e)) (fun e => hCD (hpc.symm.trans e)))
         have hex := h_exp_nonneg w1 (Or.inr (Or.inr hpc1))
         have hbel := h_idx_below w (Or.inl hpc)
         have hnn := h_idx_nonneg w
         by_cases hpq : modK (st.idxOfW w) th.tblK = q
         · subst hpq
           have hk' : k < st.idxOfW w := by
             split at hk
             · omega
             · rename_i hK
               rcases eq_or_lt_of_le hnn with h0 | h1
               · exfalso; apply hK; rw [← h0, h_modK_zero]
               · rw [h_modK_id _ (by omega) (by omega)] at hk; exact hk
           have hsc := h_c_ins_scan hf w k (Or.inr (Or.inr hpc)) (by omega) hk'
           refine ⟨fun _ => hsc.1, ?_⟩
           split
           · exact hfp
           · exact hsc.2.1
         · rw [if_neg hpq] at hv
           have hh := h_c_onsnc_ahead_pos hf w1 q k hpc1 (hq hpq) hv hle hk
           refine ⟨fun _ => hh.1, ?_⟩
           split
           · exact hfp
           · exact hh.2)
    | (rcases eq_or_ne w w1 with rfl | hw
       · rw [if_pos rfl] at hpc1
         exact absurd hpc1 hIO
       · rw [if_neg hw] at hpc1
         intro hq hv hle hk
         exact h_c_onsnc_ahead_pos hf w1 q k hpc1 hq hv hle hk)

@[veil]
theorem Flush_hist_pos_or_ext (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ] :
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Flush.ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub)
        (@hist_pos_or_ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub) := by
  unveil_named [hist_pos_or_ext, ev_unique, fl_merged]
  obtain ⟨-, -, -, -, -, hz, hstep, hlen, hentry, -⟩ := has
  intro hpc
  have hno : ∀ w1 : writer, (st.pcOf w1 = PcNestedIns ∨ st.pcOf w1 = PcSet) → False := by
    intro w1 h1
    have hw : w = w1 := by
      apply h_ev_unique w w1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc))))
      · rcases h1 with h1 | h1
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    subst hw
    have h := pcT_EnumClass.distinct
    simp [distinctN, andN, distinctPairs] at h
    rcases h1 with h1 | h1
    · have h2 : PcNestedIns = PcFlush := h1.symm.trans hpc
      simp [h] at h2
    · have h2 : PcSet = PcFlush := h1.symm.trans hpc
      simp [h] at h2
  generalize hL : (if st.newexternal = [] then (0:Int) else listNth st.newexternal ↑(List.length st.newexternal)) = L at h_fl_merged ⊢
  generalize hv : (st.tableVal (modK (st.ei w) th.tblK) : ℤ) = v
  by_cases hA : st.ei w ≤ th.tblK + th.capL
  swap
  · rw [if_neg hA]
    generalize hT : (if st.newexternal = [] then st.external else th.seqSelect st.external L 0 false) = T
    intro e he hnone
    rcases h_hist_pos_or_ext e he hnone with hext | hnew | ⟨w1, h1, -⟩
    swap
    · left
      have := (seqlist_concat_mem st.newexternal T e).2 (Or.inl hnew)
      obtain ⟨j, a, b, c⟩ := this
      refine ⟨j, a, ?_, c⟩
      rw [List.length_append] at b
      push_cast at b
      exact b
    swap
    · exact (hno w1 h1).elim
    left
    obtain ⟨i, h1, h2, h3⟩ := hext
    have hcover : (∃ i : Int, 1 ≤ i ∧ i ≤ (st.newexternal.length : Int) ∧ listNth st.newexternal i = e) ∨
        (∃ i : Int, 1 ≤ i ∧ i ≤ (T.length : Int) ∧ listNth T i = e) := by
      by_cases hn : st.newexternal = []
      · rw [if_pos hn] at hT
        subst hT
        exact Or.inr ⟨i, h1, h2, h3⟩
      · rw [if_neg hn] at hT
        subst hT
        by_cases hle : e ≤ L
        · exact Or.inl (h_fl_merged w e hpc i h1 h2 h3 hle)
        · right
          exact (seqlist_sel_mem_false th.seqSelect th.seqRank hz hstep hlen hentry st.external L 0 e).2
            ⟨⟨i, h1, h2, h3⟩, by omega⟩
    have := (seqlist_concat_mem st.newexternal T e).2 hcover
    obtain ⟨j, a, b, c⟩ := this
    refine ⟨j, a, ?_, c⟩
    rw [List.length_append] at b
    push_cast at b
    exact b
  · rw [if_pos hA]
    by_cases hB : st.tableEmpty (modK (st.ei w) th.tblK) = false ∧ L < v ∧
        ((st.ei w ≤ th.tblK ∧ wrappedAt th.tblK th.minFp th.maxFp v (st.ei w) = false) ∨
         (th.tblK < st.ei w ∧ wrappedAt th.tblK th.minFp th.maxFp v (st.ei w) = true))
    swap
    · rw [if_neg hB]
      intro e he hnone
      rcases h_hist_pos_or_ext e he hnone with hext | hnew | ⟨w1, h1, -⟩
      · exact Or.inl hext
      · exact Or.inr (Or.inl hnew)
      · exact (hno w1 h1).elim
    · rw [if_pos hB]
      intro e he hnone
      have key : (∃ i : Int, 1 ≤ i ∧ i ≤ (st.external.length : Int) ∧ listNth st.external i = e) ∨
          (∃ i : Int, 1 ≤ i ∧ i ≤ ((st.newexternal ++ (th.seqSelect st.external L v true ++ [v])).length : Int) ∧
            listNth (st.newexternal ++ (th.seqSelect st.external L v true ++ [v])) i = e) := by
        by_cases hev : e = v
        · right
          exact (seqlist_concat_mem _ _ e).2 (Or.inr ((seqlist_append_mem _ v e).2 (Or.inr hev)))
        · have hpre : ∀ p : Int, st.tableEmpty p = false → ¬ st.tableVal p = e := by
            intro p hp
            by_cases hpp : modK (st.ei w) th.tblK = p
            · subst hpp
              intro h
              exact hev (h.symm.trans hv)
            · have := hnone p hp
              simp only [if_neg hpp] at this
              exact this
          rcases h_hist_pos_or_ext e he hpre with hext | hnew | ⟨w1, h1, -⟩
          · exact Or.inl hext
          · right
            exact (seqlist_concat_mem _ _ e).2 (Or.inl hnew)
          · exact (hno w1 h1).elim
      rcases key with hk | hk
      · exact Or.inl hk
      · right; left
        obtain ⟨j, a, b, c⟩ := hk
        refine ⟨j, a, ?_, c⟩
        simp only [List.length_append, List.length_singleton] at b
        push_cast at b
        exact b

@[veil]
theorem Flush_neg_in_ext (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ] :
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Flush.ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub)
        (@neg_in_ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub) := by
  unveil_named [neg_in_ext, fl_merged]
  obtain ⟨-, -, -, -, -, hz, hstep, hlen, hentry, -⟩ := has
  intro hpc
  generalize hL : (if st.newexternal = [] then (0:Int) else listNth st.newexternal ↑(List.length st.newexternal)) = L at h_fl_merged ⊢
  generalize hv : (st.tableVal (modK (st.ei w) th.tblK) : ℤ) = v
  by_cases hA : st.ei w ≤ th.tblK + th.capL
  swap
  · rw [if_neg hA]
    generalize hT : (if st.newexternal = [] then st.external else th.seqSelect st.external L 0 false) = T
    intro p hp hneg
    rcases h_neg_in_ext p hp hneg with hext | hnew
    swap
    · left
      have := (seqlist_concat_mem st.newexternal T (-st.tableVal p)).2 (Or.inl hnew)
      obtain ⟨j, a, b, c⟩ := this
      refine ⟨j, a, ?_, c⟩
      rw [List.length_append] at b
      push_cast at b
      exact b
    left
    obtain ⟨i, h1, h2, h3⟩ := hext
    have hcover : (∃ i : Int, 1 ≤ i ∧ i ≤ (st.newexternal.length : Int) ∧ listNth st.newexternal i = -st.tableVal p) ∨
        (∃ i : Int, 1 ≤ i ∧ i ≤ (T.length : Int) ∧ listNth T i = -st.tableVal p) := by
      by_cases hn : st.newexternal = []
      · rw [if_pos hn] at hT
        subst hT
        exact Or.inr ⟨i, h1, h2, h3⟩
      · rw [if_neg hn] at hT
        subst hT
        by_cases hle : -st.tableVal p ≤ L
        · exact Or.inl (h_fl_merged w _ hpc i h1 h2 h3 hle)
        · right
          have hle' : L < listNth st.external i := by rw [h3]; exact not_le.mp hle
          exact (seqlist_sel_mem_false th.seqSelect th.seqRank hz hstep hlen hentry st.external L 0 _).2
            ⟨⟨i, h1, h2, h3⟩, by rw [← h3]; exact hle'⟩
    have := (seqlist_concat_mem st.newexternal T _).2 hcover
    obtain ⟨j, a, b, c⟩ := this
    refine ⟨j, a, ?_, c⟩
    rw [List.length_append] at b
    push_cast at b
    exact b
  · rw [if_pos hA]
    by_cases hB : st.tableEmpty (modK (st.ei w) th.tblK) = false ∧ L < v ∧
        ((st.ei w ≤ th.tblK ∧ wrappedAt th.tblK th.minFp th.maxFp v (st.ei w) = false) ∨
         (th.tblK < st.ei w ∧ wrappedAt th.tblK th.minFp th.maxFp v (st.ei w) = true))
    swap
    · rw [if_neg hB]
      exact h_neg_in_ext
    · rw [if_pos hB]
      intro p hp hneg
      have key : (∃ i : Int, 1 ≤ i ∧ i ≤ (st.external.length : Int) ∧
            listNth st.external i = -if modK (st.ei w) th.tblK = p then -v else st.tableVal p) ∨
          (∃ i : Int, 1 ≤ i ∧ i ≤ ((st.newexternal ++ (th.seqSelect st.external L v true ++ [v])).length : Int) ∧
            listNth (st.newexternal ++ (th.seqSelect st.external L v true ++ [v])) i =
              -if modK (st.ei w) th.tblK = p then -v else st.tableVal p) := by
        by_cases hpp : modK (st.ei w) th.tblK = p
        · right
          simp only [if_pos hpp]
          refine (seqlist_concat_mem _ _ _).2 (Or.inr ((seqlist_append_mem _ v _).2 (Or.inr ?_)))
          rw [neg_neg]
        · simp only [if_neg hpp] at hneg ⊢
          rcases h_neg_in_ext p hp hneg with hext | hnew
          · exact Or.inl hext
          · right
            exact (seqlist_concat_mem _ _ _).2 (Or.inl hnew)
      rcases key with hk | hk
      · exact Or.inl hk
      · right
        obtain ⟨j, a, b, c⟩ := hk
        refine ⟨j, a, ?_, c⟩
        simp only [List.length_append, List.length_singleton] at b
        push_cast at b
        exact b

@[veil]
theorem Flush_pos_not_ext (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ] :
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Flush.ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub)
        (@pos_not_ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub) := by
  unveil_named [pos_not_ext, pos_not_newext, newext_hist, hist_fps]
  obtain ⟨-, -, -, -, -, hz, hstep, hlen, hentry, -, -, -, hfpos, -⟩ := has
  intro hpc
  generalize hL : (if st.newexternal = [] then (0:Int) else listNth st.newexternal ↑(List.length st.newexternal)) = L
  have hL0 : 0 ≤ L := by
    by_cases hn : st.newexternal = []
    · simp [hn] at hL; omega
    · simp [hn] at hL
      have hl : 1 ≤ ((List.length st.newexternal : Nat) : Int) := by
        have := List.length_pos_iff.mpr hn
        omega
      have := h_hist_fps _ (h_newext_hist _ _ hl (le_refl _) hL)
      have := hfpos _ this
      omega
  generalize hv : (st.tableVal (modK (st.ei w) th.tblK) : ℤ) = v
  by_cases hA : st.ei w ≤ th.tblK + th.capL
  swap
  · rw [if_neg hA]
    generalize hT : (if st.newexternal = [] then st.external else th.seqSelect st.external L 0 false) = T
    intro p hp hpos x h1 h2 h3
    obtain ⟨hx⟩ : Nonempty (∃ i : Int, 1 ≤ i ∧ i ≤ ((st.newexternal ++ T).length : Int) ∧ listNth (st.newexternal ++ T) i = st.tableVal p) :=
      ⟨⟨x, h1, by rw [List.length_append]; push_cast; exact h2, h3⟩⟩
    rcases (seqlist_concat_mem st.newexternal T _).1 hx with ⟨i, a, b, c⟩ | ⟨i, a, b, c⟩
    · exact h_pos_not_newext p hp hpos i a b c
    · by_cases hn : st.newexternal = []
      · rw [if_pos hn] at hT
        subst hT
        exact h_pos_not_ext p hp hpos i a b c
      · rw [if_neg hn] at hT
        subst hT
        have := (seqlist_sel_mem_false th.seqSelect th.seqRank hz hstep hlen hentry st.external L 0 _).1 ⟨i, a, b, c⟩
        obtain ⟨⟨j, a', b', c'⟩, -⟩ := this
        exact h_pos_not_ext p hp hpos j a' b' c'
  · rw [if_pos hA]
    by_cases hB : st.tableEmpty (modK (st.ei w) th.tblK) = false ∧ L < v ∧
        ((st.ei w ≤ th.tblK ∧ wrappedAt th.tblK th.minFp th.maxFp v (st.ei w) = false) ∨
         (th.tblK < st.ei w ∧ wrappedAt th.tblK th.minFp th.maxFp v (st.ei w) = true))
    swap
    · rw [if_neg hB]
      exact h_pos_not_ext
    · rw [if_pos hB]
      intro p hp hpos x h1 h2
      by_cases hpp : modK (st.ei w) th.tblK = p
      · exfalso
        simp only [if_pos hpp] at hpos
        obtain ⟨-, hgt, -⟩ := hB
        omega
      · simp only [if_neg hpp] at hpos ⊢
        exact h_pos_not_ext p hp hpos x h1 h2

@[veil]
theorem Cas_c_prefix (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ] :
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Cas.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited) (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT
          pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub)
        (@c_prefix ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub) := by
  unveil_named [idx_ne, c_flat, idx_below, idx_nonneg, c_ins_scan, modK_zero, modK_id, c_prefix]
  obtain ⟨-, -, -, -, -, -, -, -, -, hk1, hl0, h2l, hfpos, -⟩ := has
  intro hpc anyPos anyCellVal
  have hi := h_idx_ne w
  simp only [hi, Bool.false_eq_true, false_imp_iff, if_false, true_imp_iff, if_true, ite_true, imp_self, forall_const]
  have hnn := h_idx_nonneg w
  have hbel := h_idx_below w (Or.inl hpc)
  refine ⟨?_, ?_⟩ <;> split_ifs <;> intro hf p q hp hpq hq <;> first
    | (intro hqe hne
       rw [h_c_flat hf (st.fpOf w) (st.idxOfW w)] at hqe hne
       by_cases hPq : modK (st.idxOfW w) th.tblK = q
       · have hi1 : st.idxOfW w = q := by
           rcases eq_or_lt_of_le hnn with h0 | h1
           · exfalso
             rw [← h0, h_modK_zero] at hPq
             omega
           · rw [h_modK_id _ (by omega) (by omega)] at hPq
             exact hPq
         have hsc := h_c_ins_scan hf w p (Or.inr (Or.inr hpc)) (by omega) (lt_of_lt_of_eq hpq hi1.symm)
         rw [h_modK_id _ (by omega) (by omega)] at hsc
         exact hsc.1
       · exact h_c_prefix hf p q hp hpq hq (hqe hPq))
    | (intro hqe
       exact h_c_prefix hf p q hp hpq hq hqe)

@[veil]
theorem Flush_pos_not_newext (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ] :
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Flush.ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub)
        (@pos_not_newext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub) := by
  unveil_named [pos_not_ext, pos_not_newext, nodup_free, ev_unique, newext_hist, hist_fps]
  obtain ⟨-, -, -, -, -, hz, hstep, hlen, hentry, -, -, -, hfpos, -⟩ := has
  intro hpc
  have hno : ∀ w1 : writer, (st.pcOf w1 = PcNestedIns ∨ st.pcOf w1 = PcSet) → False := by
    intro w1 h1
    have hw : w = w1 := by
      apply h_ev_unique w w1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc))))
      · rcases h1 with h1 | h1
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    subst hw
    have h := pcT_EnumClass.distinct
    simp [distinctN, andN, distinctPairs] at h
    rcases h1 with h1 | h1
    · have h2 : PcNestedIns = PcFlush := h1.symm.trans hpc
      simp [h] at h2
    · have h2 : PcSet = PcFlush := h1.symm.trans hpc
      simp [h] at h2
  generalize hL : (if st.newexternal = [] then (0:Int) else listNth st.newexternal ↑(List.length st.newexternal)) = L
  have hL0 : 0 ≤ L := by
    by_cases hn : st.newexternal = []
    · simp [hn] at hL; omega
    · simp [hn] at hL
      have hl : 1 ≤ ((List.length st.newexternal : Nat) : Int) := by
        have := List.length_pos_iff.mpr hn
        omega
      have := h_hist_fps _ (h_newext_hist _ _ hl (le_refl _) hL)
      have := hfpos _ this
      omega
  generalize hv : (st.tableVal (modK (st.ei w) th.tblK) : ℤ) = v
  by_cases hA : st.ei w ≤ th.tblK + th.capL
  swap
  · rw [if_neg hA]
    intro p hp hpos x h1 h2
    exfalso
    omega
  · rw [if_pos hA]
    by_cases hB : st.tableEmpty (modK (st.ei w) th.tblK) = false ∧ L < v ∧
        ((st.ei w ≤ th.tblK ∧ wrappedAt th.tblK th.minFp th.maxFp v (st.ei w) = false) ∨
         (th.tblK < st.ei w ∧ wrappedAt th.tblK th.minFp th.maxFp v (st.ei w) = true))
    swap
    · rw [if_neg hB]
      exact h_pos_not_newext
    · rw [if_pos hB]
      intro p hp hpos x h1 h2
      by_cases hpp : modK (st.ei w) th.tblK = p
      · exfalso
        simp only [if_pos hpp] at hpos
        obtain ⟨-, hgt, -⟩ := hB
        omega
      · simp only [if_neg hpp] at hpos ⊢
        obtain ⟨hne, hgt, -⟩ := hB
        intro hx3
        have hmem : ∃ i : Int, 1 ≤ i ∧ i ≤ ((st.newexternal ++ (th.seqSelect st.external L v true ++ [v])).length : Int) ∧
            listNth (st.newexternal ++ (th.seqSelect st.external L v true ++ [v])) i = st.tableVal p :=
          ⟨x, h1, by simp only [List.length_append, List.length_singleton]; push_cast; omega, hx3⟩
        rw [seqlist_concat_mem] at hmem
        rcases hmem with ⟨i, a, b, c⟩ | hm
        · exact h_pos_not_newext p hp hpos i a b c
        · rw [seqlist_append_mem] at hm
          rcases hm with hm | hm
          · obtain ⟨⟨j, a, b, c⟩, -, -⟩ := (seqlist_sel_mem_true th.seqSelect th.seqRank hz hstep hlen hentry st.external L v _).1 hm
            exact h_pos_not_ext p hp hpos j a b c
          · rcases h_nodup_free with ⟨w1, hw1, -⟩ | hn
            · exact hno w1 hw1
            · exact hpp (hn _ _ hne hp (by rw [hv, hm]))

@[veil]
theorem Cntns_c_onsnc_ahead (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ] :
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Cntns.ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub)
        (@c_onsnc_ahead ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub) := by
  unveil_named [idx_ne, exp_ne, c_flat, c_cells, b_empty, c_cnt_ahead, c_onsnc_ahead]
  obtain ⟨-, -, -, -, -, -, -, -, -, hk1, hl0, h2l, hfpos, -⟩ := has
  have hPO := (pc_distinct_all (pcT := pcT)).2.2.1
  have hCO := pc_cntns_ne_onsnc (pcT := pcT)
  intro hpc
  have hi := h_idx_ne w
  have he := h_exp_ne w (Or.inr (Or.inl hpc))
  simp only [hi, he, Bool.false_eq_true, false_imp_iff, if_false, true_imp_iff, if_true, ite_true, imp_self, forall_const, or_self, ite_false, if_neg, true_and]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> split_ifs <;> intro hf w1 q <;> first
    | (intro hpc1 hq hv
       rcases eq_or_ne w w1 with rfl | hw
       · rw [if_pos rfl] at hpc1
         first | exact absurd hpc1 hPO | exact absurd hpc1 hCO
       · rw [if_neg hw] at hpc1
         try rw [if_neg hw]
         exact h_c_onsnc_ahead hf w1 q hpc1 hq hv)
    | (intro hpc1 hq hv
       rcases eq_or_ne w w1 with rfl | hw
       · rw [if_pos rfl]
         exact minI_le_aux _ _ _ (h_c_cnt_ahead hf w q hpc hq hv)
       · rw [if_neg hw]
         exact h_c_onsnc_ahead hf w1 q (hpc1 hw) hq hv)
    | (intro hpc1 hq hv
       have hcap : q = th.tblK → 0 < th.capL := fun _ => by
         rcases eq_or_lt_of_le hl0 with h0 | h0
         · exact absurd (h_b_empty h0.symm q) (by rw [hq]; simp)
         · exact h0
       rcases eq_or_ne w w1 with rfl | hw
       · have hge : th.capL ≤ st.idxOfW w := not_lt.mp ‹¬ st.idxOfW w < th.capL›
         exact h_c_cnt_ahead hf w q hpc hq hv (lt_of_lt_of_le (probe_lt_aux _ _ q _ (h_c_cells hf q hq) hcap) hge)
       · exact h_c_onsnc_ahead hf w1 q (hpc1 hw) hq hv)

@[veil]
theorem Cntns_c_onsnc_ahead_pos (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
    [writer_inhabited : Inhabited.{1} writer] (pcT : Type) [pcT_dec_eq : DecidableEq.{1} pcT]
    [pcT_inhabited : Inhabited.{1} pcT] [pcT_Enum : @pcT_EnumClass pcT] (χ : State.Label → Type)
    [χ_rep :
      ∀ __veil_f,
        Veil.FieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f)]
    [χ_rep_lawful :
      ∀ __veil_f,
        Veil.LawfulFieldRepresentation (State.Label.toDomain writer (List Int) pcT __veil_f)
          (State.Label.toCodomain writer (List Int) pcT __veil_f) (χ __veil_f) (χ_rep __veil_f)]
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ] :
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@Cntns.ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub)
        (@c_onsnc_ahead_pos ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v1.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v1.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v1.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub) := by
  unveil_named [idx_ne, exp_ne, idx_nonneg, c_flat, c_cells, b_empty, modK_zero, modK_id, c_prefix, c_prefix_K, c_cnt_ahead, c_cnt_ahead_pos, c_onsnc_ahead_pos]
  obtain ⟨-, -, -, -, -, -, -, -, -, hk1, hl0, h2l, hfpos, -⟩ := has
  have hPO := (pc_distinct_all (pcT := pcT)).2.2.1
  have hCO := pc_cntns_ne_onsnc (pcT := pcT)
  intro hpc
  have hi := h_idx_ne w
  have he := h_exp_ne w (Or.inr (Or.inl hpc))
  simp only [hi, he, Bool.false_eq_true, false_imp_iff, if_false, true_imp_iff, if_true, ite_true, imp_self, forall_const, or_self, ite_false, if_neg, true_and]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> split_ifs <;> intro hf w1 q k <;> first
    | (intro hpc1 hq hv hle hk
       rcases eq_or_ne w w1 with rfl | hw
       · rw [if_pos rfl] at hpc1
         first | exact absurd hpc1 hPO | exact absurd hpc1 hCO
       · rw [if_neg hw] at hpc1
         try rw [if_neg hw] at hle
         exact h_c_onsnc_ahead_pos hf w1 q k hpc1 hq hv hle hk)
    | (intro hpc1 hq hv hle hk
       rcases eq_or_ne w w1 with rfl | hw
       · rw [if_pos rfl] at hle
         exact pos_a _ _ _ _ k hle hk (h_c_cnt_ahead hf w q hpc hq hv)
           (fun hlt hle' hk' => h_c_cnt_ahead_pos hf w q k hpc hq hv hlt hle' hk')
           (fun hge => ge_contra (fun p => st.tableEmpty p) th.tblK th.capL (st.idxOfW w) q _ h2l hl0
             (h_idx_nonneg w) ‹st.idxOfW w < th.capL› h_modK_zero h_modK_id (h_c_cells hf q hq) hq
             (by show st.tableEmpty (modK (st.idxOfW w) th.tblK) = true
                 rw [← h_c_flat hf (st.fpOf w) (st.idxOfW w)]; assumption)
             (h_c_prefix hf) (h_c_prefix_K hf) hge)
       · rw [if_neg hw] at hle
         exact h_c_onsnc_ahead_pos hf w1 q k (hpc1 hw) hq hv hle hk)
    | (intro hpc1 hq hv hle hk
       have hcap : q = th.tblK → 0 < th.capL := fun _ => by
         rcases eq_or_lt_of_le hl0 with h0 | h0
         · exact absurd (h_b_empty h0.symm q) (by rw [hq]; simp)
         · exact h0
       rcases eq_or_ne w w1 with rfl | hw
       · have hge : th.capL ≤ st.idxOfW w := not_lt.mp ‹¬ st.idxOfW w < th.capL›
         exact h_c_cnt_ahead_pos hf w q k hpc hq hv (lt_of_lt_of_le (probe_lt_aux _ _ q _ (h_c_cells hf q hq) hcap) hge) hle hk
       · exact h_c_onsnc_ahead_pos hf w1 q k (hpc1 hw) hq hv hle hk)
end InVeilProofs

#shrink_vc_premises "results/TLAPS-Bench/proofs/openaddressing-chain/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end OpenAddress_v1
