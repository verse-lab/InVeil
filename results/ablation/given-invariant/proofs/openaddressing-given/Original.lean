import VeilRefinement.Frontend
import VeilRefinement.TLA
import VeilRefinement.TLA.FinSet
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

/-! Translation of OpenAddressingModel.tla / OpenAddressingDefs.tla.

The translation follows TLA+'s finite functions and integer arithmetic;
SMT acceptance is not a criterion.

Sequences are an extensional sort with integer lengths and 1-based reads.
SelectSeq is specified by the integer rank of each retained input position,
so it preserves order and duplicates without a higher-order filter. Arithmetic,
table positions and fingerprints are integers; executable bounds belong in a
separate testing interpretation. -/

/-! ### Pure helpers transcribed from `OpenAddressingModel.tla` -/

/-- `mod(i, len) == IF i % len = 0 THEN len ELSE (i % len)` -/
private def modK (i len : Int) : Int := if i % len = 0 then len else i % len

/-- `rescale(k, maxF, minF, fp, p)` composed with `idx(fp, p)`. -/
private def idxOf (kk minF maxF fp p : Int) : Int :=
  modK ((((kk - 1) / (maxF - minF)) * (fp - minF + 1)) + p) kk

/-- `wrapped(fp, pos) == idx(fp, 0) > mod(pos, K)` -/
private def wrappedAt (kk minF maxF fp pos : Int) : Bool :=
  (if idxOf kk minF maxF fp 0 > modK pos kk then true else false)

/-- `minimum(a, b)` -/
private def minI (a b : Int) : Int := if a < b then a else b

/-- `abs(number)` -/
private def absI (a : Int) : Int := if a < 0 then -a else a

veil module OpenAddress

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

-- lemma module oa_arith
section
theorem oa_modK_range (i len : Int) (h : 1 ≤ len) : 1 ≤ modK i len ∧ modK i len ≤ len := by
  unfold modK
  split_ifs with h0
  · omega
  · have h1 := Int.emod_nonneg i (by omega : len ≠ 0)
    have h2 := Int.emod_lt_of_pos i (by omega : 0 < len)
    omega

theorem oa_idxOf_range (kk a b c d : Int) (h : 1 ≤ kk) :
    1 ≤ idxOf kk a b c d ∧ idxOf kk a b c d ≤ kk := by
  unfold idxOf
  exact oa_modK_range _ _ h

theorem oa_idxOf_regC (kk minF maxF fp p : Int) (h : (kk - 1) / (maxF - minF) = 0) :
    idxOf kk minF maxF fp p = modK p kk := by
  unfold idxOf
  rw [h]; simp

theorem oa_modK_of_lt (i len : Int) (h1 : 1 ≤ i) (h2 : i < len) : modK i len = i := by
  unfold modK
  have : i % len = i := Int.emod_eq_of_lt (by omega) h2
  rw [this]; simp; omega

theorem oa_modK_zero (len : Int) : modK 0 len = len := by
  unfold modK; simp

theorem oa_modK_inj (i j len : Int) (hi : 0 ≤ i) (hil : i < len) (hj : 0 ≤ j) (hjl : j < len)
    (h : modK i len = modK j len) : i = j := by
  unfold modK at h
  rw [Int.emod_eq_of_lt hi hil, Int.emod_eq_of_lt hj hjl] at h
  split_ifs at h <;> omega

theorem oa_modK_succ (i len : Int) (h : 1 ≤ len) :
    (modK (i + 1) len = modK i len + 1 ∧ modK i len < len) ∨ (modK i len = len ∧ modK (i + 1) len = 1) := by
  unfold modK
  have h1 := Int.emod_nonneg i (by omega : len ≠ 0)
  have h2 := Int.emod_lt_of_pos i (by omega : 0 < len)
  have hdiv := Int.emod_add_mul_ediv i len
  have hrep : i + 1 = (i % len + 1) + len * (i / len) := by omega
  have hmod : (i + 1) % len = (i % len + 1) % len := by
    rw [hrep, Int.add_mul_emod_self_left]
  by_cases hlast : i % len + 1 < len
  · have : (i % len + 1) % len = i % len + 1 := Int.emod_eq_of_lt (by omega) hlast
    rw [hmod, this]
    split_ifs <;> omega
  · have heq : i % len + 1 = len := by omega
    have : (i % len + 1) % len = 0 := by rw [heq]; exact Int.emod_self
    rw [hmod, this]
    by_cases hl1 : len = 1
    · subst hl1; simp
    · split_ifs <;> omega

theorem oa_modK_succ_ne (i len : Int) (h : 2 ≤ len) : modK i len ≠ modK (i + 1) len := by
  rcases oa_modK_succ i len (by omega) with ⟨h1, _⟩ | ⟨h1, h2⟩ <;> omega

theorem oa_absI_of_nonneg (a : Int) (h : 0 ≤ a) : absI a = a := by
  unfold absI; split_ifs <;> omega

theorem oa_absI_neg (a : Int) : absI (-a) = absI a := by
  unfold absI; split_ifs <;> omega

theorem oa_absI_cases (a : Int) : absI a = a ∨ absI a = -a := by
  unfold absI; split_ifs <;> omega

theorem oa_minI_le_left (a b : Int) : minI a b ≤ a := by
  unfold minI; split_ifs <;> omega

theorem oa_minI_le_right (a b : Int) : minI a b ≤ b := by
  unfold minI; split_ifs <;> omega

theorem oa_minI_cases (a b : Int) : minI a b = a ∨ minI a b = b := by
  unfold minI; split_ifs <;> omega
end

-- lemma module oa_regime
section
theorem oa_regime_B (K minF maxF L : Int) (hK : 1 ≤ K) (hmm : minF ≤ maxF) (hL : 0 ≤ L)
    (h : ¬((K - 1) / (maxF - minF) = 0 ∨ L = 0)) : (K - 1) / (maxF - minF) ≥ 1 ∧ L ≥ 1 := by
  have hq : 0 ≤ (K - 1) / (maxF - minF) := Int.ediv_nonneg (by omega) (by omega)
  omega

theorem oa_absI_mul_neg_one (a : Int) : absI (a * -1) = absI a := by
  unfold absI; split_ifs <;> omega

theorem oa_home_inj (kk minF maxF x y : Int) (hk : 1 ≤ kk) (hD : minF < maxF)
    (hQ : 1 ≤ (kk - 1) / (maxF - minF))
    (hx1 : minF ≤ x) (hx2 : x ≤ maxF) (hy1 : minF ≤ y) (hy2 : y ≤ maxF)
    (h : idxOf kk minF maxF x 0 = idxOf kk minF maxF y 0) : x = y := by
  unfold idxOf at h
  simp only [Int.add_zero] at h
  generalize hQdef : (kk - 1) / (maxF - minF) = Q at *
  have hQD : Q * (maxF - minF) ≤ kk - 1 := by
    rw [← hQdef]; exact Int.ediv_mul_le (kk - 1) (by omega)
  have hQk : Q ≤ Q * (maxF - minF) := by
    have := Int.mul_le_mul_of_nonneg_left (show (1:Int) ≤ maxF - minF by omega) (by omega : (0:Int) ≤ Q)
    simpa using this
  have ha1 : Q ≤ Q * (x - minF + 1) := by
    have := Int.mul_le_mul_of_nonneg_left (show (1:Int) ≤ x - minF + 1 by omega) (by omega : (0:Int) ≤ Q)
    simpa using this
  have e : Q * ((maxF - minF) + 1) = Q * (maxF - minF) + Q := by rw [Int.mul_add, Int.mul_one]
  have ha2 : Q * (x - minF + 1) ≤ Q * (maxF - minF) + Q := by
    have h1 := Int.mul_le_mul_of_nonneg_left (show x - minF + 1 ≤ (maxF - minF) + 1 by omega) (by omega : (0:Int) ≤ Q)
    omega
  have hb1 : Q ≤ Q * (y - minF + 1) := by
    have := Int.mul_le_mul_of_nonneg_left (show (1:Int) ≤ y - minF + 1 by omega) (by omega : (0:Int) ≤ Q)
    simpa using this
  have hb2 : Q * (y - minF + 1) ≤ Q * (maxF - minF) + Q := by
    have h1 := Int.mul_le_mul_of_nonneg_left (show y - minF + 1 ≤ (maxF - minF) + 1 by omega) (by omega : (0:Int) ≤ Q)
    omega
  have hm : ∀ a, 1 ≤ a → a ≤ 2 * kk - 1 → (modK a kk = a ∧ a ≤ kk) ∨ (modK a kk = a - kk ∧ kk < a) := by
    intro a h1 h2
    unfold modK
    by_cases hak : a < kk
    · rw [Int.emod_eq_of_lt (by omega) hak]; left; split_ifs <;> omega
    · by_cases hak2 : a = kk
      · subst hak2; simp
      · have e1 : a % kk = a - kk := by
          have h3 : (a - kk) % kk = a - kk := Int.emod_eq_of_lt (by omega) (by omega)
          have h4 : (a - kk + kk * 1) % kk = (a - kk) % kk := Int.add_mul_emod_self_left (a - kk) kk 1
          have h5 : a - kk + kk * 1 = a := by omega
          rw [h5] at h4
          rw [h4, h3]
        rw [e1]; right; split_ifs <;> omega
  generalize hA : Q * (x - minF + 1) = A at *
  generalize hB : Q * (y - minF + 1) = B at *
  generalize hC : Q * (maxF - minF) = C at *
  have hxa := hm A (by omega) (by omega)
  have hyb := hm B (by omega) (by omega)
  have hab : A = B := by
    rcases hxa with ⟨e1, l1⟩ | ⟨e1, l1⟩ <;> rcases hyb with ⟨e2, l2⟩ | ⟨e2, l2⟩ <;> omega
  rw [← hA, ← hB] at hab
  have := Int.eq_of_mul_eq_mul_left (by omega : Q ≠ 0) hab
  omega
end

-- lemma module oa_wc
section
theorem oa_wc_frame {writer : Type} (idx : writer → Int) (P Q : writer → Prop) (c : Int)
    (hPQ : ∀ w, Q w ↔ P w)
    (h : ∀ s : Finset Nat, (∀ k : Nat, k ∈ s ↔ ∃ w, idx w = (k : Int) ∧ P w) → c = (s.card : Int)) :
    ∀ s : Finset Nat, (∀ k : Nat, k ∈ s ↔ ∃ w, idx w = (k : Int) ∧ Q w) → c = (s.card : Int) := by
  intro s hs
  apply h s
  intro k
  rw [hs k]
  constructor
  · rintro ⟨w, h1, h2⟩; exact ⟨w, h1, (hPQ w).mp h2⟩
  · rintro ⟨w, h1, h2⟩; exact ⟨w, h1, (hPQ w).mpr h2⟩

theorem oa_wc_add {writer : Type} (idx : writer → Int) (P Q : writer → Prop) (c : Int) (w0 : writer)
    (hinj : ∀ a b, idx a = idx b → a = b) (hnn : ∀ a, 0 ≤ idx a)
    (hP0 : ¬ P w0) (hQ0 : Q w0) (hPQ : ∀ w, w ≠ w0 → (Q w ↔ P w))
    (h : ∀ s : Finset Nat, (∀ k : Nat, k ∈ s ↔ ∃ w, idx w = (k : Int) ∧ P w) → c = (s.card : Int)) :
    ∀ s : Finset Nat, (∀ k : Nat, k ∈ s ↔ ∃ w, idx w = (k : Int) ∧ Q w) → c + 1 = (s.card : Int) := by
  intro s hs
  have hk0 : idx w0 = ((idx w0).toNat : Int) := (Int.toNat_of_nonneg (hnn w0)).symm
  have hmem : (idx w0).toNat ∈ s := (hs _).mpr ⟨w0, hk0, hQ0⟩
  have hc := h (s.erase (idx w0).toNat) (by
    intro k
    rw [Finset.mem_erase, hs k]
    constructor
    · rintro ⟨hne, w, h1, h2⟩
      have hw : w ≠ w0 := by
        rintro rfl; apply hne; omega
      exact ⟨w, h1, (hPQ w hw).mp h2⟩
    · rintro ⟨w, h1, h2⟩
      have hw : w ≠ w0 := by rintro rfl; exact hP0 h2
      refine ⟨?_, w, h1, (hPQ w hw).mpr h2⟩
      intro hk
      apply hw
      apply hinj
      omega)
  rw [Finset.card_erase_of_mem hmem] at hc
  have : 1 ≤ s.card := Finset.card_pos.mpr ⟨_, hmem⟩
  omega

theorem oa_wc_remove {writer : Type} (idx : writer → Int) (P Q : writer → Prop) (c : Int) (w0 : writer)
    (hinj : ∀ a b, idx a = idx b → a = b) (hnn : ∀ a, 0 ≤ idx a)
    (hP0 : P w0) (hQ0 : ¬ Q w0) (hPQ : ∀ w, w ≠ w0 → (Q w ↔ P w))
    (h : ∀ s : Finset Nat, (∀ k : Nat, k ∈ s ↔ ∃ w, idx w = (k : Int) ∧ P w) → c = (s.card : Int)) :
    ∀ s : Finset Nat, (∀ k : Nat, k ∈ s ↔ ∃ w, idx w = (k : Int) ∧ Q w) → c - 1 = (s.card : Int) := by
  intro s hs
  have hk0 : idx w0 = ((idx w0).toNat : Int) := (Int.toNat_of_nonneg (hnn w0)).symm
  have hnmem : (idx w0).toNat ∉ s := by
    intro hm
    obtain ⟨w, h1, h2⟩ := (hs _).mp hm
    have : w = w0 := hinj _ _ (by omega)
    subst this; exact hQ0 h2
  have hc := h (insert (idx w0).toNat s) (by
    intro k
    rw [Finset.mem_insert, hs k]
    constructor
    · rintro (hk | ⟨w, h1, h2⟩)
      · exact ⟨w0, by omega, hP0⟩
      · have hw : w ≠ w0 := by rintro rfl; exact hQ0 h2
        exact ⟨w, h1, (hPQ w hw).mp h2⟩
    · rintro ⟨w, h1, h2⟩
      by_cases hw : w = w0
      · left; subst hw; omega
      · right; exact ⟨w, h1, (hPQ w hw).mpr h2⟩)
  rw [Finset.card_insert_of_notMem hnmem] at hc
  omega

theorem oa_wc_all {writer : Type} (idx : writer → Int) (P : writer → Prop) (c n r : Int) (w0 : writer)
    (hinj : ∀ a b, idx a = idx b → a = b) (hrange : ∀ a, 0 ≤ idx a ∧ idx a < n)
    (hr : 0 ≤ r) (hc : c = n - 1 + r) (hP0 : ¬ P w0)
    (h : ∀ s : Finset Nat, (∀ k : Nat, k ∈ s ↔ ∃ w, idx w = (k : Int) ∧ P w) → c = (s.card : Int)) :
    ∀ w, w ≠ w0 → P w := by
  classical
  intro w hw
  let S : Finset Nat := (Finset.range n.toNat).filter (fun k : Nat => ∃ v, idx v = (k : Int) ∧ P v)
  have hS : ∀ k : Nat, k ∈ S ↔ ∃ v, idx v = (k : Int) ∧ P v := by
    intro k
    simp only [S, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, h⟩; exact h
    · rintro ⟨v, h1, h2⟩
      refine ⟨?_, v, h1, h2⟩
      have := hrange v
      omega
  have hcS := h S hS
  have hk0 : idx w0 = ((idx w0).toNat : Int) := (Int.toNat_of_nonneg (hrange w0).1).symm
  have hsub : S ⊆ (Finset.range n.toNat).erase (idx w0).toNat := by
    intro k hk
    rw [Finset.mem_erase]
    have hk' := hk
    rw [hS] at hk'
    obtain ⟨v, h1, h2⟩ := hk'
    refine ⟨?_, ?_⟩
    · intro he
      have : v = w0 := hinj _ _ (by omega)
      subst this; exact hP0 h2
    · simp only [S, Finset.mem_filter] at hk; exact hk.1
  have hmem0 : (idx w0).toNat ∈ Finset.range n.toNat := by
    rw [Finset.mem_range]; have := hrange w0; omega
  have hn : 1 ≤ n := by have := hrange w0; omega
  have heq : S = (Finset.range n.toNat).erase (idx w0).toNat := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_erase_of_mem hmem0, Finset.card_range]
    omega
  have hkw : (idx w).toNat ∈ S := by
    rw [heq, Finset.mem_erase, Finset.mem_range]
    have := hrange w
    refine ⟨?_, by omega⟩
    intro he
    apply hw
    apply hinj
    omega
  rw [hS] at hkw
  obtain ⟨v, h1, h2⟩ := hkw
  have : v = w := hinj _ _ (by have := hrange w; omega)
  subst this; exact h2
end

-- lemma module oa_rank
section
theorem oa_rank_mono (r : Int → Int) (P : Int → Prop) (n : Int)
    (h0 : r 0 = 0)
    (hstep : ∀ i, 1 ≤ i → i ≤ n → (P i → r i = r (i - 1) + 1) ∧ (¬ P i → r i = r (i - 1))) :
    ∀ i j, 0 ≤ i → i ≤ j → j ≤ n → 0 ≤ r i ∧ r i ≤ r j := by
  have hsucc : ∀ i, 1 ≤ i → i ≤ n → r (i - 1) ≤ r i ∧ r i ≤ r (i - 1) + 1 := by
    intro i h1 h2
    by_cases hp : P i
    · have := (hstep i h1 h2).1 hp; omega
    · have := (hstep i h1 h2).2 hp; omega
  have hnn : ∀ k : Nat, (k : Int) ≤ n → 0 ≤ r k := by
    intro k
    induction k with
    | zero => intro _; simp [h0]
    | succ k ih =>
      intro hk
      push_cast at hk ⊢
      have h1 := hsucc ((k : Int) + 1) (by omega) hk
      have h2 := ih (by omega)
      simp only [Int.add_sub_cancel] at h1
      omega
  have hmono : ∀ i (d : Nat), 0 ≤ i → i + d ≤ n → r i ≤ r (i + d) := by
    intro i d hi
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      push_cast at hd ⊢
      have h1 := ih (by omega)
      have h2 := hsucc (i + ((d : Int) + 1)) (by omega) hd
      have e : i + ((d : Int) + 1) - 1 = i + d := by omega
      rw [e] at h2
      omega
  intro i j hi hij hj
  constructor
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hi
    subst hk
    exact hnn k (by omega)
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j - i by omega)
    have := hmono i d hi (by omega)
    rw [show i + (d : Int) = j by omega] at this
    exact this

theorem oa_rank_preimage (r : Int → Int) (P : Int → Prop) (n : Int) (hn : 0 ≤ n)
    (h0 : r 0 = 0)
    (hstep : ∀ i, 1 ≤ i → i ≤ n → (P i → r i = r (i - 1) + 1) ∧ (¬ P i → r i = r (i - 1))) :
    ∀ m, 1 ≤ m → m ≤ r n → ∃ i, 1 ≤ i ∧ i ≤ n ∧ P i ∧ r i = m := by
  have key : ∀ k : Nat, (k : Int) ≤ n → ∀ m, 1 ≤ m → m ≤ r k → ∃ i, 1 ≤ i ∧ i ≤ (k : Int) ∧ P i ∧ r i = m := by
    intro k
    induction k with
    | zero =>
      intro _ m hm1 hm2
      simp [h0] at hm2
      omega
    | succ k ih =>
      intro hk m hm1 hm2
      push_cast at hk hm2 ⊢
      have hs := hstep ((k : Int) + 1) (by omega) hk
      simp only [Int.add_sub_cancel] at hs
      by_cases hmk : m ≤ r k
      · obtain ⟨i, hi1, hi2, hp, hr⟩ := ih (by omega) m hm1 hmk
        exact ⟨i, hi1, by omega, hp, hr⟩
      · by_cases hp : P ((k : Int) + 1)
        · have := hs.1 hp
          exact ⟨(k : Int) + 1, by omega, le_refl _, hp, by omega⟩
        · have := hs.2 hp; omega
  intro m hm1 hm2
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hn
  subst hk
  exact key k (le_refl _) m hm1 hm2

theorem oa_rank_sel_bounds (r : Int → Int) (P : Int → Prop) (n : Int)
    (h0 : r 0 = 0)
    (hstep : ∀ i, 1 ≤ i → i ≤ n → (P i → r i = r (i - 1) + 1) ∧ (¬ P i → r i = r (i - 1))) :
    ∀ i, 1 ≤ i → i ≤ n → P i → 1 ≤ r i ∧ r i ≤ r n := by
  intro i h1 h2 hp
  have e := (hstep i h1 h2).1 hp
  have m1 := (oa_rank_mono r P n h0 hstep (i - 1) (i - 1) (by omega) (le_refl _) (by omega)).1
  have m2 := (oa_rank_mono r P n h0 hstep i n (by omega) h2 (le_refl _)).2
  omega

theorem oa_rank_strict (r : Int → Int) (P : Int → Prop) (n : Int)
    (h0 : r 0 = 0)
    (hstep : ∀ i, 1 ≤ i → i ≤ n → (P i → r i = r (i - 1) + 1) ∧ (¬ P i → r i = r (i - 1))) :
    ∀ i j, 1 ≤ i → i < j → j ≤ n → P j → r i < r j := by
  intro i j hi hij hj hpj
  have h1 := (hstep j (by omega) hj).1 hpj
  have h2 := (oa_rank_mono r P n h0 hstep i (j - 1) (by omega) (by omega) (by omega)).2
  omega

/-- Entries, membership and order of a selection given by a rank function. -/
theorem oa_sel_generic (r : Int → Int) (P : Int → Prop) (a b : Int → Int) (n nb : Int) (hn : 0 ≤ n)
    (h0 : r 0 = 0)
    (hstep : ∀ i, 1 ≤ i → i ≤ n → (P i → r i = r (i - 1) + 1) ∧ (¬ P i → r i = r (i - 1)))
    (hlen : nb = r n)
    (hent : ∀ i, 1 ≤ i → i ≤ n → P i → b (r i) = a i) :
    (∀ m, 1 ≤ m → m ≤ nb → ∃ i, 1 ≤ i ∧ i ≤ n ∧ P i ∧ b m = a i) ∧
    (∀ i, 1 ≤ i → i ≤ n → P i → ∃ m, 1 ≤ m ∧ m ≤ nb ∧ b m = a i) ∧
    ((∀ i, 1 ≤ i → i ≤ n → ∀ j, 1 ≤ j → j ≤ n → i < j → a i < a j) →
      ∀ i, 1 ≤ i → i ≤ nb → ∀ j, 1 ≤ j → j ≤ nb → i < j → b i < b j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m hm1 hm2
    obtain ⟨i, hi1, hi2, hp, hr⟩ := oa_rank_preimage r P n hn h0 hstep m hm1 (by omega)
    exact ⟨i, hi1, hi2, hp, by rw [← hr]; exact hent i hi1 hi2 hp⟩
  · intro i hi1 hi2 hp
    have hb := oa_rank_sel_bounds r P n h0 hstep i hi1 hi2 hp
    exact ⟨r i, hb.1, by omega, hent i hi1 hi2 hp⟩
  · intro hsort m1 hm1 hm1' m2 hm2 hm2' hlt
    obtain ⟨i1, hi1, hi1', hp1, hr1⟩ := oa_rank_preimage r P n hn h0 hstep m1 hm1 (by omega)
    obtain ⟨i2, hi2, hi2', hp2, hr2⟩ := oa_rank_preimage r P n hn h0 hstep m2 hm2 (by omega)
    have hii : i1 < i2 := by
      by_contra hc
      have := (oa_rank_mono r P n h0 hstep i2 i1 (by omega) (by omega) hi1').2
      omega
    rw [← hr1, ← hr2, hent i1 hi1 hi1' hp1, hent i2 hi2 hi2' hp2]
    exact hsort i1 hi1 hi1' i2 hi2 hi2' hii

theorem oa_selT (seqSelect : List Int → Int → Int → Bool → List Int)
    (seqRank : List Int → Int → Int → Bool → Int → Int)
    (hz : ∀ (s : List Int) (lo hi : Int), seqRank s lo hi false 0 = 0 ∧ seqRank s lo hi true 0 = 0)
    (hst : ∀ (s : List Int) (lo hi : Int),
      (∀ (i : Int), 1 ≤ i → i ≤ ↑s.length →
        seqRank s lo hi false i = seqRank s lo hi false (i - 1) + if lo < TLA.listNth s i then 1 else 0) ∧
      ∀ (i : Int), 1 ≤ i → i ≤ ↑s.length →
        seqRank s lo hi true i = seqRank s lo hi true (i - 1) + if lo < TLA.listNth s i ∧ TLA.listNth s i < hi then 1 else 0)
    (hl : ∀ (s : List Int) (lo hi : Int),
      (↑(seqSelect s lo hi false).length : Int) = seqRank s lo hi false ↑s.length ∧
      (↑(seqSelect s lo hi true).length : Int) = seqRank s lo hi true ↑s.length)
    (he : ∀ (s : List Int) (lo hi : Int),
      (∀ (i : Int), 1 ≤ i → i ≤ ↑s.length → lo < TLA.listNth s i →
        TLA.listNth (seqSelect s lo hi false) (seqRank s lo hi false i) = TLA.listNth s i) ∧
      ∀ (i : Int), 1 ≤ i → i ≤ ↑s.length → lo < TLA.listNth s i → TLA.listNth s i < hi →
        TLA.listNth (seqSelect s lo hi true) (seqRank s lo hi true i) = TLA.listNth s i)
    (s : List Int) (lo hi : Int) :
    (∀ m, 1 ≤ m → m ≤ (↑(seqSelect s lo hi true).length : Int) → ∃ i, 1 ≤ i ∧ i ≤ (↑s.length : Int) ∧
        (lo < TLA.listNth s i ∧ TLA.listNth s i < hi) ∧ TLA.listNth (seqSelect s lo hi true) m = TLA.listNth s i) ∧
    (∀ i, 1 ≤ i → i ≤ (↑s.length : Int) → lo < TLA.listNth s i → TLA.listNth s i < hi →
        ∃ m, 1 ≤ m ∧ m ≤ (↑(seqSelect s lo hi true).length : Int) ∧ TLA.listNth (seqSelect s lo hi true) m = TLA.listNth s i) ∧
    ((∀ i, 1 ≤ i → i ≤ (↑s.length : Int) → ∀ j, 1 ≤ j → j ≤ (↑s.length : Int) → i < j → TLA.listNth s i < TLA.listNth s j) →
      ∀ i, 1 ≤ i → i ≤ (↑(seqSelect s lo hi true).length : Int) → ∀ j, 1 ≤ j → j ≤ (↑(seqSelect s lo hi true).length : Int) → i < j →
        TLA.listNth (seqSelect s lo hi true) i < TLA.listNth (seqSelect s lo hi true) j) := by
  have hstep : ∀ i, 1 ≤ i → i ≤ (↑s.length : Int) →
      ((lo < TLA.listNth s i ∧ TLA.listNth s i < hi) → seqRank s lo hi true i = seqRank s lo hi true (i - 1) + 1) ∧
      (¬ (lo < TLA.listNth s i ∧ TLA.listNth s i < hi) → seqRank s lo hi true i = seqRank s lo hi true (i - 1)) := by
    intro i h1 h2
    have := (hst s lo hi).2 i h1 h2
    constructor
    · intro hp; rw [if_pos hp] at this; exact this
    · intro hp; rw [if_neg hp] at this; simpa using this
  have G := oa_sel_generic (seqRank s lo hi true) (fun i => lo < TLA.listNth s i ∧ TLA.listNth s i < hi)
    (fun i => TLA.listNth s i) (fun m => TLA.listNth (seqSelect s lo hi true) m) (↑s.length) (↑(seqSelect s lo hi true).length)
    (by omega) (hz s lo hi).2 hstep (hl s lo hi).2 (fun i h1 h2 hp => (he s lo hi).2 i h1 h2 hp.1 hp.2)
  refine ⟨G.1, ?_, G.2.2⟩
  intro i h1 h2 hlo hhi
  exact G.2.1 i h1 h2 ⟨hlo, hhi⟩

theorem oa_selF (seqSelect : List Int → Int → Int → Bool → List Int)
    (seqRank : List Int → Int → Int → Bool → Int → Int)
    (hz : ∀ (s : List Int) (lo hi : Int), seqRank s lo hi false 0 = 0 ∧ seqRank s lo hi true 0 = 0)
    (hst : ∀ (s : List Int) (lo hi : Int),
      (∀ (i : Int), 1 ≤ i → i ≤ ↑s.length →
        seqRank s lo hi false i = seqRank s lo hi false (i - 1) + if lo < TLA.listNth s i then 1 else 0) ∧
      ∀ (i : Int), 1 ≤ i → i ≤ ↑s.length →
        seqRank s lo hi true i = seqRank s lo hi true (i - 1) + if lo < TLA.listNth s i ∧ TLA.listNth s i < hi then 1 else 0)
    (hl : ∀ (s : List Int) (lo hi : Int),
      (↑(seqSelect s lo hi false).length : Int) = seqRank s lo hi false ↑s.length ∧
      (↑(seqSelect s lo hi true).length : Int) = seqRank s lo hi true ↑s.length)
    (he : ∀ (s : List Int) (lo hi : Int),
      (∀ (i : Int), 1 ≤ i → i ≤ ↑s.length → lo < TLA.listNth s i →
        TLA.listNth (seqSelect s lo hi false) (seqRank s lo hi false i) = TLA.listNth s i) ∧
      ∀ (i : Int), 1 ≤ i → i ≤ ↑s.length → lo < TLA.listNth s i → TLA.listNth s i < hi →
        TLA.listNth (seqSelect s lo hi true) (seqRank s lo hi true i) = TLA.listNth s i)
    (s : List Int) (lo hi : Int) :
    (∀ m, 1 ≤ m → m ≤ (↑(seqSelect s lo hi false).length : Int) → ∃ i, 1 ≤ i ∧ i ≤ (↑s.length : Int) ∧
        lo < TLA.listNth s i ∧ TLA.listNth (seqSelect s lo hi false) m = TLA.listNth s i) ∧
    (∀ i, 1 ≤ i → i ≤ (↑s.length : Int) → lo < TLA.listNth s i →
        ∃ m, 1 ≤ m ∧ m ≤ (↑(seqSelect s lo hi false).length : Int) ∧ TLA.listNth (seqSelect s lo hi false) m = TLA.listNth s i) ∧
    ((∀ i, 1 ≤ i → i ≤ (↑s.length : Int) → ∀ j, 1 ≤ j → j ≤ (↑s.length : Int) → i < j → TLA.listNth s i < TLA.listNth s j) →
      ∀ i, 1 ≤ i → i ≤ (↑(seqSelect s lo hi false).length : Int) → ∀ j, 1 ≤ j → j ≤ (↑(seqSelect s lo hi false).length : Int) → i < j →
        TLA.listNth (seqSelect s lo hi false) i < TLA.listNth (seqSelect s lo hi false) j) := by
  have hstep : ∀ i, 1 ≤ i → i ≤ (↑s.length : Int) →
      (lo < TLA.listNth s i → seqRank s lo hi false i = seqRank s lo hi false (i - 1) + 1) ∧
      (¬ lo < TLA.listNth s i → seqRank s lo hi false i = seqRank s lo hi false (i - 1)) := by
    intro i h1 h2
    have := (hst s lo hi).1 i h1 h2
    constructor
    · intro hp; rw [if_pos hp] at this; exact this
    · intro hp; rw [if_neg hp] at this; simpa using this
  exact oa_sel_generic (seqRank s lo hi false) (fun i => lo < TLA.listNth s i)
    (fun i => TLA.listNth s i) (fun m => TLA.listNth (seqSelect s lo hi false) m) (↑s.length) (↑(seqSelect s lo hi false).length)
    (by omega) (hz s lo hi).1 hstep (hl s lo hi).1 (fun i h1 h2 hp => (he s lo hi).1 i h1 h2 hp)
end

invariant [OAT_hist]
  ∀ f : Int, history f → inFps f

invariant [OAT_fp]
  ∀ w : writer, inFps (fpOf w) ∨ fpOf w = 0

invariant [OAC_fp]
  ∀ w : writer, pcOf w ≠ PcPick → pcOf w ≠ PcDone → inFps (fpOf w)

invariant [OAC_done]
  ∀ w : writer, pcOf w = PcDone → ∀ f : Int, inFps f → history f

-- OAC_stack, split: each clause below is one conjunct of the source clause.
invariant [OAC_stack_pc]
  let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
  ∀ w : writer, stackFull w → oaEvPcs (pcOf w)

invariant [OAC_stack_full]
  let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
  ∀ w : writer, oaEvPcs (pcOf w) → stackFull w

invariant [OAC_stack_ei]
  let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
  ∀ w : writer, stackFull w → savedEi w = 1

invariant [OAC_stack_ej]
  let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
  ∀ w : writer, stackFull w → savedEj w = 1

invariant [OAC_stack_lo_set]
  let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
  ∀ w : writer, stackFull w → ¬ savedLoEmpty w

invariant [OAC_stack_lo]
  let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
  ∀ w : writer, stackFull w → savedLo w = 0

-- OAC_reset, split: each clause below is one conjunct of the source clause.
invariant [OAC_reset_ei]
  let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
  ∀ w : writer, ¬ oaEvPcs (pcOf w) → ei w = 1

invariant [OAC_reset_ej]
  let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
  ∀ w : writer, ¬ oaEvPcs (pcOf w) → ej w = 1

invariant [OAC_reset_lo_set]
  let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
  ∀ w : writer, ¬ oaEvPcs (pcOf w) → ¬ loEmpty w

invariant [OAC_reset_lo]
  let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
  ∀ w : writer, ¬ oaEvPcs (pcOf w) → lo w = 0

invariant [OAS_ext]
  ∀ i : Int, 1 ≤ i → i ≤ TSeq.len external → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len external → i < j → TSeq.nth external i < TSeq.nth external j

invariant [OAS_nx]
  ∀ i : Int, 1 ≤ i → i ≤ TSeq.len newexternal → ∀ j : Int, 1 ≤ j → j ≤ TSeq.len newexternal → i < j → TSeq.nth newexternal i < TSeq.nth newexternal j

invariant [B_ev]
  let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
  oaRegB tblK minFp maxFp capL → evict = false

invariant [B_ext]
  let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
  oaRegB tblK minFp maxFp capL → external = TSeq.empty

invariant [B_nx]
  let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
  oaRegB tblK minFp maxFp capL → newexternal = TSeq.empty

invariant [B_wc]
  let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
  oaRegB tblK minFp maxFp capL → waitCnt = 0

invariant [B_idx]
  let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
  oaRegB tblK minFp maxFp capL → ∀ w : writer, ¬ idxEmpty w

invariant [B_pc]
  let oaBPcs (p : pcT) : Prop := p = PcPick ∨ p = PcPut ∨ p = PcChkSnc ∨ p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas ∨ p = PcDone
  let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
  oaRegB tblK minFp maxFp capL → ∀ w : writer, oaBPcs (pcOf w)

-- B_i0, split: each clause below is one conjunct of the source clause.
invariant [B_i0_set]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
  oaRegB tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcChkSnc ∨ oaInsert (pcOf w)) → ¬ idxEmpty w

invariant [B_i0_zero]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
  oaRegB tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcChkSnc ∨ oaInsert (pcOf w)) → idxOfW w = 0

invariant [B_tab]
  let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
  oaRegB tblK minFp maxFp capL → ∀ q : Int, 1 ≤ q → q ≤ tblK → tableEmpty q ∨ (history (tableVal q) ∧ idxOf tblK minFp maxFp (tableVal q) 0 = q)

-- B_hist, split: each clause below is one conjunct of the source clause.
invariant [B_hist_set]
  let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
  oaRegB tblK minFp maxFp capL → ∀ f : Int, history f → ¬ tableEmpty (idxOf tblK minFp maxFp f 0)

invariant [B_hist_val]
  let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
  oaRegB tblK minFp maxFp capL → ∀ f : Int, history f → tableVal (idxOf tblK minFp maxFp f 0) = f

-- B_mth, split: each clause below is one conjunct of the source clause.
invariant [B_mth_set]
  let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
  oaRegB tblK minFp maxFp capL → ∀ w : writer, pcOf w = PcIsMth → ¬ tableEmpty (idxOf tblK minFp maxFp (fpOf w) 0)

invariant [B_mth_val]
  let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
  oaRegB tblK minFp maxFp capL → ∀ w : writer, pcOf w = PcIsMth → tableVal (idxOf tblK minFp maxFp (fpOf w) 0) = fpOf w

invariant [B_cas]
  let oaRegB (kk lo hi lim : Int) := (kk - 1) / (hi - lo) ≥ 1 ∧ lim ≥ 1
  oaRegB tblK minFp maxFp capL → ∀ w : writer, pcOf w = PcCas → expectedEmpty w

invariant [C_tab]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ q : Int, 1 ≤ q → q ≤ tblK → tableEmpty q ∨ inFps (tableVal q) ∨ inFps (-(tableVal q))

invariant [C_idx]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, ¬ idxEmpty w

invariant [C_lo]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, loEmpty w ∨ lo w = 0 ∨ inFps (lo w) ∨ inFps (-(lo w))

invariant [C_th]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ tableEmpty q → history (absI (tableVal q))

invariant [C_eh]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ i : Int, 1 ≤ i → i ≤ TSeq.len external → history (TSeq.nth external i)

invariant [C_nh]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ i : Int, 1 ≤ i → i ≤ TSeq.len newexternal → history (TSeq.nth newexternal i)

invariant [C_loh]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, loEmpty w ∨ lo w = 0 ∨ history (lo w) ∨ history (-(lo w))

invariant [C_mg]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ i : Int, 1 ≤ i → i ≤ TSeq.len external → TSeq.nth external i ≤ largestElem newexternal → seqContains newexternal (TSeq.nth external i)

-- C_evh, split: each clause below is one conjunct of the source clause.
invariant [C_evh_holder]
  let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaHold (p : pcT) : Prop := oaEvPcs p ∨ p = PcWaitIns ∨ p = PcEndEv
  oaRegC tblK minFp maxFp capL → evict → ∃ w : writer, oaHold (pcOf w)

invariant [C_evh_evict]
  let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaHold (p : pcT) : Prop := oaEvPcs p ∨ p = PcWaitIns ∨ p = PcEndEv
  oaRegC tblK minFp maxFp capL → (∃ w : writer, oaHold (pcOf w)) → evict

invariant [C_uh]
  let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaHold (p : pcT) : Prop := oaEvPcs p ∨ p = PcWaitIns ∨ p = PcEndEv
  oaRegC tblK minFp maxFp capL → ∀ w v : writer, oaHold (pcOf w) → oaHold (pcOf v) → w = v

invariant [C_wc]
  let oaWait (p : pcT) : Prop := p = PcWaitEv ∨ p = PcEndWEv
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ s : Finset Nat, (∀ k : Nat, TLA.FinSet.mem k s = true ↔ ∃ w : writer, writerIdx w = (k : Int) ∧ oaWait (pcOf w)) → waitCnt = TLA.FinSet.card s

invariant [C_mx]
  let oaEvPcs (p : pcT) : Prop := p = PcStrIns ∨ p = PcNestedIns ∨ p = PcSet ∨ p = PcFlush ∨ p = PcRtrn
  let oaWait (p : pcT) : Prop := p = PcWaitEv ∨ p = PcEndWEv
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ e : writer, (oaEvPcs (pcOf e) ∨ pcOf e = PcEndEv) → ∀ w : writer, w ≠ e → oaWait (pcOf w) ∨ pcOf w = PcPut

invariant [C_nx]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcFlush) → newexternal = TSeq.empty

-- C_e, split: each clause below is one conjunct of the source clause.
invariant [C_e_strins]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → ∀ e : writer, pcOf e = PcStrIns → ej e = ei e

invariant [C_e_lo]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → (¬ loEmpty e ∧ inFps (lo e)) ∨ ((loEmpty e ∧ tableEmpty (modK (ej e + 1) tblK)) ∨ (¬ loEmpty e ∧ ¬ tableEmpty (modK (ej e + 1) tblK) ∧ tableVal (modK (ej e + 1) tblK) = lo e))

invariant [C_e_tab_val]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → ∀ q : Int, 1 ≤ q → q ≤ tblK → (oaCellEmpty true e q) ∨ inFps (oaCellVal true e q) ∨ inFps (-(oaCellVal true e q))

invariant [C_e_tab_probe]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty true e q) → ∃ k : Int, 0 ≤ k ∧ k < capL ∧ q = (modK k tblK)

invariant [C_e_tab_prefix]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → ∀ j : Int, 0 ≤ j → j < capL → ¬ (oaCellEmpty true e (modK j tblK)) → ∀ k : Int, 0 ≤ k → k < j → ¬ (oaCellEmpty true e (modK k tblK))

invariant [C_e_tab_distinct]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → ∀ q : Int, 1 ≤ q → q ≤ tblK → ∀ r : Int, 1 ≤ r → r ≤ tblK → q ≠ r → ¬ (oaCellEmpty true e q) → ¬ (oaCellEmpty true e r) → absI (oaCellVal true e q) ≠ absI (oaCellVal true e r)

invariant [C_e_tab_pos_ext]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty true e q) → inFps (oaCellVal true e q) → ¬ seqContains external (oaCellVal true e q)

invariant [C_e_tab_pos_nx]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty true e q) → inFps (oaCellVal true e q) → ¬ seqContains newexternal (oaCellVal true e q)

invariant [C_e_tab_neg]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty true e q) → inFps (-(oaCellVal true e q)) → seqContains external (-(oaCellVal true e q)) ∨ seqContains newexternal (-(oaCellVal true e q))

invariant [C_e_tab_hist]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → ∀ f : Int, history f → (∃ q : Int, 1 ≤ q ∧ q ≤ tblK ∧ ¬ (oaCellEmpty true e q) ∧ absI (oaCellVal true e q) = f) ∨ seqContains external f

invariant [C_e_tab_inhist]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → ∀ e : writer, (pcOf e = PcNestedIns ∨ pcOf e = PcSet) → ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty true e q) → history (absI (oaCellVal true e q))

-- C_t1, split: each clause below is one conjunct of the source clause.
invariant [C_t1_val]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcNestedIns ∧ pcOf w ≠ PcSet) → ∀ e : writer, ∀ q : Int, 1 ≤ q → q ≤ tblK → (oaCellEmpty false e q) ∨ inFps (oaCellVal false e q) ∨ inFps (-(oaCellVal false e q))

invariant [C_t1_probe]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcNestedIns ∧ pcOf w ≠ PcSet) → ∀ e : writer, ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty false e q) → ∃ k : Int, 0 ≤ k ∧ k < capL ∧ q = (modK k tblK)

invariant [C_t1_prefix]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcNestedIns ∧ pcOf w ≠ PcSet) → ∀ e : writer, ∀ j : Int, 0 ≤ j → j < capL → ¬ (oaCellEmpty false e (modK j tblK)) → ∀ k : Int, 0 ≤ k → k < j → ¬ (oaCellEmpty false e (modK k tblK))

invariant [C_t1_distinct]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcNestedIns ∧ pcOf w ≠ PcSet) → ∀ e : writer, ∀ q : Int, 1 ≤ q → q ≤ tblK → ∀ r : Int, 1 ≤ r → r ≤ tblK → q ≠ r → ¬ (oaCellEmpty false e q) → ¬ (oaCellEmpty false e r) → absI (oaCellVal false e q) ≠ absI (oaCellVal false e r)

invariant [C_t1_pos_ext]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcNestedIns ∧ pcOf w ≠ PcSet) → ∀ e : writer, ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty false e q) → inFps (oaCellVal false e q) → ¬ seqContains external (oaCellVal false e q)

invariant [C_t1_pos_nx]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcNestedIns ∧ pcOf w ≠ PcSet) → ∀ e : writer, ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty false e q) → inFps (oaCellVal false e q) → ¬ seqContains newexternal (oaCellVal false e q)

invariant [C_t1_neg]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcNestedIns ∧ pcOf w ≠ PcSet) → ∀ e : writer, ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty false e q) → inFps (-(oaCellVal false e q)) → seqContains external (-(oaCellVal false e q)) ∨ seqContains newexternal (-(oaCellVal false e q))

invariant [C_t1_hist]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcNestedIns ∧ pcOf w ≠ PcSet) → ∀ e : writer, ∀ f : Int, history f → (∃ q : Int, 1 ≤ q ∧ q ≤ tblK ∧ ¬ (oaCellEmpty false e q) ∧ absI (oaCellVal false e q) = f) ∨ seqContains external f

invariant [C_t1_inhist]
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  let oaCellEmpty (patch : Bool) (e : writer) (q : Int) : Prop :=
    if patch = true ∧ q = modK (ej e + 1) tblK then loEmpty e else tableEmpty q
  let oaCellVal (patch : Bool) (e : writer) (q : Int) : Int :=
    if patch = true ∧ q = modK (ej e + 1) tblK then lo e else tableVal q
  oaRegC tblK minFp maxFp capL → (∀ w : writer, pcOf w ≠ PcNestedIns ∧ pcOf w ≠ PcSet) → ∀ e : writer, ∀ q : Int, 1 ≤ q → q ≤ tblK → ¬ (oaCellEmpty false e q) → history (absI (oaCellVal false e q))

-- C_w, split: each clause below is one conjunct of the source clause.
invariant [C_w_chk_set]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, pcOf w = PcChkSnc → ¬ idxEmpty w

invariant [C_w_chk_idx]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, pcOf w = PcChkSnc → idxOfW w = 0

invariant [C_w_chk_exp_set]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, pcOf w = PcChkSnc → ¬ expectedEmpty w

invariant [C_w_chk_exp]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, pcOf w = PcChkSnc → expectedOf w = capL

invariant [C_w_scan_set]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → ¬ idxEmpty w

invariant [C_w_scan_idx_lo]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → 0 ≤ idxOfW w

invariant [C_w_scan_idx_hi]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → idxOfW w ≤ capL

invariant [C_w_scan_exp_set]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → ¬ expectedEmpty w

invariant [C_w_scan_exp_lo]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → 0 ≤ expectedOf w

invariant [C_w_scan_exp_hi]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → expectedOf w ≤ capL

invariant [C_w_scan_onsnc]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → pcOf w = PcOnSnc → expectedOf w ≤ idxOfW w

invariant [C_w_scan_prefix]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → ∀ k : Int, 0 ≤ k → k < idxOfW w → ¬ tableEmpty (modK k tblK)

invariant [C_w_scan_seen_set]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → ∀ k : Int, 0 ≤ k → k < idxOfW w → k < expectedOf w → ¬ tableEmpty (modK k tblK)

invariant [C_w_scan_seen_pos]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → ∀ k : Int, 0 ≤ k → k < idxOfW w → k < expectedOf w → inFps (tableVal (modK k tblK))

invariant [C_w_scan_seen_ne]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → ∀ k : Int, 0 ≤ k → k < idxOfW w → k < expectedOf w → tableVal (modK k tblK) ≠ fpOf w

invariant [C_w_scan_fp]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, (pcOf w = PcCntns ∨ pcOf w = PcOnSnc) → ∀ j : Int, 0 ≤ j → j < capL → (¬ tableEmpty (modK j tblK) ∧ tableVal (modK j tblK) = fpOf w) → (pcOf w = PcCntns ∧ j ≥ idxOfW w) ∨ (j ≥ expectedOf w ∧ ∀ k : Int, 0 ≤ k → k < j → (¬ tableEmpty (modK k tblK) ∧ inFps (tableVal (modK k tblK))))

invariant [C_w_ins_set]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → ¬ idxEmpty w

invariant [C_w_ins_idx_lo]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → 0 ≤ idxOfW w

invariant [C_w_ins_idx_hi]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → idxOfW w ≤ capL

invariant [C_w_ins_prefix_set]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → ∀ k : Int, 0 ≤ k → k < idxOfW w → ¬ tableEmpty (modK k tblK)

invariant [C_w_ins_prefix_pos]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → ∀ k : Int, 0 ≤ k → k < idxOfW w → inFps (tableVal (modK k tblK))

invariant [C_w_ins_prefix_ne]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → ∀ k : Int, 0 ≤ k → k < idxOfW w → tableVal (modK k tblK) ≠ fpOf w

invariant [C_w_ins_fp_set]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → ∀ j : Int, 0 ≤ j → j < capL → (¬ tableEmpty (modK j tblK) ∧ tableVal (modK j tblK) = fpOf w) → ∀ k : Int, 0 ≤ k → k < j → ¬ tableEmpty (modK k tblK)

invariant [C_w_ins_fp_pos]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → ∀ j : Int, 0 ≤ j → j < capL → (¬ tableEmpty (modK j tblK) ∧ tableVal (modK j tblK) = fpOf w) → ∀ k : Int, 0 ≤ k → k < j → inFps (tableVal (modK k tblK))

invariant [C_w_ins_ext]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → ¬ seqContains external (fpOf w)

invariant [C_w_ins_ismth_idx]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → pcOf w = PcIsMth → idxOfW w < capL

invariant [C_w_ins_ismth_set]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → pcOf w = PcIsMth → ¬ tableEmpty (modK (idxOfW w) tblK)

invariant [C_w_ins_ismth_pos]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → pcOf w = PcIsMth → inFps (tableVal (modK (idxOfW w) tblK))

invariant [C_w_ins_cas_idx]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → pcOf w = PcCas → idxOfW w < capL

invariant [C_w_ins_cas_exp]
  let oaInsert (p : pcT) : Prop := p = PcInsrt ∨ p = PcIsMth ∨ p = PcCas
  let oaRegC (kk lo hi lim : Int) := (kk - 1) / (hi - lo) = 0 ∨ lim = 0
  oaRegC tblK minFp maxFp capL → ∀ w : writer, oaInsert (pcOf w) → pcOf w = PcCas → expectedEmpty w ∨ (inFps (-(expectedOf w)) ∧ ¬ inFps (expectedOf w))

-- Model safety properties, each derived in one state from the given clauses.
derive [CompleteAsSafety] from [OAC_done, OAT_hist]

derive [Sorted] from [OAS_ext, OAS_nx]

derive [Duplicates] from [B_tab, OAT_hist, C_evh_evict, C_t1_distinct]

derive [Consistent] from [B_ext, B_hist_set, B_hist_val, B_tab, OAT_hist, C_evh_evict, C_nx, C_t1_pos_ext, C_t1_neg, C_t1_hist, C_t1_probe]

derive [Contains] from [B_hist_set, B_hist_val, B_ext, B_ev, B_tab, OAT_hist, C_evh_holder, C_evh_evict, C_uh, C_nx, C_e_tab_hist, C_e_tab_neg, C_e_tab_probe, C_t1_hist, C_t1_probe, C_th, C_eh, C_loh]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem Cntns_C_w_scan_exp_hi (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Cntns.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_w_scan_exp_hi ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [C_w_scan_exp_hi, C_w_scan_set, C_w_scan_exp_set]
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hie := h_C_w_scan_set hC w (Or.inl hpc)
  have hee := h_C_w_scan_exp_set hC w (Or.inl hpc)
  have hexp := h_C_w_scan_exp_hi hC
  simp only [hie, hee, minI]; grind

@[veil]
theorem Cntns_C_w_scan_fp (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Cntns.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_w_scan_fp ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [C_w_scan_fp, C_w_scan_set, C_w_scan_exp_set, C_w_scan_idx_lo, C_w_scan_idx_hi, C_mx, C_t1_prefix, OAC_fp] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hie := h_C_w_scan_set hC w (Or.inl hpc)
  have hee := h_C_w_scan_exp_set hC w (Or.inl hpc)
  have hnoEv : ∀ v, ¬st.pcOf v = PcNestedIns ∧ ¬st.pcOf v = PcSet := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_mx hC v
      constructor <;> intro hv <;> grind
  have hfp := h_fps_positive _ (h_OAC_fp w (by grind) (by grind))
  have hpre := h_C_t1_prefix hC hnoEv
  have hscan := h_C_w_scan_fp hC
  have hidx := h_C_w_scan_idx_lo hC w (Or.inl hpc)
  have hidxhi := h_C_w_scan_idx_hi hC w (Or.inl hpc)
  clear h_C_mx h_C_t1_prefix h_C_w_scan_fp h_OAC_fp
  have hC' := hC
  rcases hC' with hQ | hL
  · have hI : ∀ fp p, idxOf th.tblK th.minFp th.maxFp fp p = modK p th.tblK := fun fp p => oa_idxOf_regC _ _ _ fp p hQ
    simp only [hie, hee, hI, minI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind
  · have hnb : ¬ st.idxOfW w < th.capL := by omega
    simp only [hie, hee, hnb, Bool.false_eq_true, false_or, or_false, true_implies, true_and, false_and, and_false, imp_false, not_true, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind

@[veil]
theorem Cntns_C_w_scan_prefix (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Cntns.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_w_scan_prefix ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [C_w_scan_prefix, C_w_scan_set, C_w_scan_exp_set, C_w_scan_idx_lo] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg, seq_empty_length])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hie := h_C_w_scan_set hC w (Or.inl hpc)
  have hee := h_C_w_scan_exp_set hC w (Or.inl hpc)
  have hidx := h_C_w_scan_idx_lo hC w (Or.inl hpc)
  have hs := h_C_w_scan_prefix hC
  have hC' := hC
  rcases hC' with hQ | hL
  · have hI : ∀ fp p, idxOf th.tblK th.minFp th.maxFp fp p = modK p th.tblK := fun fp p => oa_idxOf_regC _ _ _ fp p hQ
    try simp only [hie, hee, hI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind
  · try simp only [hie, hee, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind

@[veil]
theorem Cntns_C_w_scan_exp_lo (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Cntns.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_w_scan_exp_lo ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [C_w_scan_exp_lo, C_w_scan_set, C_w_scan_exp_set, C_w_scan_idx_lo] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg, seq_empty_length])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hie := h_C_w_scan_set hC w (Or.inl hpc)
  have hee := h_C_w_scan_exp_set hC w (Or.inl hpc)
  have hidx := h_C_w_scan_idx_lo hC w (Or.inl hpc)
  have hs := h_C_w_scan_exp_lo hC
  have hC' := hC
  rcases hC' with hQ | hL
  · have hI : ∀ fp p, idxOf th.tblK th.minFp th.maxFp fp p = modK p th.tblK := fun fp p => oa_idxOf_regC _ _ _ fp p hQ
    try simp only [hie, hee, minI, hI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind
  · try simp only [hie, hee, minI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind

@[veil]
theorem Cntns_C_w_scan_onsnc (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Cntns.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_w_scan_onsnc ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [C_w_scan_onsnc, C_w_scan_set, C_w_scan_exp_set, C_w_scan_exp_hi, C_w_scan_idx_lo] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg, seq_empty_length])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hie := h_C_w_scan_set hC w (Or.inl hpc)
  have hee := h_C_w_scan_exp_set hC w (Or.inl hpc)
  have hidx := h_C_w_scan_idx_lo hC w (Or.inl hpc)
  have hs := h_C_w_scan_onsnc hC
  have h2 := h_C_w_scan_exp_hi hC w (Or.inl hpc)
  have hC' := hC
  rcases hC' with hQ | hL
  · have hI : ∀ fp p, idxOf th.tblK th.minFp th.maxFp fp p = modK p th.tblK := fun fp p => oa_idxOf_regC _ _ _ fp p hQ
    try simp only [hie, hee, minI, hI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind
  · try simp only [hie, hee, minI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind

@[veil]
theorem Cntns_C_w_scan_seen_set (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Cntns.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_w_scan_seen_set ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [C_w_scan_seen_set, C_w_scan_set, C_w_scan_exp_set, C_w_scan_idx_lo] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg, seq_empty_length])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hie := h_C_w_scan_set hC w (Or.inl hpc)
  have hee := h_C_w_scan_exp_set hC w (Or.inl hpc)
  have hidx := h_C_w_scan_idx_lo hC w (Or.inl hpc)
  have hs := h_C_w_scan_seen_set hC
  have hC' := hC
  rcases hC' with hQ | hL
  · have hI : ∀ fp p, idxOf th.tblK th.minFp th.maxFp fp p = modK p th.tblK := fun fp p => oa_idxOf_regC _ _ _ fp p hQ
    try simp only [hie, hee, minI, hI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind
  · try simp only [hie, hee, minI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind

@[veil]
theorem Insrt_C_w_ins_ismth_set (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Insrt.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_w_ins_ismth_set ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [C_w_ins_ismth_set, C_w_ins_set, C_w_ins_idx_lo] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg, seq_empty_length])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hie := h_C_w_ins_set hC w (by simp [hpc])
  have hidx := h_C_w_ins_idx_lo hC w (by simp [hpc])
  have hs := h_C_w_ins_ismth_set hC
  have hC' := hC
  rcases hC' with hQ | hL
  · have hI : ∀ fp p, idxOf th.tblK th.minFp th.maxFp fp p = modK p th.tblK := fun fp p => oa_idxOf_regC _ _ _ fp p hQ
    try simp only [hie, hI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind
  · try simp only [hie, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind

@[veil]
theorem Cntns_C_w_scan_seen_ne (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Cntns.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_w_scan_seen_ne ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [C_w_scan_seen_ne, C_w_scan_set, C_w_scan_exp_set, C_w_scan_idx_lo] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg, seq_empty_length])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hie := h_C_w_scan_set hC w (Or.inl hpc)
  have hee := h_C_w_scan_exp_set hC w (Or.inl hpc)
  have hidx := h_C_w_scan_idx_lo hC w (Or.inl hpc)
  have hs := h_C_w_scan_seen_ne hC
  have hC' := hC
  rcases hC' with hQ | hL
  · have hI : ∀ fp p, idxOf th.tblK th.minFp th.maxFp fp p = modK p th.tblK := fun fp p => oa_idxOf_regC _ _ _ fp p hQ
    try simp only [hie, hee, minI, hI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind
  · try simp only [hie, hee, minI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind

@[veil]
theorem IsMth_C_w_ins_prefix_ne (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@IsMth.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_w_ins_prefix_ne ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [C_w_ins_prefix_ne, C_w_ins_ismth_set, C_w_ins_ismth_idx, C_w_ins_idx_lo, C_w_ins_set] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg, seq_empty_length])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hie := h_C_w_ins_set hC w (by simp [hpc])
  have hidx := h_C_w_ins_idx_lo hC w (by simp [hpc])
  have hs := h_C_w_ins_prefix_ne hC
  have hset := h_C_w_ins_ismth_set hC w (by simp [hpc]) hpc
  have hlt := h_C_w_ins_ismth_idx hC w (by simp [hpc]) hpc
  have hC' := hC
  rcases hC' with hQ | hL
  · have hI : ∀ fp p, idxOf th.tblK th.minFp th.maxFp fp p = modK p th.tblK := fun fp p => oa_idxOf_regC _ _ _ fp p hQ
    try simp only [hie, hI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind
  · try simp only [hie, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind

@[veil]
theorem Cas_C_th (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Cas.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_th ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_th, C_w_ins_set, OAC_fp] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg, seq_empty_length])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hie := h_C_w_ins_set hC w (by simp [hpc])
  have hs := h_C_th hC
  have hfp := h_fps_positive _ (h_OAC_fp w (by grind) (by grind))
  have habs : absI (st.fpOf w) = st.fpOf w := oa_absI_of_nonneg _ (by omega)
  have hC' := hC
  rcases hC' with hQ | hL
  · have hI : ∀ fp p, idxOf th.tblK th.minFp th.maxFp fp p = modK p th.tblK := fun fp p => oa_idxOf_regC _ _ _ fp p hQ
    try simp only [hie, hI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind
  · try simp only [hie, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind

@[veil]
theorem Cas_C_t1_probe (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Cas.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_t1_probe ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_t1_probe, C_w_ins_set, C_w_ins_idx_lo, C_w_ins_cas_idx, C_mx] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg, seq_empty_length])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hie := h_C_w_ins_set hC w (by simp [hpc])
  have hidx := h_C_w_ins_idx_lo hC w (by simp [hpc])
  have hnoEv : ∀ v, ¬st.pcOf v = PcNestedIns ∧ ¬st.pcOf v = PcSet := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_mx hC v
      constructor <;> intro hv <;> grind
  have hnoFl : ∀ v, ¬st.pcOf v = PcFlush := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_mx hC v
      intro hv; grind
  have hs := h_C_t1_probe hC hnoEv
  have hlt := h_C_w_ins_cas_idx hC w (by simp [hpc]) hpc
  have hC' := hC
  rcases hC' with hQ | hL
  · have hI : ∀ fp p, idxOf th.tblK th.minFp th.maxFp fp p = modK p th.tblK := fun fp p => oa_idxOf_regC _ _ _ fp p hQ
    try simp only [hie, hI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind
  · try simp only [hie, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind

@[veil]
theorem Cas_C_t1_prefix (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Cas.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_t1_prefix ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [C_t1_prefix, C_w_ins_set, C_w_ins_idx_lo, C_w_ins_cas_idx, C_w_ins_prefix_set, C_mx] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg, seq_empty_length])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hie := h_C_w_ins_set hC w (by simp [hpc])
  have hidx := h_C_w_ins_idx_lo hC w (by simp [hpc])
  have hnoEv : ∀ v, ¬st.pcOf v = PcNestedIns ∧ ¬st.pcOf v = PcSet := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_mx hC v
      constructor <;> intro hv <;> grind
  have hnoFl : ∀ v, ¬st.pcOf v = PcFlush := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_mx hC v
      intro hv; grind
  have hs := h_C_t1_prefix hC hnoEv
  have hlt := h_C_w_ins_cas_idx hC w (by simp [hpc]) hpc
  have hpf := h_C_w_ins_prefix_set hC w (by simp [hpc])
  have hinj : ∀ i j, 0 ≤ i → i < th.capL → 0 ≤ j → j < th.capL → modK i th.tblK = modK j th.tblK → i = j := fun i j h1 h2 h3 h4 h => oa_modK_inj i j _ h1 (by omega) h3 (by omega) h
  have hC' := hC
  rcases hC' with hQ | hL
  · have hI : ∀ fp p, idxOf th.tblK th.minFp th.maxFp fp p = modK p th.tblK := fun fp p => oa_idxOf_regC _ _ _ fp p hQ
    try simp only [hie, hI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind
  · try simp only [hie, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind

@[veil]
theorem Cas_C_t1_inhist (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Cas.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_t1_inhist ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [C_t1_inhist, C_w_ins_set, OAC_fp, C_mx] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg, seq_empty_length])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hie := h_C_w_ins_set hC w (by simp [hpc])
  have hnoEv : ∀ v, ¬st.pcOf v = PcNestedIns ∧ ¬st.pcOf v = PcSet := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_mx hC v
      constructor <;> intro hv <;> grind
  have hnoFl : ∀ v, ¬st.pcOf v = PcFlush := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_mx hC v
      intro hv; grind
  have hs := h_C_t1_inhist hC hnoEv
  have hfp := h_fps_positive _ (h_OAC_fp w (by grind) (by grind))
  have habs : absI (st.fpOf w) = st.fpOf w := oa_absI_of_nonneg _ (by omega)
  have hC' := hC
  rcases hC' with hQ | hL
  · have hI : ∀ fp p, idxOf th.tblK th.minFp th.maxFp fp p = modK p th.tblK := fun fp p => oa_idxOf_regC _ _ _ fp p hQ
    try simp only [hie, hI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind
  · try simp only [hie, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind

@[veil]
theorem Cas_C_w_ins_fp_set (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Cas.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_w_ins_fp_set ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [C_w_ins_fp_set, C_w_ins_set, C_w_ins_idx_lo, C_w_ins_cas_idx, C_w_ins_prefix_set] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg, seq_empty_length])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hie := h_C_w_ins_set hC w (by simp [hpc])
  have hidx := h_C_w_ins_idx_lo hC w (by simp [hpc])
  have hs := h_C_w_ins_fp_set hC
  have hlt := h_C_w_ins_cas_idx hC w (by simp [hpc]) hpc
  have hpf := h_C_w_ins_prefix_set hC w (by simp [hpc])
  have hinj : ∀ i j, 0 ≤ i → i < th.capL → 0 ≤ j → j < th.capL → modK i th.tblK = modK j th.tblK → i = j := fun i j h1 h2 h3 h4 h => oa_modK_inj i j _ h1 (by omega) h3 (by omega) h
  have hC' := hC
  rcases hC' with hQ | hL
  · have hI : ∀ fp p, idxOf th.tblK th.minFp th.maxFp fp p = modK p th.tblK := fun fp p => oa_idxOf_regC _ _ _ fp p hQ
    try simp only [hie, hI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind
  · try simp only [hie, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind

@[veil]
theorem Cas_C_w_ins_fp_pos (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Cas.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_w_ins_fp_pos ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [C_w_ins_fp_pos, C_w_ins_set, C_w_ins_idx_lo, C_w_ins_cas_idx, C_w_ins_prefix_pos, OAC_fp] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg, seq_empty_length])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hie := h_C_w_ins_set hC w (by simp [hpc])
  have hidx := h_C_w_ins_idx_lo hC w (by simp [hpc])
  have hs := h_C_w_ins_fp_pos hC
  have hlt := h_C_w_ins_cas_idx hC w (by simp [hpc]) hpc
  have hpf := h_C_w_ins_prefix_pos hC w (by simp [hpc])
  have hfpin := h_OAC_fp w (by grind) (by grind)
  have hinj : ∀ i j, 0 ≤ i → i < th.capL → 0 ≤ j → j < th.capL → modK i th.tblK = modK j th.tblK → i = j := fun i j h1 h2 h3 h4 h => oa_modK_inj i j _ h1 (by omega) h3 (by omega) h
  have hC' := hC
  rcases hC' with hQ | hL
  · have hI : ∀ fp p, idxOf th.tblK th.minFp th.maxFp fp p = modK p th.tblK := fun fp p => oa_idxOf_regC _ _ _ fp p hQ
    try simp only [hie, hI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind
  · try simp only [hie, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind

@[veil]
theorem NestedIns_C_th (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@NestedIns.ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_th ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_th] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg, seq_empty_length])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hs := h_C_th hC
  have hR : ∀ i, 1 ≤ modK i th.tblK ∧ modK i th.tblK ≤ th.tblK := fun i => oa_modK_range i _ h_k_positive
  have hC' := hC
  rcases hC' with hQ | hL
  · have hI : ∀ fp p, idxOf th.tblK th.minFp th.maxFp fp p = modK p th.tblK := fun fp p => oa_idxOf_regC _ _ _ fp p hQ
    try simp only [hI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind
  · try simp only [Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind

@[veil]
theorem StrIns_C_lo (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@StrIns.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_lo ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_lo, C_uh, C_t1_val] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg, seq_empty_length])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hnoEv : ∀ v, ¬st.pcOf v = PcNestedIns ∧ ¬st.pcOf v = PcSet := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_uh hC v w
      constructor <;> intro hv <;> grind
  have hs := h_C_lo hC
  have hval := h_C_t1_val hC hnoEv
  have hR : ∀ i, 1 ≤ modK i th.tblK ∧ modK i th.tblK ≤ th.tblK := fun i => oa_modK_range i _ h_k_positive
  have hC' := hC
  rcases hC' with hQ | hL
  · have hI : ∀ fp p, idxOf th.tblK th.minFp th.maxFp fp p = modK p th.tblK := fun fp p => oa_idxOf_regC _ _ _ fp p hQ
    try simp only [hI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind
  · try simp only [Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind

@[veil]
theorem StrIns_C_loh (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@StrIns.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_loh ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_loh, C_uh, C_t1_inhist] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg, seq_empty_length])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hnoEv : ∀ v, ¬st.pcOf v = PcNestedIns ∧ ¬st.pcOf v = PcSet := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_uh hC v w
      constructor <;> intro hv <;> grind
  have hs := h_C_loh hC
  have hinh := h_C_t1_inhist hC hnoEv
  have habs : ∀ a, absI a = a ∨ absI a = -a := oa_absI_cases
  have hR : ∀ i, 1 ≤ modK i th.tblK ∧ modK i th.tblK ≤ th.tblK := fun i => oa_modK_range i _ h_k_positive
  have hC' := hC
  rcases hC' with hQ | hL
  · have hI : ∀ fp p, idxOf th.tblK th.minFp th.maxFp fp p = modK p th.tblK := fun fp p => oa_idxOf_regC _ _ _ fp p hQ
    try simp only [hI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind
  · try simp only [Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind

@[veil]
theorem Insrt_C_w_ins_cas_exp (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Insrt.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_w_ins_cas_exp ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [C_w_ins_cas_exp, C_w_ins_set, C_w_ins_idx_lo, C_mx, C_t1_val] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg, seq_empty_length])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hie := h_C_w_ins_set hC w (by simp [hpc])
  have hidx := h_C_w_ins_idx_lo hC w (by simp [hpc])
  have hs := h_C_w_ins_cas_exp hC
  have hnoEv : ∀ v, ¬st.pcOf v = PcNestedIns ∧ ¬st.pcOf v = PcSet := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_mx hC v
      constructor <;> intro hv <;> grind
  have hnoFl : ∀ v, ¬st.pcOf v = PcFlush := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_mx hC v
      intro hv; grind
  have hval := h_C_t1_val hC hnoEv
  have hR : ∀ i, 1 ≤ modK i th.tblK ∧ modK i th.tblK ≤ th.tblK := fun i => oa_modK_range i _ h_k_positive
  have hC' := hC
  rcases hC' with hQ | hL
  · have hI : ∀ fp p, idxOf th.tblK th.minFp th.maxFp fp p = modK p th.tblK := fun fp p => oa_idxOf_regC _ _ _ fp p hQ
    try simp only [hie, hI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind
  · try simp only [hie, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind

@[veil]
theorem Flush_C_lo (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Flush.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_lo ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_lo, C_uh, C_t1_val] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg, seq_empty_length])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hnoEv : ∀ v, ¬st.pcOf v = PcNestedIns ∧ ¬st.pcOf v = PcSet := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_uh hC v w
      constructor <;> intro hv <;> grind
  have hs := h_C_lo hC
  have hval := h_C_t1_val hC hnoEv
  have hR : ∀ i, 1 ≤ modK i th.tblK ∧ modK i th.tblK ≤ th.tblK := fun i => oa_modK_range i _ h_k_positive
  have hC' := hC
  rcases hC' with hQ | hL
  · have hI : ∀ fp p, idxOf th.tblK th.minFp th.maxFp fp p = modK p th.tblK := fun fp p => oa_idxOf_regC _ _ _ fp p hQ
    try simp only [hI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind
  · try simp only [Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind

@[veil]
theorem Insrt_C_w_ins_ismth_pos (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Insrt.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_w_ins_ismth_pos ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [C_w_ins_ismth_pos, C_w_ins_set, C_w_ins_idx_lo, C_w_ins_ext, C_mx, C_nx, C_t1_val, C_t1_neg, OAC_fp] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg, seq_empty_length])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hie := h_C_w_ins_set hC w (by simp [hpc])
  have hidx := h_C_w_ins_idx_lo hC w (by simp [hpc])
  have hs := h_C_w_ins_ismth_pos hC
  have hnoEv : ∀ v, ¬st.pcOf v = PcNestedIns ∧ ¬st.pcOf v = PcSet := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_mx hC v
      constructor <;> intro hv <;> grind
  have hnoFl : ∀ v, ¬st.pcOf v = PcFlush := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_mx hC v
      intro hv; grind
  have hval := h_C_t1_val hC hnoEv
  have hneg := h_C_t1_neg hC hnoEv
  have hnx := h_C_nx hC hnoFl
  have hext := h_C_w_ins_ext hC w (by simp [hpc])
  have hfp := h_fps_positive _ (h_OAC_fp w (by grind) (by grind))
  have hR : ∀ i, 1 ≤ modK i th.tblK ∧ modK i th.tblK ≤ th.tblK := fun i => oa_modK_range i _ h_k_positive
  have hC' := hC
  rcases hC' with hQ | hL
  · have hI : ∀ fp p, idxOf th.tblK th.minFp th.maxFp fp p = modK p th.tblK := fun fp p => oa_idxOf_regC _ _ _ fp p hQ
    try simp only [hie, hI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind
  · try simp only [hie, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind

@[veil]
theorem Flush_C_loh (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Flush.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_loh ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_loh, C_uh, C_t1_inhist] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg, seq_empty_length])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hnoEv : ∀ v, ¬st.pcOf v = PcNestedIns ∧ ¬st.pcOf v = PcSet := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_uh hC v w
      constructor <;> intro hv <;> grind
  have hs := h_C_loh hC
  have hinh := h_C_t1_inhist hC hnoEv
  have habs : ∀ a, absI a = a ∨ absI a = -a := oa_absI_cases
  have hR : ∀ i, 1 ≤ modK i th.tblK ∧ modK i th.tblK ≤ th.tblK := fun i => oa_modK_range i _ h_k_positive
  have hC' := hC
  rcases hC' with hQ | hL
  · have hI : ∀ fp p, idxOf th.tblK th.minFp th.maxFp fp p = modK p th.tblK := fun fp p => oa_idxOf_regC _ _ _ fp p hQ
    try simp only [hI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind
  · try simp only [Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind

@[veil]
theorem Cntns_C_w_scan_seen_pos (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Cntns.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_w_scan_seen_pos ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [C_w_scan_seen_pos, C_w_scan_set, C_w_scan_exp_set, C_w_scan_idx_lo, C_mx, C_t1_val] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg, seq_empty_length])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hie := h_C_w_scan_set hC w (Or.inl hpc)
  have hee := h_C_w_scan_exp_set hC w (Or.inl hpc)
  have hidx := h_C_w_scan_idx_lo hC w (Or.inl hpc)
  have hs := h_C_w_scan_seen_pos hC
  have hnoEv : ∀ v, ¬st.pcOf v = PcNestedIns ∧ ¬st.pcOf v = PcSet := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_mx hC v
      constructor <;> intro hv <;> grind
  have hnoFl : ∀ v, ¬st.pcOf v = PcFlush := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_mx hC v
      intro hv; grind
  have hval := h_C_t1_val hC hnoEv
  have hR : ∀ i, 1 ≤ modK i th.tblK ∧ modK i th.tblK ≤ th.tblK := fun i => oa_modK_range i _ h_k_positive
  have hC' := hC
  rcases hC' with hQ | hL
  · have hI : ∀ fp p, idxOf th.tblK th.minFp th.maxFp fp p = modK p th.tblK := fun fp p => oa_idxOf_regC _ _ _ fp p hQ
    try simp only [hie, hee, minI, hI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind
  · try simp only [hie, hee, minI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind

@[veil]
theorem Duplicates_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
      (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub th) →
        (@B_tab ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
            (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT
            pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@OAT_hist ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
              (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT
              pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
            (@C_evh_evict ρ σ writer writer_dec_eq writer_inhabited (List Int)
                (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
                (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
                σ_sub ρ_sub th st) →
              (@C_t1_distinct ρ σ writer writer_dec_eq writer_inhabited (List Int)
                  (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
                  (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) →
                (@Duplicates ρ σ writer writer_dec_eq writer_inhabited (List Int)
                  (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
                  (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named (assumptions := [fps_positive, k_positive, l_nonneg, min_fp_member, max_fp_greatest])
  intro hev s t hs hst ht hes het
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  · have hnoEv : ∀ v, ¬st.pcOf v = PcNestedIns ∧ ¬st.pcOf v = PcSet := by
      intro v
      constructor <;> intro hv
      · exact absurd (h_C_evh_evict hC v (by simp [hv])) (by simp [hev])
      · exact absurd (h_C_evh_evict hC v (by simp [hv])) (by simp [hev])
    have hd := h_C_t1_distinct hC hnoEv
    grind
  · have hB := oa_regime_B _ _ _ _ h_k_positive (h_max_fp_greatest _ h_min_fp_member) h_l_nonneg hC
    have h1 := h_B_tab hB.1 hB.2 s hs (by omega)
    have h2 := h_B_tab hB.1 hB.2 t (by omega) ht
    have hh := h_OAT_hist
    have habs := oa_absI_of_nonneg
    grind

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
      (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub th) →
        (@B_ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
            (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT
            pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@B_hist_set ρ σ writer writer_dec_eq writer_inhabited (List Int)
              (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
              (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
              σ_sub ρ_sub th st) →
            (@B_hist_val ρ σ writer writer_dec_eq writer_inhabited (List Int)
                (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
                (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
                σ_sub ρ_sub th st) →
              (@B_tab ρ σ writer writer_dec_eq writer_inhabited (List Int)
                  (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
                  (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) →
                (@OAT_hist ρ σ writer writer_dec_eq writer_inhabited (List Int)
                    (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
                    (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                    χ_rep_lawful σ_sub ρ_sub th st) →
                  (@C_evh_evict ρ σ writer writer_dec_eq writer_inhabited (List Int)
                      (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
                      (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                      χ_rep_lawful σ_sub ρ_sub th st) →
                    (@C_nx ρ σ writer writer_dec_eq writer_inhabited (List Int)
                        (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
                        (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                        χ_rep_lawful σ_sub ρ_sub th st) →
                      (@C_t1_pos_ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
                          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
                          (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
                          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                          χ_rep_lawful σ_sub ρ_sub th st) →
                        (@C_t1_neg ρ σ writer writer_dec_eq writer_inhabited (List Int)
                            (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
                            (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
                            (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                            χ_rep_lawful σ_sub ρ_sub th st) →
                          (@C_t1_hist ρ σ writer writer_dec_eq writer_inhabited (List Int)
                              (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
                              (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
                              (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ
                              χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                            (@C_t1_probe ρ σ writer writer_dec_eq writer_inhabited (List Int)
                                (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
                                (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
                                (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ
                                χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                              (@Consistent ρ σ writer writer_dec_eq writer_inhabited (List Int)
                                (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
                                (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
                                (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ
                                χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named (assumptions := [fps_positive, k_positive, l_nonneg, min_fp_member, max_fp_greatest])
  intro hev e he
  have hin := h_OAT_hist e he
  have hepos := h_fps_positive e hin
  have habs : absI e = e := oa_absI_of_nonneg e (by omega)
  have habsn : absI (-e) = e := by rw [oa_absI_neg]; exact habs
  rw [habsn, habs]
  have hR : ∀ f p, 1 ≤ idxOf th.tblK th.minFp th.maxFp f p ∧ idxOf th.tblK th.minFp th.maxFp f p ≤ th.tblK :=
    fun f p => oa_idxOf_range _ _ _ f p h_k_positive
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  · have hnoEv : ∀ v, ¬st.pcOf v = PcNestedIns ∧ ¬st.pcOf v = PcSet := by
      intro v
      constructor <;> intro hv
      · exact absurd (h_C_evh_evict hC v (by simp [hv])) (by simp [hev])
      · exact absurd (h_C_evh_evict hC v (by simp [hv])) (by simp [hev])
    have hnoFl : ∀ v, ¬st.pcOf v = PcFlush := by
      intro v hv
      exact absurd (h_C_evh_evict hC v (by simp [hv])) (by simp [hev])
    have hnx := h_C_nx hC hnoFl
    have hpe := h_C_t1_pos_ext hC hnoEv
    have hng := h_C_t1_neg hC hnoEv
    have hhi := h_C_t1_hist hC hnoEv
    have hpr := h_C_t1_probe hC hnoEv
    refine ⟨?_, ?_, ?_⟩
    · intro x hx0 hxL hne hv i hi1 hi2 heq
      have := hpe _ (hR _ _).1 (hR _ _).2 hne (by rw [hv]; exact hin) i hi1 hi2
      exact this (by rw [heq, hv])
    · intro x hx0 hxL hne hv
      have := hng _ (hR _ _).1 (hR _ _).2 hne (by rw [hv, neg_neg]; exact hin)
      rw [hv, neg_neg] at this
      rcases this with h | ⟨i, hi1, hi2, _⟩
      · exact h
      · rw [hnx] at hi2; simp at hi2; omega
    · intro hnot
      rcases hhi e he with ⟨q, hq1, hq2, hqe, hqv⟩ | h
      · rcases oa_absI_cases (st.tableVal q) with h1 | h1
        · obtain ⟨k, hk0, hkL, hqk⟩ := hpr q hq1 hq2 hqe
          have hQ : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 := by
            rcases hC with h | h
            · exact h
            · omega
          have h2 := hnot k hk0 (by omega)
          rw [oa_idxOf_regC _ _ _ _ _ hQ, ← hqk] at h2
          exact absurd (h2 hqe) (by rw [← h1, hqv]; simp)
        · have hval : st.tableVal q = -e := by omega
          have := hng q hq1 hq2 hqe (by rw [hval, neg_neg]; exact hin)
          rw [hval, neg_neg] at this
          rcases this with h | ⟨i, hi1, hi2, _⟩
          · exact h
          · rw [hnx] at hi2; simp at hi2; omega
      · exact h
  · have hB := oa_regime_B _ _ _ _ h_k_positive (h_max_fp_greatest _ h_min_fp_member) h_l_nonneg hC
    have hext := h_B_ext hB.1 hB.2
    have hhs := h_B_hist_set hB.1 hB.2 e he
    have hhv := h_B_hist_val hB.1 hB.2 e he
    refine ⟨?_, ?_, ?_⟩
    · intro x _ _ _ _ i hi1 hi2
      rw [hext] at hi2; simp at hi2; omega
    · intro x hx0 hxL hne hv
      exfalso
      rcases h_B_tab hB.1 hB.2 _ (hR _ _).1 (hR _ _).2 with h | ⟨hh, _⟩
      · rw [h] at hne; simp at hne
      · rw [hv] at hh; have := h_fps_positive _ (h_OAT_hist _ hh); omega
    · intro hnot
      exfalso
      exact hnot 0 (le_refl 0) h_l_nonneg hhs hhv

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
      (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub th) →
        (@B_hist_set ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
            (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT
            pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@B_hist_val ρ σ writer writer_dec_eq writer_inhabited (List Int)
              (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
              (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
              σ_sub ρ_sub th st) →
            (@B_ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
                (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT
                pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
              (@B_ev ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
                  (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT
                  pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                (@B_tab ρ σ writer writer_dec_eq writer_inhabited (List Int)
                    (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
                    (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                    χ_rep_lawful σ_sub ρ_sub th st) →
                  (@OAT_hist ρ σ writer writer_dec_eq writer_inhabited (List Int)
                      (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
                      (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                      χ_rep_lawful σ_sub ρ_sub th st) →
                    (@C_evh_holder ρ σ writer writer_dec_eq writer_inhabited (List Int)
                        (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
                        (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                        χ_rep_lawful σ_sub ρ_sub th st) →
                      (@C_evh_evict ρ σ writer writer_dec_eq writer_inhabited (List Int)
                          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
                          (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
                          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                          χ_rep_lawful σ_sub ρ_sub th st) →
                        (@C_uh ρ σ writer writer_dec_eq writer_inhabited (List Int)
                            (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
                            (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
                            (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                            χ_rep_lawful σ_sub ρ_sub th st) →
                          (@C_nx ρ σ writer writer_dec_eq writer_inhabited (List Int)
                              (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
                              (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
                              (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ
                              χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                            (@C_e_tab_hist ρ σ writer writer_dec_eq writer_inhabited (List Int)
                                (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
                                (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
                                (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ
                                χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                              (@C_e_tab_neg ρ σ writer writer_dec_eq writer_inhabited (List Int)
                                  (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
                                  (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
                                  (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ
                                  χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                (@C_e_tab_probe ρ σ writer writer_dec_eq writer_inhabited (List Int)
                                    (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
                                    (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
                                    (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum
                                    χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                  (@C_t1_hist ρ σ writer writer_dec_eq writer_inhabited (List Int)
                                      (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
                                      (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
                                      (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited
                                      pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                    (@C_t1_probe ρ σ writer writer_dec_eq writer_inhabited (List Int)
                                        (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
                                        (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
                                        (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited
                                        pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                      (@C_th ρ σ writer writer_dec_eq writer_inhabited (List Int)
                                          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
                                          (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
                                          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited
                                          pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                        (@C_eh ρ σ writer writer_dec_eq writer_inhabited (List Int)
                                            (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
                                            (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
                                            (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited
                                            pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                          (@C_loh ρ σ writer writer_dec_eq writer_inhabited (List Int)
                                              (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
                                              (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
                                              (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited
                                              pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                                            (@Contains ρ σ writer writer_dec_eq writer_inhabited (List Int)
                                              (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
                                              (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
                                              (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited
                                              pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named (assumptions := [fps_positive, k_positive, l_nonneg, min_fp_member, max_fp_greatest])
  have hR : ∀ f p, 1 ≤ idxOf th.tblK th.minFp th.maxFp f p ∧ idxOf th.tblK th.minFp th.maxFp f p ≤ th.tblK :=
    fun f p => oa_idxOf_range _ _ _ f p h_k_positive
  have hnf1 : ¬ (PcNestedIns = PcFlush) := by grind
  have hnf2 : ¬ (PcSet = PcFlush) := by grind
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  · have hcell : ∀ e k, 0 ≤ k → k < th.capL → st.tableEmpty (modK k th.tblK) = false →
        absI (st.tableVal (modK k th.tblK)) = e →
        ∃ i, 0 ≤ i ∧ i ≤ th.capL ∧ st.tableEmpty (idxOf th.tblK th.minFp th.maxFp e i) = false ∧
          (st.tableVal (idxOf th.tblK th.minFp th.maxFp e i) = e ∨ st.tableVal (idxOf th.tblK th.minFp th.maxFp e i) = -e) := by
      intro e k hk0 hkL hne habs
      have hQ : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 := by
        rcases hC with h | h
        · exact h
        · omega
      refine ⟨k, hk0, by omega, ?_⟩
      rw [oa_idxOf_regC _ _ _ _ _ hQ]
      refine ⟨hne, ?_⟩
      rcases oa_absI_cases (st.tableVal (modK k th.tblK)) with h | h <;> omega
    constructor
    · intro e he
      have hin := h_OAT_hist e he
      have hepos := h_fps_positive e hin
      by_cases hNE : ∃ h, st.pcOf h = PcNestedIns ∨ st.pcOf h = PcSet
      · obtain ⟨h, hh⟩ := hNE
        have hev : st.evict = true := h_C_evh_evict hC h (by rcases hh with hh | hh <;> simp [hh])
        have hnoFl : ∀ v, ¬st.pcOf v = PcFlush := by
          intro v hv
          have hvh := h_C_uh hC v h (by simp [hv]) (by rcases hh with hh | hh <;> simp [hh])
          rw [hvh] at hv
          rcases hh with hh | hh <;> rw [hh] at hv
          · exact hnf1 hv
          · exact hnf2 hv
        have hnx := h_C_nx hC hnoFl
        rcases h_C_e_tab_hist hC h hh e he with ⟨q, hq1, hq2, hqne, hqv⟩ | hx
        · by_cases hqp : q = modK (st.ej h + 1) th.tblK
          · rw [if_pos hqp] at hqne hqv
            rcases oa_absI_cases (st.lo h) with h1 | h1
            · right; right
              exact ⟨⟨h, hqne, by omega⟩, by omega, hev⟩
            · have hle : -st.lo h = e := by omega
              have hneg := h_C_e_tab_neg hC h hh q hq1 hq2 (by rw [if_pos hqp]; exact hqne) (by rw [if_pos hqp, hle]; exact hin)
              rw [if_pos hqp, hle] at hneg
              rcases hneg with hx | ⟨i, hi1, hi2, _⟩
              · right; left; exact hx
              · rw [hnx] at hi2; simp at hi2; omega
          · rw [if_neg hqp] at hqne hqv
            obtain ⟨k, hk0, hkL, hqk⟩ := h_C_e_tab_probe hC h hh q hq1 hq2 (by rw [if_neg hqp]; exact hqne)
            left
            subst hqk
            exact hcell e k hk0 hkL hqne hqv
        · right; left; exact hx
      · have hnoEv : ∀ v, ¬st.pcOf v = PcNestedIns ∧ ¬st.pcOf v = PcSet := by
          intro v
          constructor <;> intro hv <;> exact hNE ⟨v, by simp [hv]⟩
        rcases h_C_t1_hist hC hnoEv e he with ⟨q, hq1, hq2, hqne, hqv⟩ | hx
        · obtain ⟨k, hk0, hkL, hqk⟩ := h_C_t1_probe hC hnoEv q hq1 hq2 hqne
          left
          subst hqk
          exact hcell e k hk0 hkL hqne hqv
        · right; left; exact hx
    · intro e hin hnh
      have hepos := h_fps_positive e hin
      refine ⟨?_, ?_, ?_⟩
      · intro x hx0 hxL hne
        have := h_C_th hC _ (hR _ _).1 (hR _ _).2 hne
        constructor <;> intro hv <;> rw [hv] at this
        · rw [oa_absI_of_nonneg e (by omega)] at this; simp_all
        · rw [oa_absI_neg, oa_absI_of_nonneg e (by omega)] at this; simp_all
      · intro x hx1 hx2 hxe
        have := h_C_eh hC x hx1 hx2
        rw [hxe] at this; simp_all
      · intro x hle hlo hne0
        exfalso
        rcases h_C_loh hC x with h | h | h | h
        · simp_all
        · omega
        · rw [hlo] at h; simp_all
        · rw [hlo] at h; have := h_fps_positive _ (h_OAT_hist _ h); omega
  · have hB := oa_regime_B _ _ _ _ h_k_positive (h_max_fp_greatest _ h_min_fp_member) h_l_nonneg hC
    constructor
    · intro e he
      left
      exact ⟨0, le_refl 0, h_l_nonneg, h_B_hist_set hB.1 hB.2 e he, Or.inl (h_B_hist_val hB.1 hB.2 e he)⟩
    · intro e hin hnh
      have hepos := h_fps_positive e hin
      refine ⟨?_, ?_, ?_⟩
      · intro x hx0 hxL hne
        rcases h_B_tab hB.1 hB.2 _ (hR _ _).1 (hR _ _).2 with h | ⟨hh, _⟩
        · rw [h] at hne; simp at hne
        · constructor <;> intro hv <;> rw [hv] at hh
          · simp_all
          · have := h_fps_positive _ (h_OAT_hist _ hh); omega
      · intro x hx1 hx2; rw [h_B_ext hB.1 hB.2] at hx2; simp at hx2; omega
      · intro _ _ _ _; exact h_B_ev hB.1 hB.2

@[veil]
theorem EndWEv_C_wc (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@EndWEv.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_wc ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_wc, OAC_stack_full] (assumptions := [writer_idx_range, writer_idx_injective])
  have hnn : ∀ a, 0 ≤ th.writerIdx a := fun a => (h_writer_idx_range a).1
  intro hpc
  repeat' (first | apply And.intro | intro _ | split)
  all_goals (
    rename_i hC2 hs
    first
    | (refine oa_wc_frame th.writerIdx _ _ _ ?_ (fun s => h_C_wc s hC2) s hs
       intro w1; by_cases h : w = w1 <;> grind)
    | (refine oa_wc_add th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) s hs <;> grind)
    | (refine oa_wc_remove th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) s hs <;> grind)
    | grind)

@[veil]
theorem PickDone_C_wc (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ]
    [PickDone_dec_0 : veil_delta% @OpenAddress.PickDone._veil_dec_type_0 writer (List Int) pcT χ χ_rep] :
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@PickDone.ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub PickDone_dec_0 w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_wc ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_wc, OAC_stack_full] (assumptions := [writer_idx_range, writer_idx_injective])
  have hnn : ∀ a, 0 ≤ th.writerIdx a := fun a => (h_writer_idx_range a).1
  intro hpc
  repeat' (first | apply And.intro | intro _ | split)
  all_goals (
    rename_i hC2 hs
    first
    | (refine oa_wc_frame th.writerIdx _ _ _ ?_ (fun s => h_C_wc s hC2) s hs
       intro w1; by_cases h : w = w1 <;> grind)
    | (refine oa_wc_add th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) s hs <;> grind)
    | (refine oa_wc_remove th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) s hs <;> grind)
    | grind)

@[veil]
theorem Cntns_C_wc (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Cntns.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_wc ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_wc, OAC_stack_full] (assumptions := [writer_idx_range, writer_idx_injective])
  have hnn : ∀ a, 0 ≤ th.writerIdx a := fun a => (h_writer_idx_range a).1
  intro hpc
  repeat' (first | apply And.intro | intro _ | split)
  all_goals (
    rename_i hC2 hs
    first
    | (refine oa_wc_frame th.writerIdx _ _ _ ?_ (fun s => h_C_wc s hC2) s hs
       intro w1; by_cases h : w = w1 <;> grind)
    | (refine oa_wc_add th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) s hs <;> grind)
    | (refine oa_wc_remove th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) s hs <;> grind)
    | grind)

@[veil]
theorem PickChoose_C_wc (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ]
    [PickChoose_dec_0 : veil_delta% @OpenAddress.PickChoose._veil_dec_type_0 writer (List Int) pcT χ χ_rep] :
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@PickChoose.ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub PickChoose_dec_0 w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_wc ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_wc, OAC_stack_full] (assumptions := [writer_idx_range, writer_idx_injective])
  have hnn : ∀ a, 0 ≤ th.writerIdx a := fun a => (h_writer_idx_range a).1
  intro hpc
  repeat' (first | apply And.intro | intro _ | split)
  all_goals (
    rename_i hC2 hs
    first
    | (refine oa_wc_frame th.writerIdx _ _ _ ?_ (fun s => h_C_wc s hC2) _ hs
       clear h_C_wc hs
       intro w1; by_cases h : w = w1 <;> grind)
    | (refine oa_wc_add th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | (refine oa_wc_remove th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | grind)

@[veil]
theorem ChkSnc_C_wc (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@ChkSnc.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_wc ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_wc, OAC_stack_full] (assumptions := [writer_idx_range, writer_idx_injective])
  have hnn : ∀ a, 0 ≤ th.writerIdx a := fun a => (h_writer_idx_range a).1
  intro hpc
  repeat' (first | apply And.intro | intro _ | split)
  all_goals (
    rename_i hC2 hs
    first
    | (refine oa_wc_frame th.writerIdx _ _ _ ?_ (fun s => h_C_wc s hC2) _ hs
       clear h_C_wc hs
       intro w1; by_cases h : w = w1 <;> grind)
    | (refine oa_wc_add th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | (refine oa_wc_remove th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | grind)

@[veil]
theorem Put_C_wc (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Put.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_wc ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_wc, OAC_stack_full] (assumptions := [writer_idx_range, writer_idx_injective])
  have hnn : ∀ a, 0 ≤ th.writerIdx a := fun a => (h_writer_idx_range a).1
  intro hpc
  repeat' (first | apply And.intro | intro _ | split)
  all_goals (
    rename_i hC2 hs
    first
    | (refine oa_wc_frame th.writerIdx _ _ _ ?_ (fun s => h_C_wc s hC2) _ hs
       clear h_C_wc hs
       intro w1; by_cases h : w = w1 <;> grind)
    | (refine oa_wc_add th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | (refine oa_wc_remove th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | grind)

@[veil]
theorem OnSnc_C_wc (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    [σ_sub : IsSubStateOf (@State χ) σ] [ρ_sub : IsSubReaderOf (@Theory writer (List Int) pcT) ρ]
    [OnSnc_dec_0 :
      veil_delta%
        @OpenAddress.OnSnc._veil_dec_type_0 writer χ (List Int) (@_root_.OpenAddress.proof_inst.fingerprints) pcT
          χ_rep] :
    ∀ (w : writer),
      Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
        (@OnSnc.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub OnSnc_dec_0 w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_wc ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_wc, OAC_stack_full] (assumptions := [writer_idx_range, writer_idx_injective])
  have hnn : ∀ a, 0 ≤ th.writerIdx a := fun a => (h_writer_idx_range a).1
  intro hpc
  repeat' (first | apply And.intro | intro _ | split)
  all_goals (
    rename_i hC2 hs
    first
    | (refine oa_wc_frame th.writerIdx _ _ _ ?_ (fun s => h_C_wc s hC2) _ hs
       clear h_C_wc hs
       intro w1; by_cases h : w = w1 <;> grind)
    | (refine oa_wc_add th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | (refine oa_wc_remove th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | grind)

@[veil]
theorem TryEv_C_wc (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@TryEv.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_wc ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_wc, OAC_stack_full] (assumptions := [writer_idx_range, writer_idx_injective])
  have hnn : ∀ a, 0 ≤ th.writerIdx a := fun a => (h_writer_idx_range a).1
  intro hpc
  repeat' (first | apply And.intro | intro _ | split)
  all_goals (
    rename_i hC2 hs
    first
    | (refine oa_wc_frame th.writerIdx _ _ _ ?_ (fun s => h_C_wc s hC2) _ hs
       clear h_C_wc hs
       intro w1; by_cases h : w = w1 <;> grind)
    | (refine oa_wc_add th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | (refine oa_wc_remove th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | grind)

@[veil]
theorem IsMth_C_wc (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@IsMth.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_wc ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_wc, OAC_stack_full] (assumptions := [writer_idx_range, writer_idx_injective])
  have hnn : ∀ a, 0 ≤ th.writerIdx a := fun a => (h_writer_idx_range a).1
  intro hpc
  repeat' (first | apply And.intro | intro _ | split)
  all_goals (
    rename_i hC2 hs
    first
    | (refine oa_wc_frame th.writerIdx _ _ _ ?_ (fun s => h_C_wc s hC2) _ hs
       clear h_C_wc hs
       intro w1; by_cases h : w = w1 <;> grind)
    | (refine oa_wc_add th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | (refine oa_wc_remove th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | grind)

@[veil]
theorem Cas_C_wc (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Cas.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_wc ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_wc, OAC_stack_full] (assumptions := [writer_idx_range, writer_idx_injective])
  have hnn : ∀ a, 0 ≤ th.writerIdx a := fun a => (h_writer_idx_range a).1
  intro hpc
  repeat' (first | apply And.intro | intro _ | split)
  all_goals (
    rename_i hC2 hs
    first
    | (refine oa_wc_frame th.writerIdx _ _ _ ?_ (fun s => h_C_wc s hC2) _ hs
       clear h_C_wc hs
       intro w1; by_cases h : w = w1 <;> grind)
    | (refine oa_wc_add th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | (refine oa_wc_remove th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | grind)

@[veil]
theorem Insrt_C_wc (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Insrt.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_wc ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_wc, OAC_stack_full] (assumptions := [writer_idx_range, writer_idx_injective])
  have hnn : ∀ a, 0 ≤ th.writerIdx a := fun a => (h_writer_idx_range a).1
  intro hpc
  repeat' (first | apply And.intro | intro _ | split)
  all_goals (
    rename_i hC2 hs
    first
    | (refine oa_wc_frame th.writerIdx _ _ _ ?_ (fun s => h_C_wc s hC2) _ hs
       clear h_C_wc hs
       intro w1; by_cases h : w = w1 <;> grind)
    | (refine oa_wc_add th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | (refine oa_wc_remove th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | grind)

@[veil]
theorem WaitIns_C_wc (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@WaitIns.ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_wc ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_wc, OAC_stack_full] (assumptions := [writer_idx_range, writer_idx_injective])
  have hnn : ∀ a, 0 ≤ th.writerIdx a := fun a => (h_writer_idx_range a).1
  intro hpc
  repeat' (first | apply And.intro | intro _ | split)
  all_goals (
    rename_i hC2 hs
    first
    | (refine oa_wc_frame th.writerIdx _ _ _ ?_ (fun s => h_C_wc s hC2) _ hs
       clear h_C_wc hs
       intro w1; by_cases h : w = w1 <;> grind)
    | (refine oa_wc_add th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | (refine oa_wc_remove th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | grind)

@[veil]
theorem EndEv_C_wc (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@EndEv.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_wc ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_wc, OAC_stack_full] (assumptions := [writer_idx_range, writer_idx_injective])
  have hnn : ∀ a, 0 ≤ th.writerIdx a := fun a => (h_writer_idx_range a).1
  intro hpc
  repeat' (first | apply And.intro | intro _ | split)
  all_goals (
    rename_i hC2 hs
    first
    | (refine oa_wc_frame th.writerIdx _ _ _ ?_ (fun s => h_C_wc s hC2) _ hs
       clear h_C_wc hs
       intro w1; by_cases h : w = w1 <;> grind)
    | (refine oa_wc_add th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | (refine oa_wc_remove th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | grind)

@[veil]
theorem StrIns_C_wc (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@StrIns.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_wc ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_wc, OAC_stack_full] (assumptions := [writer_idx_range, writer_idx_injective])
  have hnn : ∀ a, 0 ≤ th.writerIdx a := fun a => (h_writer_idx_range a).1
  intro hpc
  repeat' (first | apply And.intro | intro _ | split)
  all_goals (
    rename_i hC2 hs
    first
    | (refine oa_wc_frame th.writerIdx _ _ _ ?_ (fun s => h_C_wc s hC2) _ hs
       clear h_C_wc hs
       intro w1; by_cases h : w = w1 <;> grind)
    | (refine oa_wc_add th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | (refine oa_wc_remove th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | grind)

@[veil]
theorem NestedIns_C_wc (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@NestedIns.ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_wc ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_wc, OAC_stack_full] (assumptions := [writer_idx_range, writer_idx_injective])
  have hnn : ∀ a, 0 ≤ th.writerIdx a := fun a => (h_writer_idx_range a).1
  intro hpc
  repeat' (first | apply And.intro | intro _ | split)
  all_goals (
    rename_i hC2 hs
    first
    | (refine oa_wc_frame th.writerIdx _ _ _ ?_ (fun s => h_C_wc s hC2) _ hs
       clear h_C_wc hs
       intro w1; by_cases h : w = w1 <;> grind)
    | (refine oa_wc_add th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | (refine oa_wc_remove th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | grind)

@[veil]
theorem SetCell_C_wc (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@SetCell.ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_wc ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_wc, OAC_stack_full] (assumptions := [writer_idx_range, writer_idx_injective])
  have hnn : ∀ a, 0 ≤ th.writerIdx a := fun a => (h_writer_idx_range a).1
  intro hpc
  repeat' (first | apply And.intro | intro _ | split)
  all_goals (
    rename_i hC2 hs
    first
    | (refine oa_wc_frame th.writerIdx _ _ _ ?_ (fun s => h_C_wc s hC2) _ hs
       clear h_C_wc hs
       intro w1; by_cases h : w = w1 <;> grind)
    | (refine oa_wc_add th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | (refine oa_wc_remove th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | grind)

@[veil]
theorem Flush_C_wc (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Flush.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_wc ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_wc, OAC_stack_full] (assumptions := [writer_idx_range, writer_idx_injective])
  have hnn : ∀ a, 0 ≤ th.writerIdx a := fun a => (h_writer_idx_range a).1
  intro hpc
  repeat' (first | apply And.intro | intro _ | split)
  all_goals (
    rename_i hC2 hs
    first
    | (refine oa_wc_frame th.writerIdx _ _ _ ?_ (fun s => h_C_wc s hC2) _ hs
       clear h_C_wc hs
       intro w1; by_cases h : w = w1 <;> grind)
    | (refine oa_wc_add th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | (refine oa_wc_remove th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | grind)

@[veil]
theorem Rtrn_C_wc (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Rtrn.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_wc ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_wc, OAC_stack_full] (assumptions := [writer_idx_range, writer_idx_injective])
  have hnn : ∀ a, 0 ≤ th.writerIdx a := fun a => (h_writer_idx_range a).1
  intro hpc
  repeat' (first | apply And.intro | intro _ | split)
  all_goals (
    rename_i hC2 hs
    first
    | (refine oa_wc_frame th.writerIdx _ _ _ ?_ (fun s => h_C_wc s hC2) _ hs
       clear h_C_wc hs
       intro w1; by_cases h : w = w1 <;> grind)
    | (refine oa_wc_add th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | (refine oa_wc_remove th.writerIdx _ _ _ w h_writer_idx_injective hnn ?_ ?_ ?_ (fun s => h_C_wc s hC2) _ hs <;> clear h_C_wc hs <;> grind)
    | grind)

@[veil]
theorem WaitIns_C_mx (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@WaitIns.ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_mx ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_wc, C_mx] (assumptions := [writer_idx_range, writer_idx_injective, card_reader_nonneg])
  intro hpc hcnt hC e he w1 hw1e
  have hall := oa_wc_all th.writerIdx (fun v => st.pcOf v = PcWaitEv ∨ st.pcOf v = PcEndWEv) st.waitCnt th.cardWriter th.cardReader w
    h_writer_idx_injective h_writer_idx_range h_card_reader_nonneg hcnt (by simp only [hpc]; grind) (fun s => h_C_wc s hC)
  by_cases hew : e = w
  · subst hew
    have hw1 : ¬ e = w1 := fun h => hw1e h.symm
    simp only [if_neg hw1]
    left; exact hall w1 hw1e
  · have hwe : ¬ w = e := fun h => hew h.symm
    simp [hwe] at he
    have := h_C_mx hC e (by grind) w hwe
    exfalso; grind

@[veil]
theorem initializer_C_wc (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
    Veil.VeilM.meetsSpecificationIfSuccessfulAssuming
      (@initializer.ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
        (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
        (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
        ρ_sub)
      (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
        (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
        pcT_inhabited pcT_Enum ρ_sub)
      (fun _ _ => True)
      (@C_wc ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
        (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
        pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named
  intro _ hs
  have hne : ¬ (PcPick = PcWaitEv ∨ PcPick = PcEndWEv) := by grind
  have hcard : s.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro k hk
    exact hne ((hs k).mp hk).2
  simp [hcard]

@[veil]
theorem NestedIns_C_e_tab_inhist (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@NestedIns.ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_e_tab_inhist ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [C_e_tab_inhist, C_uh] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have honly : ∀ v, v ≠ w → ¬(st.pcOf v = PcNestedIns ∨ st.pcOf v = PcSet) := by
    intro v hvw hv
    have := h_C_uh hC v w (by rcases hv with hv | hv <;> simp [hv]) (by simp [hpc])
    exact hvw this
  have hs := h_C_e_tab_inhist hC w (Or.inl hpc)
  have hR : ∀ i, 1 ≤ modK i th.tblK ∧ modK i th.tblK ≤ th.tblK := fun i => oa_modK_range i _ h_k_positive
  have hsucc : 2 ≤ th.tblK → modK (st.ej w) th.tblK ≠ modK (st.ej w + 1) th.tblK := fun h => oa_modK_succ_ne _ _ h
  have hK1 : th.tblK = 1 → ∀ i, modK i th.tblK = 1 := fun h i => by have := hR i; omega
  clear h_C_uh h_C_e_tab_inhist
  repeat' (first | apply And.intro | intro _ | split)
  all_goals (try simp only [Int.sub_add_cancel] at *)
  all_goals grind

@[veil]
theorem NestedIns_C_e_tab_distinct (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@NestedIns.ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_e_tab_distinct ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [C_e_tab_distinct, C_uh] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have honly : ∀ v, v ≠ w → ¬(st.pcOf v = PcNestedIns ∨ st.pcOf v = PcSet) := by
    intro v hvw hv
    have := h_C_uh hC v w (by rcases hv with hv | hv <;> simp [hv]) (by simp [hpc])
    exact hvw this
  have hs := h_C_e_tab_distinct hC w (Or.inl hpc)
  have hR : ∀ i, 1 ≤ modK i th.tblK ∧ modK i th.tblK ≤ th.tblK := fun i => oa_modK_range i _ h_k_positive
  have hsucc : 2 ≤ th.tblK → modK (st.ej w) th.tblK ≠ modK (st.ej w + 1) th.tblK := fun h => oa_modK_succ_ne _ _ h
  have hK1 : th.tblK = 1 → ∀ i, modK i th.tblK = 1 := fun h i => by have := hR i; omega
  clear h_C_uh h_C_e_tab_distinct
  repeat' (first | apply And.intro | intro _ | split)
  all_goals (try simp only [Int.sub_add_cancel] at *)
  all_goals grind

@[veil]
theorem NestedIns_C_e_tab_pos_ext (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@NestedIns.ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_e_tab_pos_ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [C_e_tab_pos_ext, C_uh] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have honly : ∀ v, v ≠ w → ¬(st.pcOf v = PcNestedIns ∨ st.pcOf v = PcSet) := by
    intro v hvw hv
    have := h_C_uh hC v w (by rcases hv with hv | hv <;> simp [hv]) (by simp [hpc])
    exact hvw this
  have hs := h_C_e_tab_pos_ext hC w (Or.inl hpc)
  have hR : ∀ i, 1 ≤ modK i th.tblK ∧ modK i th.tblK ≤ th.tblK := fun i => oa_modK_range i _ h_k_positive
  have hsucc : 2 ≤ th.tblK → modK (st.ej w) th.tblK ≠ modK (st.ej w + 1) th.tblK := fun h => oa_modK_succ_ne _ _ h
  have hK1 : th.tblK = 1 → ∀ i, modK i th.tblK = 1 := fun h i => by have := hR i; omega
  clear h_C_uh h_C_e_tab_pos_ext
  repeat' (first | apply And.intro | intro _ | split)
  all_goals (try simp only [Int.sub_add_cancel] at *)
  all_goals grind

@[veil]
theorem NestedIns_C_e_tab_hist (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@NestedIns.ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_e_tab_hist ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [C_e_tab_hist, C_uh] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have honly : ∀ v, v ≠ w → ¬(st.pcOf v = PcNestedIns ∨ st.pcOf v = PcSet) := by
    intro v hvw hv
    have := h_C_uh hC v w (by rcases hv with hv | hv <;> simp [hv]) (by simp [hpc])
    exact hvw this
  have hs := h_C_e_tab_hist hC w (Or.inl hpc)
  have hR : ∀ i, 1 ≤ modK i th.tblK ∧ modK i th.tblK ≤ th.tblK := fun i => oa_modK_range i _ h_k_positive
  have hsucc : 2 ≤ th.tblK → modK (st.ej w) th.tblK ≠ modK (st.ej w + 1) th.tblK := fun h => oa_modK_succ_ne _ _ h
  have hK1 : th.tblK = 1 → ∀ i, modK i th.tblK = 1 := fun h i => by have := hR i; omega
  clear h_C_uh h_C_e_tab_hist
  split
  · rename_i hcond
    have hK2 : 2 ≤ th.tblK := by
      by_contra hK
      have h1 := hK1 (by omega)
      simp only [h1] at hcond
      omega
    have hne := hsucc hK2
    split
    all_goals (
      intro _ e he f hf
      have hew : e = w := by
        by_contra hne'
        exact honly e hne' (by grind)
      subst e
      simp only [eq_self_iff_true, if_true, Int.sub_add_cancel]
      rcases hs f hf with ⟨q0, hq1, hq2, hqne, hqv⟩ | hx
      · left
        by_cases h1 : q0 = modK (st.ej w + 1) th.tblK
        · exact ⟨modK (st.ej w) th.tblK, (hR _).1, (hR _).2, by grind, by grind⟩
        · by_cases h2 : q0 = modK (st.ej w) th.tblK
          · exact ⟨modK (st.ej w + 1) th.tblK, (hR _).1, (hR _).2, by grind, by grind⟩
          · exact ⟨q0, hq1, hq2, by grind, by grind⟩
      · right; exact hx)
  · intro _ e he f hf
    have hew : e = w := by
      by_contra hne'
      exact honly e hne' (by grind)
    subst e
    exact hs f hf

@[veil]
theorem ChkSnc_C_w_ins_fp_pos (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@ChkSnc.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_w_ins_fp_pos ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [C_w_ins_fp_pos, C_mx, C_nx, C_t1_neg, C_t1_val, C_t1_prefix] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hnoEv : ∀ v, ¬st.pcOf v = PcNestedIns ∧ ¬st.pcOf v = PcSet := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_mx hC v
      constructor <;> intro hv <;> grind
  have hnoFl : ∀ v, ¬st.pcOf v = PcFlush := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_mx hC v
      intro hv; grind
  have hval := h_C_t1_val hC hnoEv
  have hneg := h_C_t1_neg hC hnoEv
  have hpre := h_C_t1_prefix hC hnoEv
  have hnx := h_C_nx hC hnoFl
  have hs := h_C_w_ins_fp_pos hC
  have hR : ∀ i, 1 ≤ modK i th.tblK ∧ modK i th.tblK ≤ th.tblK := fun i => oa_modK_range i _ h_k_positive
  clear h_C_mx h_C_t1_val h_C_t1_neg h_C_t1_prefix h_C_nx h_C_w_ins_fp_pos
  have hC' := hC
  rcases hC' with hQ | hL
  · have hI : ∀ fp p, idxOf th.tblK th.minFp th.maxFp fp p = modK p th.tblK := fun fp p => oa_idxOf_regC _ _ _ fp p hQ
    try simp only [hI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind
  · try simp only [Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind

@[veil]
theorem Cas_C_w_scan_fp (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Cas.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_w_scan_fp ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [C_w_scan_fp, C_w_scan_prefix, C_w_scan_seen_pos, C_w_scan_onsnc, C_w_scan_idx_lo, C_w_scan_set, C_w_ins_set, C_w_ins_idx_lo, C_w_ins_cas_idx, C_w_ins_prefix_set, C_w_ins_prefix_pos, C_w_ins_cas_exp, OAC_fp] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hie := h_C_w_ins_set hC w (by simp [hpc])
  have hidx := h_C_w_ins_idx_lo hC w (by simp [hpc])
  have hlt := h_C_w_ins_cas_idx hC w (by simp [hpc]) hpc
  have hscan := h_C_w_scan_fp hC
  have hpfx := h_C_w_scan_prefix hC
  have hseen := h_C_w_scan_seen_pos hC
  have honsnc := h_C_w_scan_onsnc hC
  have hsidx := h_C_w_scan_idx_lo hC
  have hpset := h_C_w_ins_prefix_set hC w (by simp [hpc])
  have hppos := h_C_w_ins_prefix_pos hC w (by simp [hpc])
  have hcas := h_C_w_ins_cas_exp hC w (by simp [hpc]) hpc
  have hfpin := h_OAC_fp w (by grind) (by grind)
  have hfp := h_fps_positive _ hfpin
  have hR : ∀ i, 1 ≤ modK i th.tblK ∧ modK i th.tblK ≤ th.tblK := fun i => oa_modK_range i _ h_k_positive
  have hinj : ∀ i j, 0 ≤ i → i < th.capL → 0 ≤ j → j < th.capL → modK i th.tblK = modK j th.tblK → i = j := fun i j h1 h2 h3 h4 h => oa_modK_inj i j _ h1 (by omega) h3 (by omega) h
  clear h_C_w_scan_fp h_C_w_scan_prefix h_C_w_scan_seen_pos h_C_w_scan_onsnc h_C_w_scan_idx_lo h_C_w_scan_set h_C_w_ins_set h_C_w_ins_idx_lo h_C_w_ins_cas_idx h_C_w_ins_prefix_set h_C_w_ins_prefix_pos h_C_w_ins_cas_exp h_OAC_fp
  have hC' := hC
  rcases hC' with hQ | hL
  · have hI : ∀ fp p, idxOf th.tblK th.minFp th.maxFp fp p = modK p th.tblK := fun fp p => oa_idxOf_regC _ _ _ fp p hQ
    try simp only [hie, hI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind
  · try simp only [hie, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind

@[veil]
theorem Insrt_B_cas (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Insrt.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@B_cas ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [B_cas, B_tab, B_idx, B_i0_zero, OAT_hist] (assumptions := [fps_positive, k_positive])
  intro hpc
  by_cases hB : 1 ≤ (th.tblK - 1) / (th.maxFp - th.minFp) ∧ 1 ≤ th.capL
  case neg =>
    rcases not_and_or.mp hB with h | h <;> simp only [h, false_implies, implies_true, ite_self, and_self, forall_const]
  have hie := h_B_idx hB.1 hB.2 w
  have hi0 := h_B_i0_zero hB.1 hB.2 w (by simp [hpc])
  have hs := h_B_cas hB.1 hB.2
  have htab := h_B_tab hB.1 hB.2
  have hRI : ∀ f p, 1 ≤ idxOf th.tblK th.minFp th.maxFp f p ∧ idxOf th.tblK th.minFp th.maxFp f p ≤ th.tblK := fun f p => oa_idxOf_range _ _ _ f p h_k_positive
  have hcap := hB.2
  have hh := h_OAT_hist
  clear h_B_idx h_B_i0_zero h_B_tab h_B_cas h_OAT_hist
  try simp only [hie, hi0, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
  repeat' (first | apply And.intro | intro _ | split)
  all_goals grind

@[veil]
theorem Cas_C_t1_distinct (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Cas.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_t1_distinct ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [C_t1_distinct, C_w_ins_set, C_w_ins_idx_lo, C_w_ins_cas_idx, C_w_ins_prefix_ne, C_w_ins_prefix_pos, C_w_ins_fp_set, C_w_ins_fp_pos, C_w_ins_ext, C_w_ins_cas_exp, C_t1_neg, C_t1_probe, C_mx, C_nx, OAC_fp] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hie := h_C_w_ins_set hC w (by simp [hpc])
  have hnoEv : ∀ v, ¬st.pcOf v = PcNestedIns ∧ ¬st.pcOf v = PcSet := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_mx hC v
      constructor <;> intro hv <;> grind
  have hnoFl : ∀ v, ¬st.pcOf v = PcFlush := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_mx hC v
      intro hv; grind
  have hidx := h_C_w_ins_idx_lo hC w (by simp [hpc])
  have hlt := h_C_w_ins_cas_idx hC w (by simp [hpc]) hpc
  have hs := h_C_t1_distinct hC hnoEv
  have hneg := h_C_t1_neg hC hnoEv
  have hprobe := h_C_t1_probe hC hnoEv
  have hnx := h_C_nx hC hnoFl
  have hpne := h_C_w_ins_prefix_ne hC w (by simp [hpc])
  have hppos := h_C_w_ins_prefix_pos hC w (by simp [hpc])
  have hfset := h_C_w_ins_fp_set hC w (by simp [hpc])
  have hfpos := h_C_w_ins_fp_pos hC w (by simp [hpc])
  have hext := h_C_w_ins_ext hC w (by simp [hpc])
  have hcas := h_C_w_ins_cas_exp hC w (by simp [hpc]) hpc
  have hfpin := h_OAC_fp w (by grind) (by grind)
  have hfp := h_fps_positive _ hfpin
  have habs : absI (st.fpOf w) = st.fpOf w := oa_absI_of_nonneg _ (by omega)
  have habsc : ∀ a, absI a = a ∨ absI a = -a := oa_absI_cases
  have hR : ∀ i, 1 ≤ modK i th.tblK ∧ modK i th.tblK ≤ th.tblK := fun i => oa_modK_range i _ h_k_positive
  have hinj : ∀ i j, 0 ≤ i → i < th.capL → 0 ≤ j → j < th.capL → modK i th.tblK = modK j th.tblK → i = j := fun i j h1 h2 h3 h4 h => oa_modK_inj i j _ h1 (by omega) h3 (by omega) h
  have hnofp : (st.tableEmpty (modK (st.idxOfW w) th.tblK) = true ∧ st.expectedEmpty w = true) ∨
      (st.tableEmpty (modK (st.idxOfW w) th.tblK) = false ∧ st.expectedEmpty w = false ∧ st.tableVal (modK (st.idxOfW w) th.tblK) = st.expectedOf w) →
      ∀ r, 1 ≤ r → r ≤ th.tblK → r ≠ modK (st.idxOfW w) th.tblK → st.tableEmpty r = false →
        st.tableVal r ≠ st.fpOf w ∧ st.tableVal r ≠ -st.fpOf w := by
    intro hcond r hr1 hr2 hrp hre
    obtain ⟨k, hk0, hkL, hrk⟩ := hprobe r hr1 hr2 hre
    subst hrk
    constructor
    · intro hv
      rcases lt_trichotomy k (st.idxOfW w) with hk | hk | hk
      · exact hpne k hk0 hk hv
      · exact hrp (by rw [hk])
      · have h1 := hfset k hk0 hkL hre hv (st.idxOfW w) hidx hk
        have h2 := hfpos k hk0 hkL hre hv (st.idxOfW w) hidx hk
        grind
    · intro hv
      have h3 := hneg _ hr1 hr2 hre (by rw [hv, neg_neg]; exact hfpin)
      rw [hv, neg_neg] at h3
      rcases h3 with ⟨i, hi1, hi2, hi3⟩ | ⟨i, hi1, hi2, _⟩
      · exact hext i hi1 hi2 hi3
      · rw [hnx] at hi2; simp at hi2; omega
  clear h_C_mx h_C_t1_distinct h_C_t1_neg h_C_t1_probe h_C_nx h_C_w_ins_prefix_ne h_C_w_ins_prefix_pos h_C_w_ins_fp_set h_C_w_ins_fp_pos h_C_w_ins_ext h_C_w_ins_cas_exp h_OAC_fp
  have hC' := hC
  rcases hC' with hQ | hL
  · have hI : ∀ fp p, idxOf th.tblK th.minFp th.maxFp fp p = modK p th.tblK := fun fp p => oa_idxOf_regC _ _ _ fp p hQ
    try simp only [hie, hI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind
  · try simp only [hie, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
    repeat' (first | apply And.intro | intro _ | split)
    all_goals grind

@[veil]
theorem Insrt_B_mth_val (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Insrt.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@B_mth_val ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [B_mth_val, B_tab, B_idx, B_i0_zero, OAT_hist, OAC_fp] (assumptions := [fps_positive, k_positive, fps_two_elements, min_fp_least, max_fp_greatest])
  intro hpc
  by_cases hB : 1 ≤ (th.tblK - 1) / (th.maxFp - th.minFp) ∧ 1 ≤ th.capL
  case neg =>
    rcases not_and_or.mp hB with h | h <;> simp only [h, false_implies, implies_true, ite_self, and_self, forall_const]
  have hie := h_B_idx hB.1 hB.2 w
  have hi0 := h_B_i0_zero hB.1 hB.2 w (by simp [hpc])
  have hs := h_B_mth_val hB.1 hB.2
  have htab := h_B_tab hB.1 hB.2
  have hRI : ∀ f p, 1 ≤ idxOf th.tblK th.minFp th.maxFp f p ∧ idxOf th.tblK th.minFp th.maxFp f p ≤ th.tblK := fun f p => oa_idxOf_range _ _ _ f p h_k_positive
  have hcap := hB.2
  have hh := h_OAT_hist
  have hmm : th.minFp < th.maxFp := by
    obtain ⟨x, y, hxy, hx, hy⟩ := h_fps_two_elements
    have := h_min_fp_least x hx
    have := h_min_fp_least y hy
    have := h_max_fp_greatest x hx
    have := h_max_fp_greatest y hy
    omega
  have hinj : ∀ x y, th.inFps x = true → th.inFps y = true → idxOf th.tblK th.minFp th.maxFp x 0 = idxOf th.tblK th.minFp th.maxFp y 0 → x = y :=
    fun x y hx hy h => oa_home_inj _ _ _ x y h_k_positive hmm hB.1 (h_min_fp_least x hx) (h_max_fp_greatest x hx) (h_min_fp_least y hy) (h_max_fp_greatest y hy) h
  have hfpin := h_OAC_fp w (by grind) (by grind)
  clear h_B_idx h_B_i0_zero h_B_tab h_B_mth_val h_OAT_hist h_OAC_fp h_fps_two_elements h_min_fp_least h_max_fp_greatest
  try simp only [hie, hi0, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false]
  repeat' (first | apply And.intro | intro _ | split)
  all_goals grind

@[veil]
theorem Cas_C_t1_hist (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Cas.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_t1_hist ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_t1_hist, C_w_ins_set, C_w_ins_cas_exp, C_t1_neg, C_mx, C_nx, OAC_fp, OAT_hist, C_w_ins_idx_lo, C_w_ins_cas_idx] (assumptions := [fps_positive, k_positive, two_l_le_k, l_nonneg])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hie := h_C_w_ins_set hC w (by simp [hpc])
  have hnoEv : ∀ v, ¬st.pcOf v = PcNestedIns ∧ ¬st.pcOf v = PcSet := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_mx hC v
      constructor <;> intro hv <;> grind
  have hnoFl : ∀ v, ¬st.pcOf v = PcFlush := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_mx hC v
      intro hv; grind
  have hs := h_C_t1_hist hC hnoEv
  have hneg := h_C_t1_neg hC hnoEv
  have hnx := h_C_nx hC hnoFl
  have hcas := h_C_w_ins_cas_exp hC w (by simp [hpc]) hpc
  have hfpin := h_OAC_fp w (by grind) (by grind)
  have hfp := h_fps_positive _ hfpin
  have habs : absI (st.fpOf w) = st.fpOf w := oa_absI_of_nonneg _ (by omega)
  have habsc : ∀ a, absI a = a ∨ absI a = -a := oa_absI_cases
  have hh := h_OAT_hist
  have hR : ∀ i, 1 ≤ modK i th.tblK ∧ modK i th.tblK ≤ th.tblK := fun i => oa_modK_range i _ h_k_positive
  have hRI : ∀ f p, 1 ≤ idxOf th.tblK th.minFp th.maxFp f p ∧ idxOf th.tblK th.minFp th.maxFp f p ≤ th.tblK := fun f p => oa_idxOf_range _ _ _ f p h_k_positive
  clear h_C_mx h_C_t1_hist h_C_t1_neg h_C_nx h_C_w_ins_cas_exp h_OAC_fp h_OAT_hist
  have hC' := hC
  rcases hC' with hQ | hL
  · have hI : ∀ fp p, idxOf th.tblK th.minFp th.maxFp fp p = modK p th.tblK := fun fp p => oa_idxOf_regC _ _ _ fp p hQ
    simp only [hie, hI, Bool.false_eq_true, false_or, or_false, true_implies, true_and, if_false, ite_false, false_implies, if_true, ite_true, not_false_eq_true]
    intro anyPos anyCellVal
    refine ⟨?_, ?_⟩
    all_goals (
      split
      · rename_i hcond
        intro _ _ f hf
        by_cases hff : st.fpOf w = f
        · subst hff
          left
          exact ⟨modK (st.idxOfW w) th.tblK, (hR _).1, (hR _).2, by simp, by simp [habs]⟩
        · rcases hs f (hf hff) with ⟨q0, hq1, hq2, hqne, hqv⟩ | hx
          · by_cases hq0 : modK (st.idxOfW w) th.tblK = q0
            · right; subst hq0; grind
            · left; exact ⟨q0, hq1, hq2, by simp [hq0, hqne], by simp [hq0, hqv]⟩
          · right; exact hx
      · intro _ _ f hf
        exact hs f hf)
  · exfalso
    have h1 := h_C_w_ins_cas_idx hC w (by simp [hpc]) hpc
    have h2 := h_C_w_ins_idx_lo hC w (by simp [hpc])
    omega

@[veil]
theorem Flush_C_th (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Flush.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_th ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_th] (assumptions := [fps_positive, k_positive, seq_rank_zero, seq_rank_step, seq_select_length, seq_select_entry, seq_concat_left, seq_concat_right, seq_append_before, seq_append_last])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hs := h_C_th hC
  have habsn : ∀ a, absI (a * -1) = absI a := oa_absI_mul_neg_one
  have hR : ∀ i, 1 ≤ modK i th.tblK ∧ modK i th.tblK ≤ th.tblK := fun i => oa_modK_range i _ h_k_positive
  clear h_C_th
  repeat' (first | apply And.intro | intro _ | split)
  all_goals grind

@[veil]
theorem Flush_C_t1_inhist (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Flush.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_t1_inhist ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [C_t1_inhist, C_uh] (assumptions := [fps_positive, k_positive, seq_rank_zero, seq_rank_step, seq_select_length, seq_select_entry, seq_concat_left, seq_concat_right, seq_append_before, seq_append_last])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hnoEv : ∀ v, ¬st.pcOf v = PcNestedIns ∧ ¬st.pcOf v = PcSet := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_uh hC v w
      constructor <;> intro hv <;> grind
  have hs := h_C_t1_inhist hC hnoEv
  have habsn : ∀ a, absI (a * -1) = absI a := oa_absI_mul_neg_one
  have hR : ∀ i, 1 ≤ modK i th.tblK ∧ modK i th.tblK ≤ th.tblK := fun i => oa_modK_range i _ h_k_positive
  clear h_C_t1_inhist h_C_uh
  repeat' (first | apply And.intro | intro _ | split)
  all_goals grind

@[veil]
theorem Flush_C_t1_distinct (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Flush.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_t1_distinct ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [C_t1_distinct, C_uh] (assumptions := [fps_positive, k_positive, seq_rank_zero, seq_rank_step, seq_select_length, seq_select_entry, seq_concat_left, seq_concat_right, seq_append_before, seq_append_last])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hnoEv : ∀ v, ¬st.pcOf v = PcNestedIns ∧ ¬st.pcOf v = PcSet := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_uh hC v w
      constructor <;> intro hv <;> grind
  have hs := h_C_t1_distinct hC hnoEv
  have habsn : ∀ a, absI (a * -1) = absI a := oa_absI_mul_neg_one
  have hR : ∀ i, 1 ≤ modK i th.tblK ∧ modK i th.tblK ≤ th.tblK := fun i => oa_modK_range i _ h_k_positive
  clear h_C_t1_distinct h_C_uh
  repeat' (first | apply And.intro | intro _ | split)
  all_goals grind

@[veil]
theorem Flush_C_eh (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Flush.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_eh ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_eh, C_nh] (assumptions := [fps_positive, k_positive, seq_rank_zero, seq_rank_step, seq_select_length, seq_select_entry, seq_concat_left, seq_concat_right, seq_append_before, seq_append_last])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have he := h_C_eh hC
  have hn := h_C_nh hC
  split
  case isTrue =>
    first | exact fun _ => he | (split <;> exact fun _ => he)
  case isFalse =>
    intro _ i hi1 hi2
    by_cases hnx : st.newexternal = []
    · subst hnx
      simp only [if_true, List.nil_append, List.length_nil, Nat.cast_zero, Int.zero_add] at hi2 ⊢
      exact he i hi1 hi2
    · simp only [hnx, if_false] at hi2 ⊢
      have hF := oa_selF th.seqSelect th.seqRank h_seq_rank_zero h_seq_rank_step h_seq_select_length h_seq_select_entry st.external (TLA.listNth st.newexternal ↑st.newexternal.length) 0
      by_cases hi : i ≤ ↑st.newexternal.length
      · rw [h_seq_concat_left _ _ i hi1 hi]; exact hn i hi1 hi
      · rw [h_seq_concat_right _ _ i (by omega) hi2]
        obtain ⟨j, hj1, hj2, _, hj⟩ := hF.1 (i - ↑st.newexternal.length) (by omega) (by omega)
        rw [hj]; exact he j hj1 hj2

@[veil]
theorem Flush_C_t1_neg (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Flush.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_t1_neg ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_t1_neg, C_uh, C_mg] (assumptions := [fps_positive, k_positive, seq_rank_zero, seq_rank_step, seq_select_length, seq_select_entry, seq_concat_left, seq_concat_right, seq_append_before, seq_append_last])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hnoEv : ∀ v, ¬st.pcOf v = PcNestedIns ∧ ¬st.pcOf v = PcSet := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_uh hC v w
      constructor <;> intro hv <;> grind
  have hneg := h_C_t1_neg hC hnoEv
  have hmg := h_C_mg hC
  clear h_C_t1_neg h_C_mg h_C_uh
  set L := (if st.newexternal = [] then 0 else TLA.listNth st.newexternal ↑st.newexternal.length) with hL
  set v := st.tableVal (modK (st.ei w) th.tblK) with hv
  by_cases hle : st.ei w ≤ th.tblK + th.capL
  · simp only [hle, ↓reduceIte]
    split
    · set sel := th.seqSelect st.external L v true with hsel
      intro _ _ q hq1 hq2 hqe hqin
      by_cases hqp : modK (st.ei w) th.tblK = q
      · subst hqp
        simp only [eq_self_iff_true, ↓reduceIte, neg_neg] at hqin ⊢
        right
        refine ⟨↑st.newexternal.length + (↑sel.length + 1), by omega, le_refl _, ?_⟩
        have h1 := h_seq_concat_right st.newexternal (sel ++ [v]) (↑st.newexternal.length + (↑sel.length + 1)) (by omega)
          (by simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]; omega)
        rw [h1]
        have e : ↑st.newexternal.length + (↑sel.length + 1) - ↑st.newexternal.length = (↑sel.length : Int) + 1 := by omega
        rw [e, h_seq_append_last]
      · simp only [hqp, ↓reduceIte] at hqin ⊢
        rcases hneg q hq1 hq2 hqe hqin with hx | ⟨i, hi1, hi2, hi3⟩
        · left; exact hx
        · right
          refine ⟨i, hi1, by omega, ?_⟩
          rw [h_seq_concat_left _ _ i hi1 hi2]; exact hi3
    · intro _ _ q hq1 hq2 hqe hqin
      exact hneg q hq1 hq2 hqe hqin
  · simp only [hle, ↓reduceIte]
    intro _ _ q hq1 hq2 hqe hqin
    left
    rcases hneg q hq1 hq2 hqe hqin with ⟨j, hj1, hj2, hj3⟩ | ⟨i, hi1, hi2, hi3⟩
    · by_cases hnx : st.newexternal = []
      · simp only [hnx, eq_self_iff_true, ↓reduceIte, List.nil_append, List.length_nil, Nat.cast_zero, Int.zero_add]
        exact ⟨j, hj1, hj2, hj3⟩
      · simp only [hnx, ↓reduceIte]
        by_cases hjL : TLA.listNth st.external j ≤ L
        · obtain ⟨i, hi1, hi2, hi3⟩ := hmg j hj1 hj2 hjL
          refine ⟨i, hi1, by omega, ?_⟩
          rw [h_seq_concat_left _ _ i hi1 hi2, hi3, hj3]
        · have hF := oa_selF th.seqSelect th.seqRank h_seq_rank_zero h_seq_rank_step h_seq_select_length h_seq_select_entry st.external L 0
          obtain ⟨m, hm1, hm2, hm3⟩ := hF.2.1 j hj1 hj2 (by omega)
          refine ⟨↑st.newexternal.length + m, by omega, by omega, ?_⟩
          rw [h_seq_concat_right st.newexternal (th.seqSelect st.external L 0 false) (↑st.newexternal.length + m) (by omega) (by omega)]
          have e : (↑st.newexternal.length : Int) + m - ↑st.newexternal.length = m := by omega
          rw [e]
          rw [hm3, hj3]
    · by_cases hnx : st.newexternal = []
      · rw [hnx] at hi2; simp at hi2; omega
      · simp only [hnx, ↓reduceIte]
        refine ⟨i, hi1, by omega, ?_⟩
        rw [h_seq_concat_left _ _ i hi1 hi2]; exact hi3

@[veil]
theorem Flush_C_mg (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Flush.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_mg ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_mg, C_nh, C_eh, OAT_hist, OAS_nx] (assumptions := [fps_positive, k_positive, l_nonneg, min_fp_member, max_fp_greatest, seq_rank_zero, seq_rank_step, seq_select_length, seq_select_entry, seq_concat_left, seq_concat_right, seq_append_before, seq_append_last])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hsnx := h_OAS_nx
  have hnh := h_C_nh hC
  have heh := h_C_eh hC
  have hmg := h_C_mg hC
  have hhist := h_OAT_hist
  have hR : ∀ i, 1 ≤ modK i th.tblK ∧ modK i th.tblK ≤ th.tblK := fun i => oa_modK_range i _ h_k_positive
  set L := (if st.newexternal = [] then 0 else TLA.listNth st.newexternal ↑st.newexternal.length) with hL
  set v := st.tableVal (modK (st.ei w) th.tblK) with hv
  have hT := oa_selT th.seqSelect th.seqRank h_seq_rank_zero h_seq_rank_step h_seq_select_length h_seq_select_entry st.external L v
  have hF := oa_selF th.seqSelect th.seqRank h_seq_rank_zero h_seq_rank_step h_seq_select_length h_seq_select_entry st.external L 0
  set sel := th.seqSelect st.external L v true with hsel
  set lg := th.seqSelect st.external L 0 false with hlg
  have hLeq : st.newexternal ≠ [] → L = TLA.listNth st.newexternal ↑st.newexternal.length := by
    intro hne; rw [hL]; simp only [hne, ↓reduceIte]
  have hLnil : st.newexternal = [] → L = 0 := by
    intro he; rw [hL]; simp only [he, eq_self_iff_true, ↓reduceIte]
  have hselr : ∀ m, 1 ≤ m → m ≤ (↑sel.length : Int) → L < TLA.listNth sel m ∧ TLA.listNth sel m < v := by
    intro m h1 h2
    obtain ⟨k, hk1, hk2, ⟨hlo, hhi⟩, hk⟩ := hT.1 m h1 h2
    rw [hk]; exact ⟨hlo, hhi⟩
  have hlgr : ∀ m, 1 ≤ m → m ≤ (↑lg.length : Int) → L < TLA.listNth lg m := by
    intro m h1 h2
    obtain ⟨k, hk1, hk2, hlo, hk⟩ := hF.1 m h1 h2
    rw [hk]; exact hlo
  have hZ : ∀ i, 1 ≤ i → i ≤ (↑st.newexternal.length : Int) + (↑sel.length + 1) →
      (i ≤ ↑st.newexternal.length ∧ TLA.listNth (st.newexternal ++ (sel ++ [v])) i = TLA.listNth st.newexternal i) ∨
      (↑st.newexternal.length < i ∧ i ≤ ↑st.newexternal.length + ↑sel.length ∧
        TLA.listNth (st.newexternal ++ (sel ++ [v])) i = TLA.listNth sel (i - ↑st.newexternal.length)) ∨
      (i = ↑st.newexternal.length + (↑sel.length + 1) ∧ TLA.listNth (st.newexternal ++ (sel ++ [v])) i = v) := by
    intro i h1 h2
    by_cases hA : i ≤ ↑st.newexternal.length
    · left; exact ⟨hA, h_seq_concat_left _ _ i h1 hA⟩
    · have hr := h_seq_concat_right st.newexternal (sel ++ [v]) i (by omega)
        (by simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]; omega)
      by_cases hB : i ≤ ↑st.newexternal.length + ↑sel.length
      · right; left
        refine ⟨by omega, hB, ?_⟩
        rw [hr, h_seq_append_before _ _ _ (by omega) (by omega)]
      · right; right
        refine ⟨by omega, ?_⟩
        rw [hr]
        have e : i - ↑st.newexternal.length = (↑sel.length : Int) + 1 := by omega
        rw [e, h_seq_append_last]
  have hLmax : ∀ i, 1 ≤ i → i ≤ (↑st.newexternal.length : Int) → TLA.listNth st.newexternal i ≤ L := by
    intro i h1 h2
    have hne : st.newexternal ≠ [] := by intro he; rw [he] at h2; simp at h2; omega
    rw [hLeq hne]
    rcases lt_or_eq_of_le h2 with h | h
    · exact le_of_lt (hsnx i h1 h2 _ (by omega) (le_refl _) h)
    · rw [h]
  have hL0 : 0 ≤ L := by
    by_cases he : st.newexternal = []
    · rw [hLnil he]
    · rw [hLeq he]
      have hlen : (1 : Int) ≤ ↑st.newexternal.length := by
        have : st.newexternal.length ≠ 0 := fun h => he (List.eq_nil_of_length_eq_zero h)
        omega
      have := h_fps_positive _ (hhist _ (hnh _ hlen (le_refl _)))
      omega
  by_cases hle : st.ei w ≤ th.tblK + th.capL
  · simp only [hle, ↓reduceIte]
    split
    · rename_i hcond
      intro _ i hi1 hi2 hle'
      have hne0 : ¬ ((↑st.newexternal.length : Int) + (↑sel.length + 1) = 0) := by omega
      simp only [hne0, ↓reduceIte] at hle'
      have hlast := hZ (↑st.newexternal.length + (↑sel.length + 1)) (by omega) (le_refl _)
      rcases hlast with ⟨a1, _⟩ | ⟨a1, a2, _⟩ | ⟨_, e3⟩
      · omega
      · omega
      · rw [e3] at hle'
        by_cases h1 : TLA.listNth st.external i ≤ L
        · obtain ⟨j, hj1, hj2, hj3⟩ := hmg i hi1 hi2 h1
          exact ⟨j, hj1, by omega, by rw [h_seq_concat_left _ _ j hj1 hj2]; exact hj3⟩
        · by_cases h2 : TLA.listNth st.external i < v
          · obtain ⟨m, hm1, hm2, hm3⟩ := hT.2.1 i hi1 hi2 (by omega) h2
            refine ⟨↑st.newexternal.length + m, by omega, by omega, ?_⟩
            rcases hZ (↑st.newexternal.length + m) (by omega) (by omega) with ⟨b1, _⟩ | ⟨_, _, e2⟩ | ⟨b1, _⟩
            · omega
            · rw [e2]
              have e : (↑st.newexternal.length : Int) + m - ↑st.newexternal.length = m := by omega
              rw [e]; exact hm3
            · omega
          · refine ⟨↑st.newexternal.length + (↑sel.length + 1), by omega, le_refl _, ?_⟩
            rw [e3]; omega
    · intro _; exact hmg
  · simp only [hle, ↓reduceIte]
    intro _ i hi1 hi2 hle'
    exfalso
    by_cases hnx : st.newexternal = []
    · simp only [hnx, eq_self_iff_true, ↓reduceIte, List.nil_append, List.length_nil, Nat.cast_zero, Int.zero_add] at hi2 hle'
      have := h_fps_positive _ (hhist _ (heh i hi1 hi2)); omega
    · simp only [hnx, eq_self_iff_true, ↓reduceIte, List.length_nil, Nat.cast_zero] at hi2 hle'
      by_cases hA : i ≤ ↑st.newexternal.length
      · rw [h_seq_concat_left _ _ i hi1 hA] at hle'
        have := h_fps_positive _ (hhist _ (hnh i hi1 hA)); omega
      · rw [h_seq_concat_right _ _ i (by omega) hi2] at hle'
        obtain ⟨k, hk1, hk2, _, hk⟩ := hF.1 (i - ↑st.newexternal.length) (by omega) (by omega)
        rw [hk] at hle'
        have := h_fps_positive _ (hhist _ (heh k hk1 hk2)); omega

@[veil]
theorem Flush_OAS_nx (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Flush.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@OAS_nx ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [OAS_nx, OAS_ext, C_nh, OAT_hist, B_pc] (assumptions := [fps_positive, k_positive, l_nonneg, min_fp_member, max_fp_greatest, seq_rank_zero, seq_rank_step, seq_select_length, seq_select_entry, seq_concat_left, seq_concat_right, seq_append_before, seq_append_last])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    exfalso
    have hB := oa_regime_B _ _ _ _ h_k_positive (h_max_fp_greatest _ h_min_fp_member) h_l_nonneg hC
    have := h_B_pc hB.1 hB.2 w
    grind
  have hsnx := h_OAS_nx
  have hsext := h_OAS_ext
  have hnh := h_C_nh hC
  have hhist := h_OAT_hist
  have hR : ∀ i, 1 ≤ modK i th.tblK ∧ modK i th.tblK ≤ th.tblK := fun i => oa_modK_range i _ h_k_positive
  set L := (if st.newexternal = [] then 0 else TLA.listNth st.newexternal ↑st.newexternal.length) with hL
  set v := st.tableVal (modK (st.ei w) th.tblK) with hv
  have hT := oa_selT th.seqSelect th.seqRank h_seq_rank_zero h_seq_rank_step h_seq_select_length h_seq_select_entry st.external L v
  have hF := oa_selF th.seqSelect th.seqRank h_seq_rank_zero h_seq_rank_step h_seq_select_length h_seq_select_entry st.external L 0
  set sel := th.seqSelect st.external L v true with hsel
  set lg := th.seqSelect st.external L 0 false with hlg
  have hLeq : st.newexternal ≠ [] → L = TLA.listNth st.newexternal ↑st.newexternal.length := by
    intro hne; rw [hL]; simp only [hne, ↓reduceIte]
  have hLnil : st.newexternal = [] → L = 0 := by
    intro he; rw [hL]; simp only [he, eq_self_iff_true, ↓reduceIte]
  have hselr : ∀ m, 1 ≤ m → m ≤ (↑sel.length : Int) → L < TLA.listNth sel m ∧ TLA.listNth sel m < v := by
    intro m h1 h2
    obtain ⟨k, hk1, hk2, ⟨hlo, hhi⟩, hk⟩ := hT.1 m h1 h2
    rw [hk]; exact ⟨hlo, hhi⟩
  have hlgr : ∀ m, 1 ≤ m → m ≤ (↑lg.length : Int) → L < TLA.listNth lg m := by
    intro m h1 h2
    obtain ⟨k, hk1, hk2, hlo, hk⟩ := hF.1 m h1 h2
    rw [hk]; exact hlo
  have hZ : ∀ i, 1 ≤ i → i ≤ (↑st.newexternal.length : Int) + (↑sel.length + 1) →
      (i ≤ ↑st.newexternal.length ∧ TLA.listNth (st.newexternal ++ (sel ++ [v])) i = TLA.listNth st.newexternal i) ∨
      (↑st.newexternal.length < i ∧ i ≤ ↑st.newexternal.length + ↑sel.length ∧
        TLA.listNth (st.newexternal ++ (sel ++ [v])) i = TLA.listNth sel (i - ↑st.newexternal.length)) ∨
      (i = ↑st.newexternal.length + (↑sel.length + 1) ∧ TLA.listNth (st.newexternal ++ (sel ++ [v])) i = v) := by
    intro i h1 h2
    by_cases hA : i ≤ ↑st.newexternal.length
    · left; exact ⟨hA, h_seq_concat_left _ _ i h1 hA⟩
    · have hr := h_seq_concat_right st.newexternal (sel ++ [v]) i (by omega)
        (by simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]; omega)
      by_cases hB : i ≤ ↑st.newexternal.length + ↑sel.length
      · right; left
        refine ⟨by omega, hB, ?_⟩
        rw [hr, h_seq_append_before _ _ _ (by omega) (by omega)]
      · right; right
        refine ⟨by omega, ?_⟩
        rw [hr]
        have e : i - ↑st.newexternal.length = (↑sel.length : Int) + 1 := by omega
        rw [e, h_seq_append_last]
  have hLmax : ∀ i, 1 ≤ i → i ≤ (↑st.newexternal.length : Int) → TLA.listNth st.newexternal i ≤ L := by
    intro i h1 h2
    have hne : st.newexternal ≠ [] := by intro he; rw [he] at h2; simp at h2; omega
    rw [hLeq hne]
    rcases lt_or_eq_of_le h2 with h | h
    · exact le_of_lt (hsnx i h1 h2 _ (by omega) (le_refl _) h)
    · rw [h]
  have hL0 : 0 ≤ L := by
    by_cases he : st.newexternal = []
    · rw [hLnil he]
    · rw [hLeq he]
      have hlen : (1 : Int) ≤ ↑st.newexternal.length := by
        have : st.newexternal.length ≠ 0 := fun h => he (List.eq_nil_of_length_eq_zero h)
        omega
      have := h_fps_positive _ (hhist _ (hnh _ hlen (le_refl _)))
      omega
  by_cases hle : st.ei w ≤ th.tblK + th.capL
  · simp only [hle, ↓reduceIte]
    split
    · rename_i hcond
      intro i hi1 hi2 j hj1 hj2 hij
      rcases hZ i hi1 hi2 with ⟨a1, e1⟩ | ⟨a1, a2, e1⟩ | ⟨a1, e1⟩ <;>
      rcases hZ j hj1 hj2 with ⟨b1, e2⟩ | ⟨b1, b2, e2⟩ | ⟨b1, e2⟩ <;> rw [e1, e2]
      · exact hsnx i hi1 a1 j hj1 b1 hij
      · have := hLmax i hi1 a1
        have := hselr (j - ↑st.newexternal.length) (by omega) (by omega)
        omega
      · have := hLmax i hi1 a1
        have := hcond.2.1
        omega
      · omega
      · exact hT.2.2 hsext (i - ↑st.newexternal.length) (by omega) (by omega) (j - ↑st.newexternal.length) (by omega) (by omega) (by omega)
      · have := hselr (i - ↑st.newexternal.length) (by omega) (by omega)
        omega
      · omega
      · omega
      · omega
    · exact hsnx
  · simp only [hle, ↓reduceIte]
    intro i hi1 hi2
    first | omega | (simp at hi2; omega)

@[veil]
theorem Flush_OAS_ext (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Flush.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@OAS_ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [OAS_nx, OAS_ext, C_nh, OAT_hist, B_pc] (assumptions := [fps_positive, k_positive, l_nonneg, min_fp_member, max_fp_greatest, seq_rank_zero, seq_rank_step, seq_select_length, seq_select_entry, seq_concat_left, seq_concat_right, seq_append_before, seq_append_last])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    exfalso
    have hB := oa_regime_B _ _ _ _ h_k_positive (h_max_fp_greatest _ h_min_fp_member) h_l_nonneg hC
    have := h_B_pc hB.1 hB.2 w
    grind
  have hsnx := h_OAS_nx
  have hsext := h_OAS_ext
  have hnh := h_C_nh hC
  have hhist := h_OAT_hist
  have hR : ∀ i, 1 ≤ modK i th.tblK ∧ modK i th.tblK ≤ th.tblK := fun i => oa_modK_range i _ h_k_positive
  set L := (if st.newexternal = [] then 0 else TLA.listNth st.newexternal ↑st.newexternal.length) with hL
  set v := st.tableVal (modK (st.ei w) th.tblK) with hv
  have hT := oa_selT th.seqSelect th.seqRank h_seq_rank_zero h_seq_rank_step h_seq_select_length h_seq_select_entry st.external L v
  have hF := oa_selF th.seqSelect th.seqRank h_seq_rank_zero h_seq_rank_step h_seq_select_length h_seq_select_entry st.external L 0
  set sel := th.seqSelect st.external L v true with hsel
  set lg := th.seqSelect st.external L 0 false with hlg
  have hLeq : st.newexternal ≠ [] → L = TLA.listNth st.newexternal ↑st.newexternal.length := by
    intro hne; rw [hL]; simp only [hne, ↓reduceIte]
  have hLnil : st.newexternal = [] → L = 0 := by
    intro he; rw [hL]; simp only [he, eq_self_iff_true, ↓reduceIte]
  have hselr : ∀ m, 1 ≤ m → m ≤ (↑sel.length : Int) → L < TLA.listNth sel m ∧ TLA.listNth sel m < v := by
    intro m h1 h2
    obtain ⟨k, hk1, hk2, ⟨hlo, hhi⟩, hk⟩ := hT.1 m h1 h2
    rw [hk]; exact ⟨hlo, hhi⟩
  have hlgr : ∀ m, 1 ≤ m → m ≤ (↑lg.length : Int) → L < TLA.listNth lg m := by
    intro m h1 h2
    obtain ⟨k, hk1, hk2, hlo, hk⟩ := hF.1 m h1 h2
    rw [hk]; exact hlo
  have hZ : ∀ i, 1 ≤ i → i ≤ (↑st.newexternal.length : Int) + (↑sel.length + 1) →
      (i ≤ ↑st.newexternal.length ∧ TLA.listNth (st.newexternal ++ (sel ++ [v])) i = TLA.listNth st.newexternal i) ∨
      (↑st.newexternal.length < i ∧ i ≤ ↑st.newexternal.length + ↑sel.length ∧
        TLA.listNth (st.newexternal ++ (sel ++ [v])) i = TLA.listNth sel (i - ↑st.newexternal.length)) ∨
      (i = ↑st.newexternal.length + (↑sel.length + 1) ∧ TLA.listNth (st.newexternal ++ (sel ++ [v])) i = v) := by
    intro i h1 h2
    by_cases hA : i ≤ ↑st.newexternal.length
    · left; exact ⟨hA, h_seq_concat_left _ _ i h1 hA⟩
    · have hr := h_seq_concat_right st.newexternal (sel ++ [v]) i (by omega)
        (by simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]; omega)
      by_cases hB : i ≤ ↑st.newexternal.length + ↑sel.length
      · right; left
        refine ⟨by omega, hB, ?_⟩
        rw [hr, h_seq_append_before _ _ _ (by omega) (by omega)]
      · right; right
        refine ⟨by omega, ?_⟩
        rw [hr]
        have e : i - ↑st.newexternal.length = (↑sel.length : Int) + 1 := by omega
        rw [e, h_seq_append_last]
  have hLmax : ∀ i, 1 ≤ i → i ≤ (↑st.newexternal.length : Int) → TLA.listNth st.newexternal i ≤ L := by
    intro i h1 h2
    have hne : st.newexternal ≠ [] := by intro he; rw [he] at h2; simp at h2; omega
    rw [hLeq hne]
    rcases lt_or_eq_of_le h2 with h | h
    · exact le_of_lt (hsnx i h1 h2 _ (by omega) (le_refl _) h)
    · rw [h]
  have hL0 : 0 ≤ L := by
    by_cases he : st.newexternal = []
    · rw [hLnil he]
    · rw [hLeq he]
      have hlen : (1 : Int) ≤ ↑st.newexternal.length := by
        have : st.newexternal.length ≠ 0 := fun h => he (List.eq_nil_of_length_eq_zero h)
        omega
      have := h_fps_positive _ (hhist _ (hnh _ hlen (le_refl _)))
      omega
  by_cases hle : st.ei w ≤ th.tblK + th.capL
  · simp only [hle, ↓reduceIte]
    first | exact hsext | (split <;> exact hsext)
  · simp only [hle, ↓reduceIte]
    by_cases hnx : st.newexternal = []
    · simp only [hnx, eq_self_iff_true, ↓reduceIte, List.nil_append, List.length_nil, Nat.cast_zero, Int.zero_add]
      exact hsext
    · simp only [hnx, ↓reduceIte]
      intro i hi1 hi2 j hj1 hj2 hij
      have hZc : ∀ i, 1 ≤ i → i ≤ (↑st.newexternal.length : Int) + ↑lg.length →
          (i ≤ ↑st.newexternal.length ∧ TLA.listNth (st.newexternal ++ lg) i = TLA.listNth st.newexternal i) ∨
          (↑st.newexternal.length < i ∧ TLA.listNth (st.newexternal ++ lg) i = TLA.listNth lg (i - ↑st.newexternal.length)) := by
        intro i h1 h2
        by_cases hA : i ≤ ↑st.newexternal.length
        · left; exact ⟨hA, h_seq_concat_left _ _ i h1 hA⟩
        · right; exact ⟨by omega, h_seq_concat_right _ _ i (by omega) h2⟩
      rcases hZc i hi1 hi2 with ⟨a1, e1⟩ | ⟨a1, e1⟩ <;> rcases hZc j hj1 hj2 with ⟨b1, e2⟩ | ⟨b1, e2⟩ <;> rw [e1, e2]
      · exact hsnx i hi1 a1 j hj1 b1 hij
      · have := hLmax i hi1 a1
        have := hlgr (j - ↑st.newexternal.length) (by omega) (by omega)
        omega
      · omega
      · exact hF.2.2 hsext (i - ↑st.newexternal.length) (by omega) (by omega) (j - ↑st.newexternal.length) (by omega) (by omega) (by omega)

@[veil]
theorem Flush_C_nh (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Flush.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_nh ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_nh, C_eh, C_t1_inhist, C_uh, OAT_hist, OAS_nx] (assumptions := [fps_positive, k_positive, l_nonneg, min_fp_member, max_fp_greatest, seq_rank_zero, seq_rank_step, seq_select_length, seq_select_entry, seq_concat_left, seq_concat_right, seq_append_before, seq_append_last])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hnoEv : ∀ v, ¬st.pcOf v = PcNestedIns ∧ ¬st.pcOf v = PcSet := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_uh hC v w
      constructor <;> intro hv <;> grind
  have hsnx := h_OAS_nx
  have hnh := h_C_nh hC
  have heh := h_C_eh hC
  have hinh := h_C_t1_inhist hC hnoEv
  have hhist := h_OAT_hist
  have hR : ∀ i, 1 ≤ modK i th.tblK ∧ modK i th.tblK ≤ th.tblK := fun i => oa_modK_range i _ h_k_positive
  set L := (if st.newexternal = [] then 0 else TLA.listNth st.newexternal ↑st.newexternal.length) with hL
  set v := st.tableVal (modK (st.ei w) th.tblK) with hv
  have hT := oa_selT th.seqSelect th.seqRank h_seq_rank_zero h_seq_rank_step h_seq_select_length h_seq_select_entry st.external L v
  have hF := oa_selF th.seqSelect th.seqRank h_seq_rank_zero h_seq_rank_step h_seq_select_length h_seq_select_entry st.external L 0
  set sel := th.seqSelect st.external L v true with hsel
  set lg := th.seqSelect st.external L 0 false with hlg
  have hLeq : st.newexternal ≠ [] → L = TLA.listNth st.newexternal ↑st.newexternal.length := by
    intro hne; rw [hL]; simp only [hne, ↓reduceIte]
  have hLnil : st.newexternal = [] → L = 0 := by
    intro he; rw [hL]; simp only [he, eq_self_iff_true, ↓reduceIte]
  have hselr : ∀ m, 1 ≤ m → m ≤ (↑sel.length : Int) → L < TLA.listNth sel m ∧ TLA.listNth sel m < v := by
    intro m h1 h2
    obtain ⟨k, hk1, hk2, ⟨hlo, hhi⟩, hk⟩ := hT.1 m h1 h2
    rw [hk]; exact ⟨hlo, hhi⟩
  have hlgr : ∀ m, 1 ≤ m → m ≤ (↑lg.length : Int) → L < TLA.listNth lg m := by
    intro m h1 h2
    obtain ⟨k, hk1, hk2, hlo, hk⟩ := hF.1 m h1 h2
    rw [hk]; exact hlo
  have hZ : ∀ i, 1 ≤ i → i ≤ (↑st.newexternal.length : Int) + (↑sel.length + 1) →
      (i ≤ ↑st.newexternal.length ∧ TLA.listNth (st.newexternal ++ (sel ++ [v])) i = TLA.listNth st.newexternal i) ∨
      (↑st.newexternal.length < i ∧ i ≤ ↑st.newexternal.length + ↑sel.length ∧
        TLA.listNth (st.newexternal ++ (sel ++ [v])) i = TLA.listNth sel (i - ↑st.newexternal.length)) ∨
      (i = ↑st.newexternal.length + (↑sel.length + 1) ∧ TLA.listNth (st.newexternal ++ (sel ++ [v])) i = v) := by
    intro i h1 h2
    by_cases hA : i ≤ ↑st.newexternal.length
    · left; exact ⟨hA, h_seq_concat_left _ _ i h1 hA⟩
    · have hr := h_seq_concat_right st.newexternal (sel ++ [v]) i (by omega)
        (by simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]; omega)
      by_cases hB : i ≤ ↑st.newexternal.length + ↑sel.length
      · right; left
        refine ⟨by omega, hB, ?_⟩
        rw [hr, h_seq_append_before _ _ _ (by omega) (by omega)]
      · right; right
        refine ⟨by omega, ?_⟩
        rw [hr]
        have e : i - ↑st.newexternal.length = (↑sel.length : Int) + 1 := by omega
        rw [e, h_seq_append_last]
  have hLmax : ∀ i, 1 ≤ i → i ≤ (↑st.newexternal.length : Int) → TLA.listNth st.newexternal i ≤ L := by
    intro i h1 h2
    have hne : st.newexternal ≠ [] := by intro he; rw [he] at h2; simp at h2; omega
    rw [hLeq hne]
    rcases lt_or_eq_of_le h2 with h | h
    · exact le_of_lt (hsnx i h1 h2 _ (by omega) (le_refl _) h)
    · rw [h]
  have hL0 : 0 ≤ L := by
    by_cases he : st.newexternal = []
    · rw [hLnil he]
    · rw [hLeq he]
      have hlen : (1 : Int) ≤ ↑st.newexternal.length := by
        have : st.newexternal.length ≠ 0 := fun h => he (List.eq_nil_of_length_eq_zero h)
        omega
      have := h_fps_positive _ (hhist _ (hnh _ hlen (le_refl _)))
      omega
  by_cases hle : st.ei w ≤ th.tblK + th.capL
  · simp only [hle, ↓reduceIte]
    split
    · rename_i hcond
      intro _ i hi1 hi2
      rcases hZ i hi1 hi2 with ⟨a1, e1⟩ | ⟨a1, a2, e1⟩ | ⟨a1, e1⟩ <;> rw [e1]
      · exact hnh i hi1 a1
      · obtain ⟨k, hk1, hk2, _, hk⟩ := hT.1 (i - ↑st.newexternal.length) (by omega) (by omega)
        rw [hk]; exact heh k hk1 hk2
      · have hinh' := hinh (modK (st.ei w) th.tblK) (hR _).1 (hR _).2 hcond.1
        have := hcond.2.1
        rw [oa_absI_of_nonneg v (by omega)] at hinh'
        exact hinh'
    · intro _; exact hnh
  · simp only [hle, ↓reduceIte]
    intro _ i hi1 hi2
    first | omega | (simp at hi2; omega)

@[veil]
theorem Flush_C_t1_hist (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Flush.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_t1_hist ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [C_t1_hist, C_uh, C_mg] (assumptions := [fps_positive, k_positive, l_nonneg, min_fp_member, max_fp_greatest, seq_rank_zero, seq_rank_step, seq_select_length, seq_select_entry, seq_concat_left, seq_concat_right, seq_append_before, seq_append_last])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hnoEv : ∀ v, ¬st.pcOf v = PcNestedIns ∧ ¬st.pcOf v = PcSet := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_uh hC v w
      constructor <;> intro hv <;> grind
  have hs := h_C_t1_hist hC hnoEv
  have hmg := h_C_mg hC
  have hR : ∀ i, 1 ≤ modK i th.tblK ∧ modK i th.tblK ≤ th.tblK := fun i => oa_modK_range i _ h_k_positive
  set L := (if st.newexternal = [] then 0 else TLA.listNth st.newexternal ↑st.newexternal.length) with hL
  set v := st.tableVal (modK (st.ei w) th.tblK) with hv
  have hT := oa_selT th.seqSelect th.seqRank h_seq_rank_zero h_seq_rank_step h_seq_select_length h_seq_select_entry st.external L v
  have hF := oa_selF th.seqSelect th.seqRank h_seq_rank_zero h_seq_rank_step h_seq_select_length h_seq_select_entry st.external L 0
  set sel := th.seqSelect st.external L v true with hsel
  set lg := th.seqSelect st.external L 0 false with hlg
  have hLeq : st.newexternal ≠ [] → L = TLA.listNth st.newexternal ↑st.newexternal.length := by
    intro hne; rw [hL]; simp only [hne, ↓reduceIte]
  have hLnil : st.newexternal = [] → L = 0 := by
    intro he; rw [hL]; simp only [he, eq_self_iff_true, ↓reduceIte]
  have hselr : ∀ m, 1 ≤ m → m ≤ (↑sel.length : Int) → L < TLA.listNth sel m ∧ TLA.listNth sel m < v := by
    intro m h1 h2
    obtain ⟨k, hk1, hk2, ⟨hlo, hhi⟩, hk⟩ := hT.1 m h1 h2
    rw [hk]; exact ⟨hlo, hhi⟩
  have hlgr : ∀ m, 1 ≤ m → m ≤ (↑lg.length : Int) → L < TLA.listNth lg m := by
    intro m h1 h2
    obtain ⟨k, hk1, hk2, hlo, hk⟩ := hF.1 m h1 h2
    rw [hk]; exact hlo
  have hZ : ∀ i, 1 ≤ i → i ≤ (↑st.newexternal.length : Int) + (↑sel.length + 1) →
      (i ≤ ↑st.newexternal.length ∧ TLA.listNth (st.newexternal ++ (sel ++ [v])) i = TLA.listNth st.newexternal i) ∨
      (↑st.newexternal.length < i ∧ i ≤ ↑st.newexternal.length + ↑sel.length ∧
        TLA.listNth (st.newexternal ++ (sel ++ [v])) i = TLA.listNth sel (i - ↑st.newexternal.length)) ∨
      (i = ↑st.newexternal.length + (↑sel.length + 1) ∧ TLA.listNth (st.newexternal ++ (sel ++ [v])) i = v) := by
    intro i h1 h2
    by_cases hA : i ≤ ↑st.newexternal.length
    · left; exact ⟨hA, h_seq_concat_left _ _ i h1 hA⟩
    · have hr := h_seq_concat_right st.newexternal (sel ++ [v]) i (by omega)
        (by simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]; omega)
      by_cases hB : i ≤ ↑st.newexternal.length + ↑sel.length
      · right; left
        refine ⟨by omega, hB, ?_⟩
        rw [hr, h_seq_append_before _ _ _ (by omega) (by omega)]
      · right; right
        refine ⟨by omega, ?_⟩
        rw [hr]
        have e : i - ↑st.newexternal.length = (↑sel.length : Int) + 1 := by omega
        rw [e, h_seq_append_last]
  by_cases hle : st.ei w ≤ th.tblK + th.capL
  · simp only [hle, ↓reduceIte]
    split
    · intro _ _ f hf
      rcases hs f hf with ⟨q0, hq1, hq2, hqe, hqv⟩ | hx
      · left
        refine ⟨q0, hq1, hq2, hqe, ?_⟩
        by_cases hqp : modK (st.ei w) th.tblK = q0
        · subst hqp; simp only [eq_self_iff_true, ↓reduceIte, oa_absI_neg]; exact hqv
        · simp only [hqp, ↓reduceIte]; exact hqv
      · right; exact hx
    · intro _ _ f hf; exact hs f hf
  · simp only [hle, ↓reduceIte]
    intro _ _ f hf
    rcases hs f hf with hq | ⟨j, hj1, hj2, hj3⟩
    · left; exact hq
    · right
      by_cases hnx : st.newexternal = []
      · simp only [hnx, eq_self_iff_true, ↓reduceIte, List.nil_append, List.length_nil, Nat.cast_zero, Int.zero_add]
        exact ⟨j, hj1, hj2, hj3⟩
      · simp only [hnx, ↓reduceIte]
        by_cases hjL : TLA.listNth st.external j ≤ L
        · obtain ⟨i, hi1, hi2, hi3⟩ := hmg j hj1 hj2 hjL
          refine ⟨i, hi1, by omega, ?_⟩
          rw [h_seq_concat_left _ _ i hi1 hi2, hi3, hj3]
        · obtain ⟨m, hm1, hm2, hm3⟩ := hF.2.1 j hj1 hj2 (by omega)
          refine ⟨↑st.newexternal.length + m, by omega, by omega, ?_⟩
          rw [h_seq_concat_right st.newexternal lg (↑st.newexternal.length + m) (by omega) (by omega)]
          have e : (↑st.newexternal.length : Int) + m - ↑st.newexternal.length = m := by omega
          rw [e, hm3, hj3]

@[veil]
theorem Flush_C_t1_pos_ext (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Flush.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_t1_pos_ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [C_t1_pos_ext, C_t1_pos_nx, C_uh, C_nh, OAT_hist, OAS_nx] (assumptions := [fps_positive, k_positive, l_nonneg, min_fp_member, max_fp_greatest, seq_rank_zero, seq_rank_step, seq_select_length, seq_select_entry, seq_concat_left, seq_concat_right, seq_append_before, seq_append_last])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hnoEv : ∀ v, ¬st.pcOf v = PcNestedIns ∧ ¬st.pcOf v = PcSet := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_uh hC v w
      constructor <;> intro hv <;> grind
  have hsnx := h_OAS_nx
  have hnh := h_C_nh hC
  have hpe := h_C_t1_pos_ext hC hnoEv
  have hpn := h_C_t1_pos_nx hC hnoEv
  have hhist := h_OAT_hist
  have hR : ∀ i, 1 ≤ modK i th.tblK ∧ modK i th.tblK ≤ th.tblK := fun i => oa_modK_range i _ h_k_positive
  set L := (if st.newexternal = [] then 0 else TLA.listNth st.newexternal ↑st.newexternal.length) with hL
  set v := st.tableVal (modK (st.ei w) th.tblK) with hv
  have hT := oa_selT th.seqSelect th.seqRank h_seq_rank_zero h_seq_rank_step h_seq_select_length h_seq_select_entry st.external L v
  have hF := oa_selF th.seqSelect th.seqRank h_seq_rank_zero h_seq_rank_step h_seq_select_length h_seq_select_entry st.external L 0
  set sel := th.seqSelect st.external L v true with hsel
  set lg := th.seqSelect st.external L 0 false with hlg
  have hLeq : st.newexternal ≠ [] → L = TLA.listNth st.newexternal ↑st.newexternal.length := by
    intro hne; rw [hL]; simp only [hne, ↓reduceIte]
  have hLnil : st.newexternal = [] → L = 0 := by
    intro he; rw [hL]; simp only [he, eq_self_iff_true, ↓reduceIte]
  have hselr : ∀ m, 1 ≤ m → m ≤ (↑sel.length : Int) → L < TLA.listNth sel m ∧ TLA.listNth sel m < v := by
    intro m h1 h2
    obtain ⟨k, hk1, hk2, ⟨hlo, hhi⟩, hk⟩ := hT.1 m h1 h2
    rw [hk]; exact ⟨hlo, hhi⟩
  have hlgr : ∀ m, 1 ≤ m → m ≤ (↑lg.length : Int) → L < TLA.listNth lg m := by
    intro m h1 h2
    obtain ⟨k, hk1, hk2, hlo, hk⟩ := hF.1 m h1 h2
    rw [hk]; exact hlo
  have hZ : ∀ i, 1 ≤ i → i ≤ (↑st.newexternal.length : Int) + (↑sel.length + 1) →
      (i ≤ ↑st.newexternal.length ∧ TLA.listNth (st.newexternal ++ (sel ++ [v])) i = TLA.listNth st.newexternal i) ∨
      (↑st.newexternal.length < i ∧ i ≤ ↑st.newexternal.length + ↑sel.length ∧
        TLA.listNth (st.newexternal ++ (sel ++ [v])) i = TLA.listNth sel (i - ↑st.newexternal.length)) ∨
      (i = ↑st.newexternal.length + (↑sel.length + 1) ∧ TLA.listNth (st.newexternal ++ (sel ++ [v])) i = v) := by
    intro i h1 h2
    by_cases hA : i ≤ ↑st.newexternal.length
    · left; exact ⟨hA, h_seq_concat_left _ _ i h1 hA⟩
    · have hr := h_seq_concat_right st.newexternal (sel ++ [v]) i (by omega)
        (by simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]; omega)
      by_cases hB : i ≤ ↑st.newexternal.length + ↑sel.length
      · right; left
        refine ⟨by omega, hB, ?_⟩
        rw [hr, h_seq_append_before _ _ _ (by omega) (by omega)]
      · right; right
        refine ⟨by omega, ?_⟩
        rw [hr]
        have e : i - ↑st.newexternal.length = (↑sel.length : Int) + 1 := by omega
        rw [e, h_seq_append_last]
  have hLmax : ∀ i, 1 ≤ i → i ≤ (↑st.newexternal.length : Int) → TLA.listNth st.newexternal i ≤ L := by
    intro i h1 h2
    have hne : st.newexternal ≠ [] := by intro he; rw [he] at h2; simp at h2; omega
    rw [hLeq hne]
    rcases lt_or_eq_of_le h2 with h | h
    · exact le_of_lt (hsnx i h1 h2 _ (by omega) (le_refl _) h)
    · rw [h]
  have hL0 : 0 ≤ L := by
    by_cases he : st.newexternal = []
    · rw [hLnil he]
    · rw [hLeq he]
      have hlen : (1 : Int) ≤ ↑st.newexternal.length := by
        have : st.newexternal.length ≠ 0 := fun h => he (List.eq_nil_of_length_eq_zero h)
        omega
      have := h_fps_positive _ (hhist _ (hnh _ hlen (le_refl _)))
      omega
  by_cases hle : st.ei w ≤ th.tblK + th.capL
  · simp only [hle, ↓reduceIte]
    split
    · rename_i hcond
      intro _ _ q hq1 hq2 hqe hqin
      by_cases hqp : modK (st.ei w) th.tblK = q
      · subst hqp
        simp only [eq_self_iff_true, ↓reduceIte] at hqin ⊢
        exfalso
        have := h_fps_positive _ hqin
        have := hcond.2.1
        omega
      · simp only [hqp, ↓reduceIte] at hqin ⊢
        exact hpe q hq1 hq2 hqe hqin
    · intro _ _ q hq1 hq2 hqe hqin
      exact hpe q hq1 hq2 hqe hqin
  · simp only [hle, ↓reduceIte]
    intro _ _ q hq1 hq2 hqe hqin x hx1 hx2 hxe
    by_cases hnx : st.newexternal = []
    · simp only [hnx, eq_self_iff_true, ↓reduceIte, List.nil_append, List.length_nil, Nat.cast_zero, Int.zero_add] at hx2 hxe
      exact hpe q hq1 hq2 hqe hqin x hx1 hx2 hxe
    · simp only [hnx, ↓reduceIte] at hx2 hxe
      by_cases hA : x ≤ ↑st.newexternal.length
      · rw [h_seq_concat_left _ _ x hx1 hA] at hxe
        exact hpn q hq1 hq2 hqe hqin x hx1 hA hxe
      · rw [h_seq_concat_right _ _ x (by omega) hx2] at hxe
        obtain ⟨k, hk1, hk2, _, hk⟩ := hF.1 (x - ↑st.newexternal.length) (by omega) (by omega)
        rw [hk] at hxe
        exact hpe q hq1 hq2 hqe hqin k hk1 hk2 hxe

@[veil]
theorem Flush_C_t1_pos_nx (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Flush.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@C_t1_pos_nx ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub) := by
  unveil_named [C_t1_pos_nx, C_t1_pos_ext, C_t1_distinct, C_uh, C_nh, OAT_hist, OAS_nx] (assumptions := [fps_positive, k_positive, l_nonneg, min_fp_member, max_fp_greatest, seq_rank_zero, seq_rank_step, seq_select_length, seq_select_entry, seq_concat_left, seq_concat_right, seq_append_before, seq_append_last])
  intro hpc
  by_cases hC : (th.tblK - 1) / (th.maxFp - th.minFp) = 0 ∨ th.capL = 0
  case neg =>
    simp only [hC, false_implies, implies_true, ite_self, and_self, forall_const]
  have hnoEv : ∀ v, ¬st.pcOf v = PcNestedIns ∧ ¬st.pcOf v = PcSet := by
    intro v
    by_cases hvw : v = w
    · subst hvw; grind
    · have := h_C_uh hC v w
      constructor <;> intro hv <;> grind
  have hsnx := h_OAS_nx
  have hnh := h_C_nh hC
  have hpe := h_C_t1_pos_ext hC hnoEv
  have hpn := h_C_t1_pos_nx hC hnoEv
  have hdist := h_C_t1_distinct hC hnoEv
  have hhist := h_OAT_hist
  have hR : ∀ i, 1 ≤ modK i th.tblK ∧ modK i th.tblK ≤ th.tblK := fun i => oa_modK_range i _ h_k_positive
  set L := (if st.newexternal = [] then 0 else TLA.listNth st.newexternal ↑st.newexternal.length) with hL
  set v := st.tableVal (modK (st.ei w) th.tblK) with hv
  have hT := oa_selT th.seqSelect th.seqRank h_seq_rank_zero h_seq_rank_step h_seq_select_length h_seq_select_entry st.external L v
  have hF := oa_selF th.seqSelect th.seqRank h_seq_rank_zero h_seq_rank_step h_seq_select_length h_seq_select_entry st.external L 0
  set sel := th.seqSelect st.external L v true with hsel
  set lg := th.seqSelect st.external L 0 false with hlg
  have hLeq : st.newexternal ≠ [] → L = TLA.listNth st.newexternal ↑st.newexternal.length := by
    intro hne; rw [hL]; simp only [hne, ↓reduceIte]
  have hLnil : st.newexternal = [] → L = 0 := by
    intro he; rw [hL]; simp only [he, eq_self_iff_true, ↓reduceIte]
  have hselr : ∀ m, 1 ≤ m → m ≤ (↑sel.length : Int) → L < TLA.listNth sel m ∧ TLA.listNth sel m < v := by
    intro m h1 h2
    obtain ⟨k, hk1, hk2, ⟨hlo, hhi⟩, hk⟩ := hT.1 m h1 h2
    rw [hk]; exact ⟨hlo, hhi⟩
  have hlgr : ∀ m, 1 ≤ m → m ≤ (↑lg.length : Int) → L < TLA.listNth lg m := by
    intro m h1 h2
    obtain ⟨k, hk1, hk2, hlo, hk⟩ := hF.1 m h1 h2
    rw [hk]; exact hlo
  have hZ : ∀ i, 1 ≤ i → i ≤ (↑st.newexternal.length : Int) + (↑sel.length + 1) →
      (i ≤ ↑st.newexternal.length ∧ TLA.listNth (st.newexternal ++ (sel ++ [v])) i = TLA.listNth st.newexternal i) ∨
      (↑st.newexternal.length < i ∧ i ≤ ↑st.newexternal.length + ↑sel.length ∧
        TLA.listNth (st.newexternal ++ (sel ++ [v])) i = TLA.listNth sel (i - ↑st.newexternal.length)) ∨
      (i = ↑st.newexternal.length + (↑sel.length + 1) ∧ TLA.listNth (st.newexternal ++ (sel ++ [v])) i = v) := by
    intro i h1 h2
    by_cases hA : i ≤ ↑st.newexternal.length
    · left; exact ⟨hA, h_seq_concat_left _ _ i h1 hA⟩
    · have hr := h_seq_concat_right st.newexternal (sel ++ [v]) i (by omega)
        (by simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]; omega)
      by_cases hB : i ≤ ↑st.newexternal.length + ↑sel.length
      · right; left
        refine ⟨by omega, hB, ?_⟩
        rw [hr, h_seq_append_before _ _ _ (by omega) (by omega)]
      · right; right
        refine ⟨by omega, ?_⟩
        rw [hr]
        have e : i - ↑st.newexternal.length = (↑sel.length : Int) + 1 := by omega
        rw [e, h_seq_append_last]
  have hLmax : ∀ i, 1 ≤ i → i ≤ (↑st.newexternal.length : Int) → TLA.listNth st.newexternal i ≤ L := by
    intro i h1 h2
    have hne : st.newexternal ≠ [] := by intro he; rw [he] at h2; simp at h2; omega
    rw [hLeq hne]
    rcases lt_or_eq_of_le h2 with h | h
    · exact le_of_lt (hsnx i h1 h2 _ (by omega) (le_refl _) h)
    · rw [h]
  have hL0 : 0 ≤ L := by
    by_cases he : st.newexternal = []
    · rw [hLnil he]
    · rw [hLeq he]
      have hlen : (1 : Int) ≤ ↑st.newexternal.length := by
        have : st.newexternal.length ≠ 0 := fun h => he (List.eq_nil_of_length_eq_zero h)
        omega
      have := h_fps_positive _ (hhist _ (hnh _ hlen (le_refl _)))
      omega
  by_cases hle : st.ei w ≤ th.tblK + th.capL
  · simp only [hle, ↓reduceIte]
    split
    · rename_i hcond
      intro _ _ q hq1 hq2 hqe hqin
      by_cases hqp : modK (st.ei w) th.tblK = q
      · subst hqp
        simp only [eq_self_iff_true, ↓reduceIte] at hqin ⊢
        exfalso
        have := h_fps_positive _ hqin
        have := hcond.2.1
        omega
      · simp only [hqp, ↓reduceIte] at hqin ⊢
        intro x hx1 hx2 hxe
        rcases hZ x hx1 hx2 with ⟨a1, e1⟩ | ⟨a1, a2, e1⟩ | ⟨a1, e1⟩ <;> rw [e1] at hxe
        · exact hpn q hq1 hq2 hqe hqin x hx1 a1 hxe
        · obtain ⟨k, hk1, hk2, _, hk⟩ := hT.1 (x - ↑st.newexternal.length) (by omega) (by omega)
          rw [hk] at hxe
          exact hpe q hq1 hq2 hqe hqin k hk1 hk2 hxe
        · have hd := hdist (modK (st.ei w) th.tblK) (hR _).1 (hR _).2 q hq1 hq2 hqp hcond.1 hqe
          have hu := h_fps_positive _ hqin
          have := hcond.2.1
          rw [oa_absI_of_nonneg v (by omega), oa_absI_of_nonneg (st.tableVal q) (by omega)] at hd
          exact hd hxe
    · intro _ _ q hq1 hq2 hqe hqin
      exact hpn q hq1 hq2 hqe hqin
  · simp only [hle, ↓reduceIte]
    intro _ _ q _ _ _ _ x hx1 hx2
    exfalso
    first | omega | (simp at hx2; omega)
end InVeilProofs

#shrink_vc_premises "results/ablation/given-invariant/proofs/openaddressing-given/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end OpenAddress
