import VeilRefinement.Frontend
import VeilRefinement.TLA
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

/-! Translation of OpenAddressingModel.tla / OpenAddressingDefs.tla,
at TLAPS-Bench 84344c86410c31dd06f3b145228210bb46c8d0cf.

The translation follows TLA+'s finite functions and integer arithmetic;
SMT acceptance is not a criterion.

Sequences are an extensional sort with integer lengths and 1-based reads.
SelectSeq is specified by the integer rank of each retained input position,
so it preserves order and duplicates without a higher-order filter. Arithmetic,
table positions and fingerprints are integers; executable bounds belong in a
separate testing interpretation. See PORTING_NOTES.md for scope and validation. -/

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
-- of the sequence for this model (see the inherited stack mapping in PORTING_NOTES.md).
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

-- Unspecified values (README convention: arbitrary). When `index = empty`,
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
-- `pc`, `ei`, `ej`, `lo` and stack are arbitrary (README convention).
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
-- `empty` (see PORTING_NOTES.md).
safety [Sorted]
  (∀ i : Int, 1 ≤ i → i < TSeq.len external → TSeq.nth external i < TSeq.nth external (i + 1)) ∧
  (∀ i : Int, 1 ≤ i → i < TSeq.len newexternal → TSeq.nth newexternal i < TSeq.nth newexternal (i + 1))

-- lemma module seq_rank
section
theorem seq_rank_mono (n : Int) (r : Int → Int) (p : Int → Prop)
    (h0 : r 0 = 0)
    (h1 : ∀ i : Int, 1 ≤ i → i ≤ n → p i → r i = r (i - 1) + 1)
    (h2 : ∀ i : Int, 1 ≤ i → i ≤ n → ¬ p i → r i = r (i - 1)) :
    ∀ (d : Nat) (i : Int), 0 ≤ i → i + d ≤ n → r i ≤ r (i + d) := by
  intro d
  induction d with
  | zero => intro i _ _; simp
  | succ d ih =>
    intro i hi hn
    have e1 := ih i hi (by push_cast at hn; omega)
    have hk : 1 ≤ i + ((d + 1 : Nat) : Int) := by push_cast; omega
    have hk2 : i + ((d + 1 : Nat) : Int) ≤ n := hn
    have hk3 : i + ((d + 1 : Nat) : Int) - 1 = i + (d : Int) := by push_cast; omega
    by_cases hp : p (i + ((d + 1 : Nat) : Int))
    · have := h1 _ hk hk2 hp
      rw [hk3] at this
      omega
    · have := h2 _ hk hk2 hp
      rw [hk3] at this
      omega

theorem seq_rank_le (n : Int) (r : Int → Int) (p : Int → Prop)
    (h0 : r 0 = 0)
    (h1 : ∀ i : Int, 1 ≤ i → i ≤ n → p i → r i = r (i - 1) + 1)
    (h2 : ∀ i : Int, 1 ≤ i → i ≤ n → ¬ p i → r i = r (i - 1))
    (i j : Int) (hi : 0 ≤ i) (hij : i ≤ j) (hj : j ≤ n) : r i ≤ r j := by
  have := seq_rank_mono n r p h0 h1 h2 (j - i).toNat i hi (by omega)
  have e : i + ((j - i).toNat : Int) = j := by omega
  rw [e] at this
  exact this

theorem seq_rank_nonneg (n : Int) (r : Int → Int) (p : Int → Prop)
    (h0 : r 0 = 0)
    (h1 : ∀ i : Int, 1 ≤ i → i ≤ n → p i → r i = r (i - 1) + 1)
    (h2 : ∀ i : Int, 1 ≤ i → i ≤ n → ¬ p i → r i = r (i - 1))
    (j : Int) (hj0 : 0 ≤ j) (hj : j ≤ n) : 0 ≤ r j := by
  have := seq_rank_le n r p h0 h1 h2 0 j (le_refl _) hj0 hj
  omega

/-- every output index is the rank of a retained position -/
theorem seq_rank_surj (n : Int) (r : Int → Int) (p : Int → Prop)
    (h0 : r 0 = 0)
    (h1 : ∀ i : Int, 1 ≤ i → i ≤ n → p i → r i = r (i - 1) + 1)
    (h2 : ∀ i : Int, 1 ≤ i → i ≤ n → ¬ p i → r i = r (i - 1)) :
    ∀ (k : Nat), (k : Int) ≤ n → ∀ j : Int, 1 ≤ j → j ≤ r k →
      ∃ i : Int, 1 ≤ i ∧ i ≤ k ∧ p i ∧ r i = j := by
  intro k
  induction k with
  | zero =>
    intro _ j hj1 hj2
    simp at hj2
    rw [h0] at hj2
    omega
  | succ k ih =>
    intro hk j hj1 hj2
    have hk1 : (1 : Int) ≤ ((k + 1 : Nat) : Int) := by push_cast; omega
    have e3 : ((k + 1 : Nat) : Int) - 1 = (k : Int) := by push_cast; omega
    by_cases hp : p ((k + 1 : Nat) : Int)
    · have := h1 _ hk1 hk hp
      rw [e3] at this
      by_cases hjk : j ≤ r (k : Int)
      · obtain ⟨i, a, b, c, d⟩ := ih (by push_cast at hk; omega) j hj1 hjk
        exact ⟨i, a, by push_cast; omega, c, d⟩
      · exact ⟨((k + 1 : Nat) : Int), hk1, le_refl _, hp, by omega⟩
    · have := h2 _ hk1 hk hp
      rw [e3] at this
      obtain ⟨i, a, b, c, d⟩ := ih (by push_cast at hk; omega) j hj1 (by omega)
      exact ⟨i, a, by push_cast; omega, c, d⟩

theorem seq_rank_surj' (n : Int) (r : Int → Int) (p : Int → Prop)
    (h0 : r 0 = 0)
    (h1 : ∀ i : Int, 1 ≤ i → i ≤ n → p i → r i = r (i - 1) + 1)
    (h2 : ∀ i : Int, 1 ≤ i → i ≤ n → ¬ p i → r i = r (i - 1))
    (hn : 0 ≤ n) (j : Int) (hj1 : 1 ≤ j) (hj2 : j ≤ r n) :
    ∃ i : Int, 1 ≤ i ∧ i ≤ n ∧ p i ∧ r i = j := by
  have := seq_rank_surj n r p h0 h1 h2 n.toNat (by omega) j hj1 (by
    have e : ((n.toNat : Nat) : Int) = n := by omega
    rw [e]; exact hj2)
  have e : ((n.toNat : Nat) : Int) = n := by omega
  rw [e] at this
  exact this

/-- a retained position has rank in 1..r n -/
theorem seq_rank_retained (n : Int) (r : Int → Int) (p : Int → Prop)
    (h0 : r 0 = 0)
    (h1 : ∀ i : Int, 1 ≤ i → i ≤ n → p i → r i = r (i - 1) + 1)
    (h2 : ∀ i : Int, 1 ≤ i → i ≤ n → ¬ p i → r i = r (i - 1))
    (i : Int) (hi1 : 1 ≤ i) (hi2 : i ≤ n) (hp : p i) :
    1 ≤ r i ∧ r i ≤ r n := by
  have e := h1 i hi1 hi2 hp
  have a := seq_rank_nonneg n r p h0 h1 h2 (i - 1) (by omega) (by omega)
  have b := seq_rank_le n r p h0 h1 h2 i n (by omega) hi2 (le_refl n)
  omega

/-- ranks of retained positions are strictly ordered -/
theorem seq_rank_lt (n : Int) (r : Int → Int) (p : Int → Prop)
    (h0 : r 0 = 0)
    (h1 : ∀ i : Int, 1 ≤ i → i ≤ n → p i → r i = r (i - 1) + 1)
    (h2 : ∀ i : Int, 1 ≤ i → i ≤ n → ¬ p i → r i = r (i - 1))
    (i j : Int) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) (hp : p j) :
    r i < r j := by
  have e := h1 j (by omega) hj hp
  have b := seq_rank_le n r p h0 h1 h2 i (j - 1) (by omega) (by omega) (by omega)
  omega

theorem seq_rank_ord (n : Int) (r : Int → Int) (p : Int → Prop)
    (h0 : r 0 = 0)
    (h1 : ∀ i : Int, 1 ≤ i → i ≤ n → p i → r i = r (i - 1) + 1)
    (h2 : ∀ i : Int, 1 ≤ i → i ≤ n → ¬ p i → r i = r (i - 1))
    (i j : Int) (hi : 0 ≤ i) (hj0 : 0 ≤ j) (hj : j ≤ n) (hi' : i ≤ n) (h : r i < r j) : i < j := by
  by_contra hc
  have := seq_rank_le n r p h0 h1 h2 j i (by omega) (by omega) (by omega)
  omega
end

-- lemma module wait_count_lemmas
section
theorem wait_count_two_missing {writer : Type} (P : writer → Prop) [DecidablePred P]
    (idx : writer → Int) (n : Int) (c : Int → Int)
    (hrange : ∀ w, 0 ≤ idx w ∧ idx w < n)
    (hinj : ∀ w v, idx w = idx v → w = v)
    (honto : ∀ k : Int, 0 ≤ k → k < n → ∃ w, idx w = k)
    (h0 : c 0 = 0)
    (hstep : ∀ w, c (idx w + 1) = c (idx w) + (if P w then 1 else 0))
    (w1 w2 : writer) (hne : w1 ≠ w2) (h1 : ¬ P w1) (h2 : ¬ P w2) :
    c n ≤ n - 2 := by
  have key : ∀ m : Nat, (m : Int) ≤ n →
      c m ≤ (m : Int) - (if idx w1 < (m : Int) then 1 else 0) - (if idx w2 < (m : Int) then 1 else 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      have a1 := (hrange w1).1
      have a2 := (hrange w2).1
      simp only [Nat.cast_zero, h0]
      split_ifs <;> omega
    | succ m ih =>
      intro hm
      have ih := ih (by push_cast at hm; omega)
      obtain ⟨w, hw⟩ := honto m (by omega) (by push_cast at hm; omega)
      have hs := hstep w
      rw [hw] at hs
      have e1 : w = w1 → idx w1 = (m : Int) := fun h => by rw [← h]; exact hw
      have e2 : w = w2 → idx w2 = (m : Int) := fun h => by rw [← h]; exact hw
      have n1 : w ≠ w1 → idx w1 ≠ (m : Int) := fun h h' => h (hinj _ _ (hw.trans h'.symm))
      have n2 : w ≠ w2 → idx w2 ≠ (m : Int) := fun h h' => h (hinj _ _ (hw.trans h'.symm))
      have d12 : idx w1 ≠ idx w2 := fun h => hne (hinj _ _ h)
      push_cast
      by_cases hw1 : w = w1
      · have hp : ¬ P w := by rw [hw1]; exact h1
        have := e1 hw1
        have : idx w2 ≠ (m : Int) := by omega
        rw [if_neg hp] at hs
        split_ifs at ih hs ⊢ <;> omega
      · by_cases hw2 : w = w2
        · have hp : ¬ P w := by rw [hw2]; exact h2
          have := e2 hw2
          have : idx w1 ≠ (m : Int) := by omega
          rw [if_neg hp] at hs
          split_ifs at ih hs ⊢ <;> omega
        · have := n1 hw1
          have := n2 hw2
          split_ifs at ih hs ⊢ <;> omega
  have hn : (0 : Int) ≤ n := by
    have := hrange w1
    omega
  have := key n.toNat (by omega)
  have e : ((n.toNat : Nat) : Int) = n := Int.toNat_of_nonneg hn
  rw [e] at this
  have a1 := (hrange w1).2
  have a2 := (hrange w2).2
  rw [if_pos a1, if_pos a2] at this
  omega

theorem wait_count_full {writer : Type} (P : writer → Prop) [DecidablePred P]
    (idx : writer → Int) (n m : Int) (x : Int)
    (hrange : ∀ w, 0 ≤ idx w ∧ idx w < n)
    (hinj : ∀ w v, idx w = idx v → w = v)
    (honto : ∀ k : Int, 0 ≤ k → k < n → ∃ w, idx w = k)
    (hm : 0 ≤ m)
    (hc : ∃ c : Int → Int, c 0 = 0 ∧
      (∀ w, c (idx w + 1) = c (idx w) + (if P w then 1 else 0)) ∧ x = c n)
    (hx : x = n - 1 + m) (w1 w2 : writer) (hne : w2 ≠ w1) (h1 : ¬ P w1) : P w2 := by
  obtain ⟨c, h0, hs, hxc⟩ := hc
  by_contra h2
  have := wait_count_two_missing P idx n c hrange hinj honto h0 hs w1 w2 (Ne.symm hne) h1 h2
  omega

theorem wait_count_init {writer : Type} (P : writer → Prop) [DecidablePred P]
    (idx : writer → Int) (n x : Int) (hx : x = 0) (hP : ∀ w, ¬ P w) :
    ∃ c : Int → Int, c 0 = 0 ∧
      (∀ w, c (idx w + 1) = c (idx w) + (if P w then 1 else 0)) ∧ x = c n := by
  refine ⟨fun _ => 0, rfl, ?_, hx⟩
  intro w
  simp [hP w]

theorem wait_count_frame {writer : Type} (P Q : writer → Prop) [DecidablePred P] [DecidablePred Q]
    (idx : writer → Int) (n x y : Int) (hxy : y = x) (hPQ : ∀ w, P w ↔ Q w)
    (hc : ∃ c : Int → Int, c 0 = 0 ∧
      (∀ w, c (idx w + 1) = c (idx w) + (if P w then 1 else 0)) ∧ x = c n) :
    ∃ c : Int → Int, c 0 = 0 ∧
      (∀ w, c (idx w + 1) = c (idx w) + (if Q w then 1 else 0)) ∧ y = c n := by
  obtain ⟨c, h0, hs, hxc⟩ := hc
  refine ⟨c, h0, ?_, by omega⟩
  intro w
  rw [hs w]
  by_cases hp : P w
  · rw [if_pos hp, if_pos ((hPQ w).1 hp)]
  · rw [if_neg hp, if_neg (fun h => hp ((hPQ w).2 h))]

theorem wait_count_step_up {writer : Type} (P Q : writer → Prop) [DecidablePred P] [DecidablePred Q]
    (idx : writer → Int) (n x y : Int) (w : writer) (hxy : y = x + 1)
    (hrange : ∀ w, 0 ≤ idx w ∧ idx w < n)
    (hinj : ∀ w v, idx w = idx v → w = v)
    (hw : ¬ P w) (hwQ : Q w) (hPQ : ∀ v, v ≠ w → (P v ↔ Q v))
    (hc : ∃ c : Int → Int, c 0 = 0 ∧
      (∀ w, c (idx w + 1) = c (idx w) + (if P w then 1 else 0)) ∧ x = c n) :
    ∃ c : Int → Int, c 0 = 0 ∧
      (∀ w, c (idx w + 1) = c (idx w) + (if Q w then 1 else 0)) ∧ y = c n := by
  obtain ⟨c, h0, hs, hxc⟩ := hc
  have hr := hrange w
  refine ⟨fun k => c k + (if idx w < k then 1 else 0), ?_, ?_, ?_⟩
  · simp only [h0]
    split_ifs <;> omega
  · intro v
    simp only [hs v]
    by_cases hv : v = w
    · subst hv
      rw [if_neg hw, if_pos hwQ]
      split_ifs <;> omega
    · have hne : idx v ≠ idx w := fun h => hv (hinj _ _ h)
      have hq : (if P v then (1 : Int) else 0) = if Q v then 1 else 0 := by
        by_cases hp : P v
        · rw [if_pos hp, if_pos ((hPQ v hv).1 hp)]
        · rw [if_neg hp, if_neg (fun h => hp ((hPQ v hv).2 h))]
      rw [← hq]
      split_ifs <;> omega
  · simp only
    split_ifs <;> omega

theorem wait_count_step_down {writer : Type} (P Q : writer → Prop) [DecidablePred P] [DecidablePred Q]
    (idx : writer → Int) (n x y : Int) (w : writer) (hxy : y = x - 1)
    (hrange : ∀ w, 0 ≤ idx w ∧ idx w < n)
    (hinj : ∀ w v, idx w = idx v → w = v)
    (hw : P w) (hwQ : ¬ Q w) (hPQ : ∀ v, v ≠ w → (P v ↔ Q v))
    (hc : ∃ c : Int → Int, c 0 = 0 ∧
      (∀ w, c (idx w + 1) = c (idx w) + (if P w then 1 else 0)) ∧ x = c n) :
    ∃ c : Int → Int, c 0 = 0 ∧
      (∀ w, c (idx w + 1) = c (idx w) + (if Q w then 1 else 0)) ∧ y = c n := by
  obtain ⟨c, h0, hs, hxc⟩ := hc
  have hr := hrange w
  refine ⟨fun k => c k - (if idx w < k then 1 else 0), ?_, ?_, ?_⟩
  · simp only [h0]
    split_ifs <;> omega
  · intro v
    simp only [hs v]
    by_cases hv : v = w
    · subst hv
      rw [if_pos hw, if_neg hwQ]
      split_ifs <;> omega
    · have hne : idx v ≠ idx w := fun h => hv (hinj _ _ h)
      have hq : (if P v then (1 : Int) else 0) = if Q v then 1 else 0 := by
        by_cases hp : P v
        · rw [if_pos hp, if_pos ((hPQ v hv).1 hp)]
        · rw [if_neg hp, if_neg (fun h => hp ((hPQ v hv).2 h))]
      rw [← hq]
      split_ifs <;> omega
  · simp only
    split_ifs <;> omega
end

-- lemma module modk_facts
section
theorem modK_range_lem (x k : Int) (hk : 1 ≤ k) : 1 ≤ modK x k ∧ modK x k ≤ k := by
  unfold modK
  have h1 := Int.emod_nonneg x (show k ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos x (show 0 < k by omega)
  split_ifs with h <;> omega

theorem modK_eq_iff (x y k : Int) (hk : 1 ≤ k) : modK x k = modK y k ↔ x % k = y % k := by
  unfold modK
  have h1 := Int.emod_nonneg x (show k ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos x (show 0 < k by omega)
  have h3 := Int.emod_nonneg y (show k ≠ 0 by omega)
  have h4 := Int.emod_lt_of_pos y (show 0 < k by omega)
  split_ifs <;> omega

theorem emod_eq_dvd_sub (x y k : Int) (h : x % k = y % k) : k ∣ x - y :=
  Int.dvd_of_emod_eq_zero ((Int.emod_eq_emod_iff_emod_sub_eq_zero).mp h)

theorem modK_diff_ne (x d k : Int) (hd : 0 < d) (hdk : d < k) : modK (x + d) k ≠ modK x k := by
  rw [Ne, modK_eq_iff _ _ _ (by omega)]
  intro h
  have h2 : k ∣ (x + d) - x := emod_eq_dvd_sub _ _ _ h
  have h3 : (x + d) - x = d := by omega
  rw [h3] at h2
  have := Int.le_of_dvd hd h2
  omega

theorem modK_succ_ne_lem (x k : Int) (hk : 2 ≤ k) : modK (x + 1) k ≠ modK x k :=
  modK_diff_ne x 1 k (by omega) (by omega)

theorem modK_succ2_ne_lem (x k : Int) (hk : 3 ≤ k) : modK (x + 2) k ≠ modK x k :=
  modK_diff_ne x 2 k (by omega) (by omega)

theorem idxOf_range_lem (kk minF maxF fp p : Int) (hk : 1 ≤ kk) :
    1 ≤ idxOf kk minF maxF fp p ∧ idxOf kk minF maxF fp p ≤ kk := by
  unfold idxOf
  exact modK_range_lem _ _ hk

theorem probe_inj_lem (kk minF maxF fp n1 n2 : Int) (hk : 1 ≤ kk) (h0 : 0 ≤ n1) (h12 : n1 < n2)
    (h2 : n2 < kk) : idxOf kk minF maxF fp n1 ≠ idxOf kk minF maxF fp n2 := by
  unfold idxOf
  intro h
  have := modK_diff_ne (((kk - 1) / (maxF - minF)) * (fp - minF + 1) + n1) (n2 - n1) kk (by omega) (by omega)
  apply this
  have e : ((kk - 1) / (maxF - minF)) * (fp - minF + 1) + n1 + (n2 - n1) = ((kk - 1) / (maxF - minF)) * (fp - minF + 1) + n2 := by omega
  rw [e]; exact h.symm

theorem regime_same_lem (kk minF maxF fp p : Int) (hk : 1 ≤ kk) (h : kk ≤ maxF - minF) :
    idxOf kk minF maxF fp p = modK p kk := by
  unfold idxOf
  have : (kk - 1) / (maxF - minF) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [this]; simp

theorem regime_distinct_lem (kk minF maxF x1 x2 : Int) (hk : 1 ≤ kk) (hd : minF < maxF)
    (hlt : maxF - minF < kk) (l1 : minF ≤ x1) (u1 : x1 ≤ maxF) (l2 : minF ≤ x2) (u2 : x2 ≤ maxF)
    (h : idxOf kk minF maxF x1 0 = idxOf kk minF maxF x2 0) : x1 = x2 := by
  unfold idxOf at h
  rw [modK_eq_iff _ _ _ hk] at h
  generalize hf : (kk - 1) / (maxF - minF) = f at h
  have hf1 : 1 ≤ f := by
    rw [← hf]; apply Int.le_ediv_of_mul_le (by omega) <;> omega
  have hfd : f * (maxF - minF) ≤ kk - 1 := by
    have := Int.ediv_mul_le (kk - 1) (show maxF - minF ≠ 0 by omega)
    rw [hf] at this; exact this
  have hdvd : kk ∣ (f * (x1 - minF + 1) + 0) - (f * (x2 - minF + 1) + 0) := emod_eq_dvd_sub _ _ _ h
  have e : (f * (x1 - minF + 1) + 0) - (f * (x2 - minF + 1) + 0) = f * (x1 - x2) := by grind
  rw [e] at hdvd
  have hu : f * (x1 - x2) ≤ f * (maxF - minF) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hl : f * (x2 - x1) ≤ f * (maxF - minF) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hneg : f * (x2 - x1) = - (f * (x1 - x2)) := by grind
  rw [hneg] at hl
  obtain ⟨t, ht⟩ : ∃ t, t = f * (x1 - x2) := ⟨_, rfl⟩
  rw [← ht] at hdvd hu hl
  have ht0 : t = 0 := by
    rcases Int.lt_trichotomy t 0 with h1 | h1 | h1
    · have := Int.le_of_dvd (by omega) ((Int.dvd_neg).mpr hdvd)
      omega
    · exact h1
    · have := Int.le_of_dvd h1 hdvd
      omega
  rw [ht0] at ht
  rcases Int.mul_eq_zero.mp ht.symm with h0 | h0
  · omega
  · omega
end

-- lemma module seq_select_gen
section
theorem seq_sel_contains_gen (n m : Int) (hn : 0 ≤ n) (a sel r : Int → Int) (q : Int → Prop)
    (h0 : r 0 = 0)
    (h1 : ∀ i : Int, 1 ≤ i → i ≤ n → q (a i) → r i = r (i - 1) + 1)
    (h2 : ∀ i : Int, 1 ≤ i → i ≤ n → ¬ q (a i) → r i = r (i - 1))
    (hm : m = r n)
    (he : ∀ i : Int, 1 ≤ i → i ≤ n → q (a i) → sel (r i) = a i) (X : Int) :
    (∃ i : Int, 1 ≤ i ∧ i ≤ m ∧ sel i = X) ↔
      ((∃ i : Int, 1 ≤ i ∧ i ≤ n ∧ a i = X) ∧ q X) := by
  constructor
  · rintro ⟨j, hj1, hj2, hj3⟩
    obtain ⟨i, a1, a2, a3, a4⟩ :=
      seq_rank_surj' n r (fun i => q (a i)) h0 h1 h2 hn j hj1 (by omega)
    have := he i a1 a2 a3
    rw [a4] at this
    refine ⟨⟨i, a1, a2, by omega⟩, ?_⟩
    have : a i = X := by omega
    rw [← this]; exact a3
  · rintro ⟨⟨i, i1, i2, i3⟩, hq⟩
    have hq' : q (a i) := by rw [i3]; exact hq
    have hr := seq_rank_retained n r (fun i => q (a i)) h0 h1 h2 i i1 i2 hq'
    refine ⟨r i, hr.1, by omega, ?_⟩
    rw [he i i1 i2 hq', i3]

theorem seq_sel_bounds_gen (n m : Int) (hn : 0 ≤ n) (a sel r : Int → Int) (q : Int → Prop)
    (h0 : r 0 = 0)
    (h1 : ∀ i : Int, 1 ≤ i → i ≤ n → q (a i) → r i = r (i - 1) + 1)
    (h2 : ∀ i : Int, 1 ≤ i → i ≤ n → ¬ q (a i) → r i = r (i - 1))
    (hm : m = r n)
    (he : ∀ i : Int, 1 ≤ i → i ≤ n → q (a i) → sel (r i) = a i)
    (N : Int) (hN1 : 1 ≤ N) (hN2 : N ≤ m) : q (sel N) := by
  obtain ⟨i, a1, a2, a3, a4⟩ :=
    seq_rank_surj' n r (fun i => q (a i)) h0 h1 h2 hn N hN1 (by omega)
  have := he i a1 a2 a3
  rw [a4] at this
  rw [this]; exact a3

theorem seq_sorted_mono (n : Int) (a : Int → Int)
    (hs : ∀ i : Int, 1 ≤ i → i < n → a i < a (i + 1)) :
    ∀ (d : Nat) (i : Int), 1 ≤ i → i + d ≤ n → a i ≤ a (i + d) ∧ (0 < d → a i < a (i + d)) := by
  intro d
  induction d with
  | zero => intro i _ _; simp
  | succ d ih =>
    intro i hi hn
    have e1 := (ih i hi (by push_cast at hn; omega)).1
    have e2 := hs (i + d) (by omega) (by push_cast at hn; omega)
    have e3 : i + ((d + 1 : Nat) : Int) = i + d + 1 := by push_cast; omega
    rw [e3]
    refine ⟨by omega, fun _ => by omega⟩

theorem seq_sel_sorted_gen (n m : Int) (hn : 0 ≤ n) (a sel r : Int → Int) (q : Int → Prop)
    (h0 : r 0 = 0)
    (h1 : ∀ i : Int, 1 ≤ i → i ≤ n → q (a i) → r i = r (i - 1) + 1)
    (h2 : ∀ i : Int, 1 ≤ i → i ≤ n → ¬ q (a i) → r i = r (i - 1))
    (hm : m = r n)
    (he : ∀ i : Int, 1 ≤ i → i ≤ n → q (a i) → sel (r i) = a i)
    (hs : ∀ i : Int, 1 ≤ i → i < n → a i < a (i + 1))
    (N : Int) (hN1 : 1 ≤ N) (hN2 : N < m) : sel N < sel (N + 1) := by
  obtain ⟨i, a1, a2, a3, a4⟩ :=
    seq_rank_surj' n r (fun i => q (a i)) h0 h1 h2 hn N hN1 (by omega)
  obtain ⟨j, b1, b2, b3, b4⟩ :=
    seq_rank_surj' n r (fun i => q (a i)) h0 h1 h2 hn (N + 1) (by omega) (by omega)
  have ei := he i a1 a2 a3
  have ej := he j b1 b2 b3
  rw [a4] at ei
  rw [b4] at ej
  have hij : i < j := seq_rank_ord n r (fun i => q (a i)) h0 h1 h2 i j (by omega) (by omega) b2 a2 (by omega)
  have := (seq_sorted_mono n a hs (j - i).toNat i a1 (by omega)).2 (by omega)
  have e : i + ((j - i).toNat : Int) = j := by omega
  rw [e] at this
  omega
end

-- lemma module wait_count_fn_lemmas
section
theorem wait_count_step_fn {writer : Type} (f g : writer → Int)
    (idx : writer → Int) (n x y d : Int) (w : writer) (hxy : y = x + d)
    (hrange : ∀ w, 0 ≤ idx w ∧ idx w < n)
    (hinj : ∀ w v, idx w = idx v → w = v)
    (hg : ∀ v, v ≠ w → g v = f v) (hgw : g w = f w + d)
    (hc : ∃ c : Int → Int, c 0 = 0 ∧
      (∀ v, c (idx v + 1) = c (idx v) + f v) ∧ x = c n) :
    ∃ c : Int → Int, c 0 = 0 ∧
      (∀ v, c (idx v + 1) = c (idx v) + g v) ∧ y = c n := by
  obtain ⟨c, h0, hs, hxc⟩ := hc
  have hr := hrange w
  refine ⟨fun k => c k + (if idx w < k then d else 0), ?_, ?_, ?_⟩
  · simp only [h0]
    split_ifs <;> omega
  · intro v
    simp only [hs v]
    by_cases hv : v = w
    · subst hv
      have := hgw
      split_ifs <;> omega
    · have hne : idx v ≠ idx w := fun h => hv (hinj _ _ h)
      have := hg v hv
      split_ifs <;> omega
  · simp only
    split_ifs <;> omega
end

-- lemma module wait_pc_lemmas
section
theorem wait_pc_ne {pcT : Type} [pcT_EnumClass pcT] :
    (PcWaitEv : pcT) ≠ PcEndWEv ∧
    (PcPick : pcT) ≠ PcWaitEv ∧ (PcPick : pcT) ≠ PcEndWEv ∧
    (PcPut : pcT) ≠ PcWaitEv ∧ (PcPut : pcT) ≠ PcEndWEv ∧
    (PcChkSnc : pcT) ≠ PcWaitEv ∧ (PcChkSnc : pcT) ≠ PcEndWEv ∧
    (PcCntns : pcT) ≠ PcWaitEv ∧ (PcCntns : pcT) ≠ PcEndWEv ∧
    (PcOnSnc : pcT) ≠ PcWaitEv ∧ (PcOnSnc : pcT) ≠ PcEndWEv ∧
    (PcInsrt : pcT) ≠ PcWaitEv ∧ (PcInsrt : pcT) ≠ PcEndWEv ∧
    (PcIsMth : pcT) ≠ PcWaitEv ∧ (PcIsMth : pcT) ≠ PcEndWEv ∧
    (PcCas : pcT) ≠ PcWaitEv ∧ (PcCas : pcT) ≠ PcEndWEv ∧
    (PcTryEv : pcT) ≠ PcWaitEv ∧ (PcTryEv : pcT) ≠ PcEndWEv ∧
    (PcWaitIns : pcT) ≠ PcWaitEv ∧ (PcWaitIns : pcT) ≠ PcEndWEv ∧
    (PcEndEv : pcT) ≠ PcWaitEv ∧ (PcEndEv : pcT) ≠ PcEndWEv ∧
    (PcDone : pcT) ≠ PcWaitEv ∧ (PcDone : pcT) ≠ PcEndWEv ∧
    (PcStrIns : pcT) ≠ PcWaitEv ∧ (PcStrIns : pcT) ≠ PcEndWEv ∧
    (PcNestedIns : pcT) ≠ PcWaitEv ∧ (PcNestedIns : pcT) ≠ PcEndWEv ∧
    (PcSet : pcT) ≠ PcWaitEv ∧ (PcSet : pcT) ≠ PcEndWEv ∧
    (PcFlush : pcT) ≠ PcWaitEv ∧ (PcFlush : pcT) ≠ PcEndWEv ∧
    (PcRtrn : pcT) ≠ PcWaitEv ∧ (PcRtrn : pcT) ≠ PcEndWEv := by
  have h := (distinctN_pairwise_neq _).1 (pcT_EnumClass.distinct (pcT := pcT))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  grind
end

-- lemma module flush_mem
section
theorem flush_mem_iff (l : List Int) (E : Int) :
    (∃ i : Int, 1 ≤ i ∧ i ≤ (l.length : Int) ∧ TLA.listNth l i = E) ↔ E ∈ l := by
  constructor
  · rintro ⟨i, h1, h2, h3⟩
    rw [TLA.listNth_of_pos l h1] at h3
    have : (i - 1).toNat < l.length := by omega
    rw [← h3]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
    exact List.getElem_mem this
  · intro h
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem h
    refine ⟨(n : Int) + 1, by omega, by omega, ?_⟩
    rw [TLA.listNth_of_pos l (by omega)]
    have : ((n : Int) + 1 - 1).toNat = n := by omega
    rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
    rfl

theorem flush_forall_mem (P : Int → Prop) (l : List Int) :
    (∀ (E x : Int), 1 ≤ x → x ≤ (l.length : Int) → TLA.listNth l x = E → P E) ↔ (∀ E, E ∈ l → P E) := by
  constructor
  · intro h E hE
    obtain ⟨i, h1, h2, h3⟩ := (flush_mem_iff l E).2 hE
    exact h E i h1 h2 h3
  · intro h E x h1 h2 h3
    exact h E ((flush_mem_iff l E).1 ⟨x, h1, h2, h3⟩)

theorem flush_not_mem (l : List Int) (c : Int) :
    (∀ x : Int, 1 ≤ x → x ≤ (l.length : Int) → ¬ TLA.listNth l x = c) ↔ c ∉ l := by
  rw [← flush_mem_iff]
  constructor
  · intro h ⟨i, h1, h2, h3⟩
    exact h i h1 h2 h3
  · intro h x h1 h2 h3
    exact h ⟨x, h1, h2, h3⟩

theorem flush_last_mem (l : List Int) (h : l ≠ []) :
    TLA.listNth l (l.length : Int) ∈ l := by
  rw [← flush_mem_iff]
  have : 0 < l.length := List.length_pos_of_ne_nil h
  exact ⟨_, by omega, le_refl _, rfl⟩

theorem flush_mem_app (a b : List Int) (E : Int) :
    E ∈ Append.append a b ↔ E ∈ a ∨ E ∈ b := List.mem_append
end

-- lemma module flush_merge
section
theorem flush_last (h : ∀ (s : List Int) (x : Int), listNth (s ++ [x]) ((s.length : Int) + 1) = x)
    (a b : List Int) (v : Int) :
    (if Append.append a (Append.append b [v]) = [] then 0
      else listNth (Append.append a (Append.append b [v])) ((Append.append a (Append.append b [v])).length : Int)) = v := by
  have hne : Append.append a (Append.append b [v]) ≠ [] := by
    show a ++ (b ++ [v]) ≠ []
    simp
  rw [if_neg hne]
  have e : Append.append a (Append.append b [v]) = (a ++ b) ++ [v] := by
    show a ++ (b ++ [v]) = (a ++ b) ++ [v]
    rw [List.append_assoc]
  have hl : (((a ++ b) ++ [v]).length : Int) = ((a ++ b).length : Int) + 1 := by simp; omega
  rw [e, hl]
  exact h _ v
end

-- lemma module flush_pc_ne
section
theorem flush_pc_ne {pcT : Type} [pcT_EnumClass pcT] :
    (PcFlush : pcT) ≠ PcNestedIns ∧ (PcFlush : pcT) ≠ PcSet ∧
    (PcRtrn : pcT) ≠ PcFlush ∧ (PcRtrn : pcT) ≠ PcNestedIns ∧ (PcRtrn : pcT) ≠ PcSet := by
  have h := (distinctN_pairwise_neq _).1 (pcT_EnumClass.distinct (pcT := pcT))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  grind
end

-- ======================================================================
-- Baseline invariant for OpenAddress (direct inference on the concrete model).
--
-- Argument outline (see baseline-log.md):
--  * Regimes of the hash: f = (K-1) div (maxFp-minFp).
--      f = 0  (tblK ≤ maxFp - minFp): every fingerprint has the same probe
--             sequence modK i K; evictions sort cells inside that shared run.
--      f ≥ 1  (maxFp - minFp < tblK): homes are distinct, every fingerprint
--             sits at its home, inserts never fail, so no eviction happens.
--      L = 0: nothing is ever inserted; the table stays empty.
--  * Mutual exclusion of the evictor, via the waitCnt count.
--  * Table layout: each element lies in its insert probe range with its
--    earlier probe cells non-empty; no duplicates except the one cell the
--    insertion sort has copied.
--  * Each history element lies in the table (as e or -e), in external, or
--    in the evictor's `lo` while it sorts.
--  * Insert phase: the CAS argument (scanned cells are positive non-fp; a
--    copy of fp further on implies the current target is positive).
--  * Flush: newexternal merges the external elements below its last element.
-- ======================================================================

-- ---------------------------------------------------------------- basic
-- control flow: a writer past `pick` holds a fingerprint
invariant [fp_in_fps] pcOf WR ≠ PcPick → pcOf WR ≠ PcDone → inFps (fpOf WR)
-- CompleteAsSafety needs history ⊆ fps
invariant [history_in_fps] history E → inFps E
-- the single stack frame is pushed exactly while the procedure runs
invariant [stack_iff_proc] stackFull WR ↔ (pcOf WR = PcStrIns ∨ pcOf WR = PcNestedIns ∨ pcOf WR = PcSet ∨ pcOf WR = PcFlush ∨ pcOf WR = PcRtrn)
-- the evictor holds `evict`
invariant [evictor_evict] (pcOf WR = PcWaitIns ∨ pcOf WR = PcStrIns ∨ pcOf WR = PcNestedIns ∨ pcOf WR = PcSet ∨ pcOf WR = PcFlush ∨ pcOf WR = PcRtrn ∨ pcOf WR = PcEndEv) → evict
invariant [one_evictor] (pcOf WR = PcWaitIns ∨ pcOf WR = PcStrIns ∨ pcOf WR = PcNestedIns ∨ pcOf WR = PcSet ∨ pcOf WR = PcFlush ∨ pcOf WR = PcRtrn ∨ pcOf WR = PcEndEv) → (pcOf WR2 = PcWaitIns ∨ pcOf WR2 = PcStrIns ∨ pcOf WR2 = PcNestedIns ∨ pcOf WR2 = PcSet ∨ pcOf WR2 = PcFlush ∨ pcOf WR2 = PcRtrn ∨ pcOf WR2 = PcEndEv) → WR = WR2
-- while the procedure runs, every other writer waits
invariant [mutex] (pcOf WR = PcStrIns ∨ pcOf WR = PcNestedIns ∨ pcOf WR = PcSet ∨ pcOf WR = PcFlush ∨ pcOf WR = PcRtrn ∨ pcOf WR = PcEndEv) → WR2 ≠ WR → (pcOf WR2 = PcWaitEv ∨ pcOf WR2 = PcEndWEv ∨ pcOf WR2 = PcPut)
-- representation: `index` is never `empty` (expected is non-empty at onSnc)
invariant [idx_nonempty] ¬ idxEmpty WR

-- ---------------------------------------------------------------- counting
-- components: cnt
invariant [wait_count] ∃ c : Int → Int, c 0 = 0 ∧ (∀ WR, c (writerIdx WR + 1) = c (writerIdx WR) + (if pcOf WR = PcWaitEv ∨ pcOf WR = PcEndWEv then 1 else 0)) ∧ waitCnt = c cardWriter
-- components: cnt
invariant [full_wait] pcOf WR ≠ PcWaitEv → pcOf WR ≠ PcEndWEv → waitCnt = cardWriter - 1 + cardReader → WR2 ≠ WR → (pcOf WR2 = PcWaitEv ∨ pcOf WR2 = PcEndWEv)
derive [full_wait] from [wait_count]

-- ---------------------------------------------------------------- model facts (derived from the assumptions alone)
-- components: srt, tbl, ins, reg
invariant [modK_range] ∀ X : Int, 1 ≤ modK X tblK ∧ modK X tblK ≤ tblK
derive [modK_range] from []
-- components: srt
invariant [modK_succ_ne] 2 ≤ tblK → ∀ X : Int, modK (X + 1) tblK ≠ modK X tblK
derive [modK_succ_ne] from []
-- components: srt
invariant [modK_succ2_ne] 3 ≤ tblK → ∀ X : Int, modK (X + 2) tblK ≠ modK X tblK
derive [modK_succ2_ne] from []
-- components: tbl, ins, reg, ext
invariant [idxOf_range] ∀ F N : Int, 1 ≤ idxOf tblK minFp maxFp F N ∧ idxOf tblK minFp maxFp F N ≤ tblK
derive [idxOf_range] from []
-- components: tbl, ins, reg
invariant [probe_inj] ∀ F N1 N2 : Int, 0 ≤ N1 → N1 < N2 → N2 < tblK → idxOf tblK minFp maxFp F N1 ≠ idxOf tblK minFp maxFp F N2
derive [probe_inj] from []
-- f = 0: one shared probe sequence
-- components: srt, tbl, reg
invariant [regime_same] tblK ≤ maxFp - minFp → ∀ F N : Int, idxOf tblK minFp maxFp F N = modK N tblK
derive [regime_same] from []
-- f ≥ 1: distinct homes
-- components: reg
invariant [regime_distinct] maxFp - minFp < tblK → ∀ X1 X2 : Int, inFps X1 → inFps X2 → idxOf tblK minFp maxFp X1 0 = idxOf tblK minFp maxFp X2 0 → X1 = X2
derive [regime_distinct] from []
-- components: tbl, ext
invariant [absI_def] ∀ X : Int, (0 ≤ X → absI X = X) ∧ (X < 0 → absI X = - X)
derive [absI_def] from []
-- components: ins
invariant [minI_def] ∀ X Y : Int, (X < Y → minI X Y = X) ∧ (¬ X < Y → minI X Y = Y)
derive [minI_def] from []
-- components: ext
invariant [concat_contains] ∀ (Q1 Q2 : intSeq) (X : Int), seqContains (TSeq.concat Q1 Q2) X ↔ (seqContains Q1 X ∨ seqContains Q2 X)
derive [concat_contains] from []
-- components: ext
invariant [append_contains] ∀ (Q1 : intSeq) (X Y : Int), seqContains (TSeq.append Q1 Y) X ↔ (seqContains Q1 X ∨ X = Y)
derive [append_contains] from []
-- components: ext
invariant [sel_contains] ∀ (LO HI X : Int) (BD : Bool), seqContains (seqSelect external LO HI BD) X ↔ (seqContains external X ∧ LO < X ∧ (BD = false ∨ X < HI))
derive [sel_contains] from []
-- components: ext
invariant [sel_bounds] ∀ (LO HI N : Int) (BD : Bool), 1 ≤ N → N ≤ TSeq.len (seqSelect external LO HI BD) → LO < TSeq.nth (seqSelect external LO HI BD) N ∧ (BD = false ∨ TSeq.nth (seqSelect external LO HI BD) N < HI)
derive [sel_bounds] from []
-- components: ext
invariant [sel_sorted] ∀ (LO HI N : Int) (BD : Bool), 1 ≤ N → N < TSeq.len (seqSelect external LO HI BD) → TSeq.nth (seqSelect external LO HI BD) N < TSeq.nth (seqSelect external LO HI BD) (N + 1)
derive [sel_sorted] from [Sorted]

-- ---------------------------------------------------------------- regimes
-- f ≥ 1 and L ≥ 1: an insert always finds its home, so nobody evicts
-- components: reg
invariant [rb_no_evict] maxFp - minFp < tblK → 1 ≤ capL → ¬ evict
-- components: reg
invariant [rb_no_tryev] maxFp - minFp < tblK → 1 ≤ capL → pcOf WR ≠ PcTryEv
-- components: reg
invariant [rb_ext_empty] maxFp - minFp < tblK → TSeq.len external = 0
-- components: reg
invariant [rb_pos] maxFp - minFp < tblK → ¬ tableEmpty S1 → 0 < tableVal S1
-- components: reg
invariant [rb_at_home] maxFp - minFp < tblK → ¬ tableEmpty S1 → S1 = idxOf tblK minFp maxFp (tableVal S1) 0
-- components: reg
invariant [rb_idx0] maxFp - minFp < tblK → (pcOf WR = PcInsrt ∨ pcOf WR = PcIsMth ∨ pcOf WR = PcCas) → idxOfW WR = 0
-- L = 0: the table stays empty
-- components: reg
invariant [ra_empty] capL = 0 → tableEmpty S1
-- components: reg
invariant [ra_no_hist] capL = 0 → ¬ history E
-- components: reg, srt
invariant [ra_lo] capL = 0 → (pcOf WR = PcNestedIns ∨ pcOf WR = PcSet) → loEmpty WR
-- components: reg, ext
invariant [ra_nx] capL = 0 → TSeq.len newexternal = 0
-- the sort only runs in the shared-probe regime (or on an empty table)
-- components: srt, reg
invariant [sort_regime] (pcOf WR = PcStrIns ∨ pcOf WR = PcNestedIns ∨ pcOf WR = PcSet ∨ pcOf WR = PcFlush) → capL = 0 ∨ tblK ≤ maxFp - minFp

-- ---------------------------------------------------------------- table layout
-- components: tbl
invariant [empty_zero] tableEmpty S1 → tableVal S1 = 0
-- components: tbl
invariant [outside_empty] (S1 < 1 ∨ tblK < S1) → tableEmpty S1
-- components: tbl
invariant [nonempty_nonzero] ¬ tableEmpty S1 → tableVal S1 ≠ 0
-- components: tbl
invariant [pos_hist] ¬ tableEmpty S1 → 0 < tableVal S1 → history (tableVal S1)
-- components: tbl
invariant [neg_hist] ¬ tableEmpty S1 → tableVal S1 < 0 → history (- tableVal S1)
-- each element lies in its insert probe range 0..L-1
-- components: tbl
invariant [cell_range_pos] ¬ tableEmpty S1 → 0 < tableVal S1 → ∃ N, 0 ≤ N ∧ N < capL ∧ S1 = idxOf tblK minFp maxFp (tableVal S1) N
-- components: tbl
invariant [cell_range_neg] ¬ tableEmpty S1 → tableVal S1 < 0 → ∃ N, 0 ≤ N ∧ N < capL ∧ S1 = idxOf tblK minFp maxFp (- tableVal S1) N
-- linear probing: the probe cells before a positive element are non-empty
-- components: tbl
invariant [probe_prefix] ¬ tableEmpty S1 → 0 < tableVal S1 → 0 ≤ N2 → N2 < N1 → N1 < capL → S1 = idxOf tblK minFp maxFp (tableVal S1) N1 → ¬ tableEmpty (idxOf tblK minFp maxFp (tableVal S1) N2)
-- no two cells share an absolute value, except the cell the sort has copied
-- components: tbl, srt
invariant [nodup] S1 ≠ S2 → ¬ tableEmpty S1 → ¬ tableEmpty S2 → (tableVal S1 = tableVal S2 ∨ tableVal S1 = - tableVal S2) → ∃ WR, (pcOf WR = PcNestedIns ∨ pcOf WR = PcSet) ∧ ej WR < ei WR ∧ ((S1 = modK (ej WR + 1) tblK ∧ S2 = modK (ej WR + 2) tblK) ∨ (S2 = modK (ej WR + 1) tblK ∧ S1 = modK (ej WR + 2) tblK))

-- ---------------------------------------------------------------- where history lives
-- components: ext
invariant [hist_located] history E → (∃ S1, ¬ tableEmpty S1 ∧ (tableVal S1 = E ∨ tableVal S1 = - E)) ∨ seqContains external E ∨ (∃ WR, (pcOf WR = PcNestedIns ∨ pcOf WR = PcSet) ∧ ¬ loEmpty WR ∧ lo WR = E)
-- components: ext
invariant [ext_hist] seqContains external E → history E
-- components: ext
invariant [next_hist] seqContains newexternal E → history E
-- components: ext, tbl
invariant [pos_not_ext] ¬ tableEmpty S1 → 0 < tableVal S1 → ¬ seqContains external (tableVal S1)
-- components: ext, tbl
invariant [pos_not_next] ¬ tableEmpty S1 → 0 < tableVal S1 → ¬ seqContains newexternal (tableVal S1)
-- components: ext, tbl
invariant [neg_in_ext] ¬ tableEmpty S1 → tableVal S1 < 0 → seqContains external (- tableVal S1) ∨ seqContains newexternal (- tableVal S1)
-- newexternal is empty outside the flush loop
-- components: ext
invariant [nx_quiet] (pcOf WR = PcWaitIns ∨ pcOf WR = PcStrIns ∨ pcOf WR = PcNestedIns ∨ pcOf WR = PcSet ∨ pcOf WR = PcRtrn ∨ pcOf WR = PcEndEv) → TSeq.len newexternal = 0
-- components: ext
invariant [nx_noevict] ¬ evict → TSeq.len newexternal = 0
-- flush: external elements up to the last flushed one are merged already
-- components: ext
invariant [fl_merged] pcOf WR = PcFlush → seqContains external E → E ≤ largestElem newexternal → seqContains newexternal E

-- ---------------------------------------------------------------- locals of the procedure
-- components: srt
invariant [saved_lo_zero] stackFull WR → savedLo WR = 0 ∧ ¬ savedLoEmpty WR
-- components: srt
invariant [lo_zero_outside] ¬ stackFull WR → lo WR = 0 ∧ ¬ loEmpty WR
-- components: srt
invariant [lo_empty_zero] loEmpty WR → lo WR = 0
-- components: srt, ext
invariant [lo_hist] ¬ loEmpty WR → 0 < lo WR → history (lo WR)
-- components: srt
invariant [str_ej] pcOf WR = PcStrIns → ej WR = ei WR
-- CTI StrIns/nested_ej: ei could be negative at StrIns
-- components: srt
invariant [ei_pos] (pcOf WR = PcStrIns ∨ pcOf WR = PcNestedIns ∨ pcOf WR = PcSet) → 1 ≤ ei WR
-- CTI SetCell/pos_not_ext: the extracted element is not in external
-- components: srt, ext
invariant [lo_not_ext] (pcOf WR = PcNestedIns ∨ pcOf WR = PcSet) → ¬ loEmpty WR → 0 < lo WR → ¬ seqContains external (lo WR)
-- components: srt
invariant [nested_ej] pcOf WR = PcNestedIns → 0 ≤ ej WR ∧ ej WR ≤ ei WR
-- components: srt
invariant [set_ej] pcOf WR = PcSet → -1 ≤ ej WR ∧ ej WR ≤ ei WR
-- before the first shift, lo is still in its cell
-- components: srt
invariant [sort_cur] (pcOf WR = PcNestedIns ∨ pcOf WR = PcSet) → ej WR = ei WR → tableVal (modK (ei WR + 1) tblK) = lo WR ∧ (tableEmpty (modK (ei WR + 1) tblK) ↔ loEmpty WR)
-- after a shift, the cells ej+1 and ej+2 hold the same element
-- components: srt
invariant [sort_dup] (pcOf WR = PcNestedIns ∨ pcOf WR = PcSet) → ej WR < ei WR → tableVal (modK (ej WR + 1) tblK) = tableVal (modK (ej WR + 2) tblK) ∧ ¬ tableEmpty (modK (ej WR + 1) tblK) ∧ ¬ tableEmpty (modK (ej WR + 2) tblK) ∧ 0 < tableVal (modK (ej WR + 1) tblK)
-- components: srt
invariant [sort_lo] (pcOf WR = PcNestedIns ∨ pcOf WR = PcSet) → ej WR < ei WR → ¬ loEmpty WR ∧ 0 < lo WR
-- two distinct non-empty cells in the shared run need L ≥ 2
-- components: srt
invariant [sort_K] (pcOf WR = PcNestedIns ∨ pcOf WR = PcSet) → ej WR < ei WR → 2 ≤ capL
-- the extracted element appears nowhere else
-- components: srt
invariant [lo_unique] (pcOf WR = PcNestedIns ∨ pcOf WR = PcSet) → ¬ loEmpty WR → ¬ tableEmpty S1 → (tableVal S1 = lo WR ∨ tableVal S1 = - lo WR) → ej WR = ei WR ∧ S1 = modK (ei WR + 1) tblK

-- ---------------------------------------------------------------- insert phase
-- components: ins
invariant [chk_init] pcOf WR = PcChkSnc → idxOfW WR = 0 ∧ expectedOf WR = capL ∧ ¬ expectedEmpty WR
-- components: ins
invariant [cntns_ranges] pcOf WR = PcCntns → 0 ≤ idxOfW WR ∧ idxOfW WR ≤ capL ∧ 0 ≤ expectedOf WR ∧ expectedOf WR ≤ capL ∧ (expectedOf WR ≤ idxOfW WR ∨ expectedOf WR = capL) ∧ ¬ expectedEmpty WR
-- components: ins
invariant [onsnc_ranges] pcOf WR = PcOnSnc → 0 ≤ expectedOf WR ∧ expectedOf WR ≤ idxOfW WR ∧ idxOfW WR ≤ capL ∧ ¬ expectedEmpty WR
-- components: ins
invariant [insrt_range] pcOf WR = PcInsrt → 0 ≤ idxOfW WR ∧ idxOfW WR ≤ capL
-- components: ins
invariant [ismth_range] (pcOf WR = PcIsMth ∨ pcOf WR = PcCas) → 0 ≤ idxOfW WR ∧ idxOfW WR < capL
-- components: ins
invariant [cas_expected] pcOf WR = PcCas → expectedEmpty WR ∨ (expectedOf WR < 0 ∧ expectedOf WR ≠ - fpOf WR)
-- components: ins
invariant [cntns_ext] (pcOf WR = PcCntns ∨ pcOf WR = PcOnSnc) → TSeq.len external ≠ 0
-- components: ins, ext
invariant [ins_nx] (pcOf WR = PcChkSnc ∨ pcOf WR = PcCntns ∨ pcOf WR = PcOnSnc ∨ pcOf WR = PcInsrt ∨ pcOf WR = PcIsMth ∨ pcOf WR = PcCas) → TSeq.len newexternal = 0
-- components: ins, ext
invariant [ins_not_ext] (pcOf WR = PcInsrt ∨ pcOf WR = PcIsMth ∨ pcOf WR = PcCas) → ¬ seqContains external (fpOf WR)
-- the probe cells already passed hold other positive fingerprints
-- components: ins
invariant [ins_scanned] (pcOf WR = PcInsrt ∨ pcOf WR = PcIsMth ∨ pcOf WR = PcCas) → 0 ≤ N1 → N1 < idxOfW WR → ¬ tableEmpty (idxOf tblK minFp maxFp (fpOf WR) N1) ∧ 0 < tableVal (idxOf tblK minFp maxFp (fpOf WR) N1) ∧ tableVal (idxOf tblK minFp maxFp (fpOf WR) N1) ≠ fpOf WR
-- components: ins
invariant [cntns_scanned] (pcOf WR = PcCntns ∨ pcOf WR = PcOnSnc) → 0 ≤ N1 → N1 < idxOfW WR → N1 < expectedOf WR → ¬ tableEmpty (idxOf tblK minFp maxFp (fpOf WR) N1) ∧ 0 < tableVal (idxOf tblK minFp maxFp (fpOf WR) N1) ∧ tableVal (idxOf tblK minFp maxFp (fpOf WR) N1) ≠ fpOf WR
-- components: ins
invariant [ismth_pos] pcOf WR = PcIsMth → ¬ tableEmpty (idxOf tblK minFp maxFp (fpOf WR) (idxOfW WR)) ∧ 0 < tableVal (idxOf tblK minFp maxFp (fpOf WR) (idxOfW WR))
-- the CAS target either still holds `expected` or became positive
-- components: ins
invariant [cas_pending] pcOf WR = PcCas → ((tableEmpty (idxOf tblK minFp maxFp (fpOf WR) (idxOfW WR)) ∧ expectedEmpty WR) ∨ (¬ tableEmpty (idxOf tblK minFp maxFp (fpOf WR) (idxOfW WR)) ∧ ¬ expectedEmpty WR ∧ tableVal (idxOf tblK minFp maxFp (fpOf WR) (idxOfW WR)) = expectedOf WR)) ∨ (¬ tableEmpty (idxOf tblK minFp maxFp (fpOf WR) (idxOfW WR)) ∧ 0 < tableVal (idxOf tblK minFp maxFp (fpOf WR) (idxOfW WR)))
-- a CAS that can still succeed inserts a fingerprint the table lacks
-- components: ins
invariant [cas_unique] pcOf WR = PcCas → ((tableEmpty (idxOf tblK minFp maxFp (fpOf WR) (idxOfW WR)) ∧ expectedEmpty WR) ∨ (¬ tableEmpty (idxOf tblK minFp maxFp (fpOf WR) (idxOfW WR)) ∧ ¬ expectedEmpty WR ∧ tableVal (idxOf tblK minFp maxFp (fpOf WR) (idxOfW WR)) = expectedOf WR)) → ¬ tableEmpty S1 → tableVal S1 ≠ fpOf WR
-- a copy of fp further along the probe run implies the cells up to it are positive
-- components: ins
invariant [ins_ahead] (pcOf WR = PcInsrt ∨ pcOf WR = PcIsMth ∨ pcOf WR = PcCas) → 0 ≤ N1 → N1 < capL → ¬ tableEmpty (idxOf tblK minFp maxFp (fpOf WR) N1) → tableVal (idxOf tblK minFp maxFp (fpOf WR) N1) = fpOf WR → idxOfW WR ≤ N2 → N2 < N1 → ¬ tableEmpty (idxOf tblK minFp maxFp (fpOf WR) N2) ∧ 0 < tableVal (idxOf tblK minFp maxFp (fpOf WR) N2)
-- components: ins
invariant [cntns_ahead] pcOf WR = PcCntns → 0 ≤ N1 → N1 < capL → ¬ tableEmpty (idxOf tblK minFp maxFp (fpOf WR) N1) → tableVal (idxOf tblK minFp maxFp (fpOf WR) N1) = fpOf WR → idxOfW WR ≤ N1 ∨ (∀ N2, expectedOf WR ≤ N2 → N2 < N1 → ¬ tableEmpty (idxOf tblK minFp maxFp (fpOf WR) N2) ∧ 0 < tableVal (idxOf tblK minFp maxFp (fpOf WR) N2))
-- components: ins
invariant [onsnc_ahead] pcOf WR = PcOnSnc → 0 ≤ N1 → N1 < capL → ¬ tableEmpty (idxOf tblK minFp maxFp (fpOf WR) N1) → tableVal (idxOf tblK minFp maxFp (fpOf WR) N1) = fpOf WR → expectedOf WR ≤ N2 → N2 < N1 → ¬ tableEmpty (idxOf tblK minFp maxFp (fpOf WR) N2) ∧ 0 < tableVal (idxOf tblK minFp maxFp (fpOf WR) N2)

-- ---------------------------------------------------------------- safety properties
-- components of Sorted: ext
-- components of Contains: ext, tbl
-- components of Consistent: ext, tbl
-- components of Duplicates: tbl
derive [Contains] from [hist_located, cell_range_pos, cell_range_neg, evictor_evict, history_in_fps, pos_hist, neg_hist, ext_hist, lo_hist]
derive [Consistent] from [hist_located, cell_range_pos, cell_range_neg, pos_not_ext, neg_in_ext, nx_noevict, evictor_evict, history_in_fps, absI_def]
derive [Duplicates] from [nodup, evictor_evict, absI_def]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
@[veil]
theorem regime_distinct_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@regime_distinct ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub th st) := by
  unveil_named [] (assumptions := [k_positive, fps_two_elements, min_fp_least, max_fp_greatest])
  intro hlt X1 X2 i1 i2 h
  obtain ⟨x, y, hxy, hx, hy⟩ := h_fps_two_elements
  have a1 := h_min_fp_least x hx
  have a2 := h_min_fp_least y hy
  have b1 := h_max_fp_greatest x hx
  have b2 := h_max_fp_greatest y hy
  exact regime_distinct_lem _ _ _ _ _ h_k_positive (by omega) hlt (h_min_fp_least _ i1) (h_max_fp_greatest _ i1) (h_min_fp_least _ i2) (h_max_fp_greatest _ i2) h

@[veil]
theorem regime_same_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@regime_same ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub th st) := by
  unveil_named [] (assumptions := [k_positive])
  intro h F N
  exact regime_same_lem _ _ _ _ _ h_k_positive h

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
      (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub th) →
        (@modK_succ_ne ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub th st) := by
  unveil_named []
  intro h X
  exact modK_succ_ne_lem _ _ h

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
      (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub th) →
        (@modK_succ2_ne ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub th st) := by
  unveil_named []
  intro h X
  exact modK_succ2_ne_lem _ _ h

@[veil]
theorem concat_contains_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@concat_contains ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub th st) := by
  unveil_named [] (assumptions := [seq_concat_length, seq_concat_left, seq_concat_right])
  constructor
  · rintro ⟨i, h1, h2, h3⟩
    by_cases hi : i ≤ (Q1.length : Int)
    · left
      exact ⟨i, h1, hi, by rw [← h_seq_concat_left Q1 Q2 i h1 hi]; exact h3⟩
    · right
      have hi' : (Q1.length : Int) < i := by omega
      refine ⟨i - Q1.length, by omega, by omega, ?_⟩
      rw [← h_seq_concat_right Q1 Q2 i hi' h2]; exact h3
  · rintro (⟨i, h1, h2, h3⟩ | ⟨i, h1, h2, h3⟩)
    · exact ⟨i, h1, by omega, by rw [h_seq_concat_left Q1 Q2 i h1 h2]; exact h3⟩
    · refine ⟨i + Q1.length, by omega, by omega, ?_⟩
      have := h_seq_concat_right Q1 Q2 (i + Q1.length) (by omega) (by omega)
      rw [this]
      simpa using h3

@[veil]
theorem idxOf_range_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@idxOf_range ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub th st) := by
  unveil_named [] (assumptions := [k_positive])
  exact idxOf_range_lem _ _ _ _ _ h_k_positive

@[veil]
theorem modK_range_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@modK_range ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [] (assumptions := [k_positive])
  exact modK_range_lem _ _ h_k_positive

@[veil]
theorem minI_def_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@minI_def ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named []
  unfold minI
  constructor <;> intro h <;> simp [h]

@[veil]
theorem absI_def_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@absI_def ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named []
  unfold absI
  constructor <;> intro h <;> simp [h]

@[veil]
theorem full_wait_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@wait_count ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
            (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT
            pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@full_wait ρ σ writer writer_dec_eq writer_inhabited (List Int)
            (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
            (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
            σ_sub ρ_sub th st) := by
  unveil_named [wait_count] (assumptions := [writer_idx_range, writer_idx_injective, writer_idx_onto, card_reader_nonneg])
  intro h1 h2 hx hne
  __veil_neutralize_decidable_inst at h_wait_count
  exact @wait_count_full _ (fun w => st.pcOf w = PcWaitEv ∨ st.pcOf w = PcEndWEv) (fun _ => Classical.propDecidable _) th.writerIdx th.cardWriter th.cardReader st.waitCnt
    h_writer_idx_range h_writer_idx_injective h_writer_idx_onto h_card_reader_nonneg h_wait_count hx WR WR2 hne
    (fun h => h.elim h1 h2)

@[veil]
theorem probe_inj_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@probe_inj ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [] (assumptions := [k_positive])
  intro a b c d
  exact probe_inj_lem _ _ _ _ _ _ h_k_positive a b c d

@[veil]
theorem sel_contains_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@sel_contains ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub
          ρ_sub th st) := by
  unveil_named [] (assumptions := [seq_length_nonneg, seq_rank_zero, seq_rank_step, seq_select_length, seq_select_entry])
  cases BD
  · obtain ⟨hz, -⟩ := h_seq_rank_zero st.external LO HI
    obtain ⟨hs, -⟩ := h_seq_rank_step st.external LO HI
    obtain ⟨hl, -⟩ := h_seq_select_length st.external LO HI
    obtain ⟨he, -⟩ := h_seq_select_entry st.external LO HI
    have := seq_sel_contains_gen (st.external.length : Int) _ (by omega) (listNth st.external)
      (listNth (th.seqSelect st.external LO HI false)) (th.seqRank st.external LO HI false) (fun x => LO < x) hz
      (fun i a b c => by have := hs i a b; rw [if_pos c] at this; exact this)
      (fun i a b c => by have := hs i a b; rw [if_neg c] at this; omega)
      hl (fun i a b c => he i a b c) X
    rw [this]
    simp
  · obtain ⟨-, hz⟩ := h_seq_rank_zero st.external LO HI
    obtain ⟨-, hs⟩ := h_seq_rank_step st.external LO HI
    obtain ⟨-, hl⟩ := h_seq_select_length st.external LO HI
    obtain ⟨-, he⟩ := h_seq_select_entry st.external LO HI
    have := seq_sel_contains_gen (st.external.length : Int) _ (by omega) (listNth st.external)
      (listNth (th.seqSelect st.external LO HI true)) (th.seqRank st.external LO HI true) (fun x => LO < x ∧ x < HI) hz
      (fun i a b c => by have := hs i a b; rw [if_pos c] at this; exact this)
      (fun i a b c => by have := hs i a b; rw [if_neg c] at this; omega)
      hl (fun i a b c => he i a b c.1 c.2) X
    rw [this]
    simp

@[veil]
theorem sel_bounds_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@sel_bounds ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named [] (assumptions := [seq_length_nonneg, seq_rank_zero, seq_rank_step, seq_select_length, seq_select_entry])
  intro hN1 hN2
  cases BD
  · obtain ⟨hz, -⟩ := h_seq_rank_zero st.external LO HI
    obtain ⟨hs, -⟩ := h_seq_rank_step st.external LO HI
    obtain ⟨hl, -⟩ := h_seq_select_length st.external LO HI
    obtain ⟨he, -⟩ := h_seq_select_entry st.external LO HI
    have := seq_sel_bounds_gen (st.external.length : Int) _ (by omega) (listNth st.external)
      (listNth (th.seqSelect st.external LO HI false)) (th.seqRank st.external LO HI false) (fun x => LO < x) hz
      (fun i a b c => by have := hs i a b; rw [if_pos c] at this; exact this)
      (fun i a b c => by have := hs i a b; rw [if_neg c] at this; omega)
      hl (fun i a b c => he i a b c) N hN1 (by omega)
    simp [this]
  · obtain ⟨-, hz⟩ := h_seq_rank_zero st.external LO HI
    obtain ⟨-, hs⟩ := h_seq_rank_step st.external LO HI
    obtain ⟨-, hl⟩ := h_seq_select_length st.external LO HI
    obtain ⟨-, he⟩ := h_seq_select_entry st.external LO HI
    have := seq_sel_bounds_gen (st.external.length : Int) _ (by omega) (listNth st.external)
      (listNth (th.seqSelect st.external LO HI true)) (th.seqRank st.external LO HI true) (fun x => LO < x ∧ x < HI) hz
      (fun i a b c => by have := hs i a b; rw [if_pos c] at this; exact this)
      (fun i a b c => by have := hs i a b; rw [if_neg c] at this; omega)
      hl (fun i a b c => he i a b c.1 c.2) N hN1 (by omega)
    simp [this]

@[veil]
theorem sel_sorted_derived (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Sorted ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
            (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT
            pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
          (@sel_sorted ρ σ writer writer_dec_eq writer_inhabited (List Int)
            (@_root_.OpenAddress.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress.proof_inst.intSeq_inhabited)
            (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
            σ_sub ρ_sub th st) := by
  unveil_named [Sorted] (assumptions := [seq_length_nonneg, seq_rank_zero, seq_rank_step, seq_select_length, seq_select_entry])
  intro hN1 hN2
  have hsort := h_Sorted.1
  cases BD
  · obtain ⟨hz, -⟩ := h_seq_rank_zero st.external LO HI
    obtain ⟨hs, -⟩ := h_seq_rank_step st.external LO HI
    obtain ⟨hl, -⟩ := h_seq_select_length st.external LO HI
    obtain ⟨he, -⟩ := h_seq_select_entry st.external LO HI
    exact seq_sel_sorted_gen (st.external.length : Int) _ (by omega) (listNth st.external)
      (listNth (th.seqSelect st.external LO HI false)) (th.seqRank st.external LO HI false) (fun x => LO < x) hz
      (fun i a b c => by have := hs i a b; rw [if_pos c] at this; exact this)
      (fun i a b c => by have := hs i a b; rw [if_neg c] at this; omega)
      hl (fun i a b c => he i a b c) hsort N hN1 (by omega)
  · obtain ⟨-, hz⟩ := h_seq_rank_zero st.external LO HI
    obtain ⟨-, hs⟩ := h_seq_rank_step st.external LO HI
    obtain ⟨-, hl⟩ := h_seq_select_length st.external LO HI
    obtain ⟨-, he⟩ := h_seq_select_entry st.external LO HI
    exact seq_sel_sorted_gen (st.external.length : Int) _ (by omega) (listNth st.external)
      (listNth (th.seqSelect st.external LO HI true)) (th.seqRank st.external LO HI true) (fun x => LO < x ∧ x < HI) hz
      (fun i a b c => by have := hs i a b; rw [if_pos c] at this; exact this)
      (fun i a b c => by have := hs i a b; rw [if_neg c] at this; omega)
      hl (fun i a b c => he i a b c.1 c.2) hsort N hN1 (by omega)

@[veil]
theorem initializer_wait_count (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
      (@wait_count ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
        (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
        pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [] (assumptions := [])
  have hne := wait_pc_ne (pcT := pcT)
  refine ⟨fun _ => 0, rfl, ?_, rfl⟩
  intro WR
  simp [hne]

@[veil]
theorem Put_wait_count (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@wait_count ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [wait_count] (assumptions := [writer_idx_range, writer_idx_injective])
  have hne := wait_pc_ne (pcT := pcT)
  intro hpc
  split_ifs with he
  · refine wait_count_step_fn _ _ _ _ _ _ 1 w rfl h_writer_idx_range h_writer_idx_injective ?_ ?_ h_wait_count
    · intro v hv
      have : ¬ w = v := fun h => hv h.symm
      simp [this]
    · simp [hpc, hne]
  · obtain ⟨c, h0, hs, hx⟩ := h_wait_count
    refine ⟨c, h0, ?_, hx⟩
    intro WR
    rw [hs WR]
    by_cases h : w = WR
    · subst h; simp [hpc, hne]
    · simp [h]

@[veil]
theorem WaitEv_wait_count (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@WaitEv.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub)
        (@wait_count ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [wait_count] (assumptions := [])
  have hne := wait_pc_ne (pcT := pcT)
  intro hpc
  intros
  try split_ifs
  all_goals
    obtain ⟨c, h0, hs, hx⟩ := h_wait_count
    refine ⟨c, h0, ?_, hx⟩
    intro WR
    rw [hs WR]
    by_cases h : w = WR
    · subst h; simp [hpc, hne]
    · simp [h]

@[veil]
theorem PickDone_wait_count (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@wait_count ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [wait_count] (assumptions := [])
  have hne := wait_pc_ne (pcT := pcT)
  intro hpc
  intros
  try split_ifs
  all_goals
    obtain ⟨c, h0, hs, hx⟩ := h_wait_count
    refine ⟨c, h0, ?_, hx⟩
    intro WR
    rw [hs WR]
    by_cases h : w = WR
    · subst h; simp [hpc, hne]
    · simp [h]

@[veil]
theorem PickChoose_wait_count (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@wait_count ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [wait_count] (assumptions := [])
  have hne := wait_pc_ne (pcT := pcT)
  intro hpc
  intros
  try split_ifs
  all_goals
    obtain ⟨c, h0, hs, hx⟩ := h_wait_count
    refine ⟨c, h0, ?_, hx⟩
    intro WR
    rw [hs WR]
    by_cases h : w = WR
    · subst h; simp [hpc, hne]
    · simp [h]

@[veil]
theorem ChkSnc_wait_count (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@wait_count ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [wait_count] (assumptions := [])
  have hne := wait_pc_ne (pcT := pcT)
  intro hpc
  intros
  try split_ifs
  all_goals
    obtain ⟨c, h0, hs, hx⟩ := h_wait_count
    refine ⟨c, h0, ?_, hx⟩
    intro WR
    rw [hs WR]
    by_cases h : w = WR
    · subst h; simp [hpc, hne]
    · simp [h]

@[veil]
theorem OnSnc_wait_count (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@wait_count ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [wait_count] (assumptions := [])
  have hne := wait_pc_ne (pcT := pcT)
  intro hpc
  intros
  try split_ifs
  all_goals try intros
  all_goals try split_ifs
  all_goals try intros
  all_goals
    obtain ⟨c, h0, hs, hx⟩ := h_wait_count
    refine ⟨c, h0, ?_, hx⟩
    intro WR
    rw [hs WR]
    by_cases h : w = WR
    · subst h; simp [hpc, hne]
    · simp [h]

@[veil]
theorem TryEv_wait_count (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@wait_count ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [wait_count] (assumptions := [])
  have hne := wait_pc_ne (pcT := pcT)
  intro hpc
  intros
  try split_ifs
  all_goals try intros
  all_goals try split_ifs
  all_goals try intros
  all_goals
    obtain ⟨c, h0, hs, hx⟩ := h_wait_count
    refine ⟨c, h0, ?_, hx⟩
    intro WR
    rw [hs WR]
    by_cases h : w = WR
    · subst h; simp [hpc, hne]
    · simp [h]

@[veil]
theorem Cntns_wait_count (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@wait_count ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [wait_count] (assumptions := [])
  have hne := wait_pc_ne (pcT := pcT)
  intro hpc
  have hp1 : st.pcOf w ≠ PcWaitEv := by simp [hpc, hne]
  have hp2 : st.pcOf w ≠ PcEndWEv := by simp [hpc, hne]
  have key : ∀ q : pcT, q ≠ PcWaitEv → q ≠ PcEndWEv → ∃ c : ℤ → ℤ, c 0 = 0 ∧ (∀ WR, c (th.writerIdx WR + 1) = c (th.writerIdx WR) + if (if w = WR then q else st.pcOf WR) = PcWaitEv ∨ (if w = WR then q else st.pcOf WR) = PcEndWEv then 1 else 0) ∧ st.waitCnt = c th.cardWriter := by
    intro q hq1 hq2
    obtain ⟨c, h0, hs, hx⟩ := h_wait_count
    refine ⟨c, h0, ?_, hx⟩
    intro WR
    rw [hs WR]
    by_cases h : w = WR
    · subst h; simp [hq1, hq2, hp1, hp2]
    · simp [h]
  repeat' (first | apply And.intro | intro _ | split_ifs)
  all_goals exact key _ (by simp [hne]) (by simp [hne])

@[veil]
theorem IsMth_wait_count (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@wait_count ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [wait_count] (assumptions := [])
  have hne := wait_pc_ne (pcT := pcT)
  intro hpc
  have hp1 : st.pcOf w ≠ PcWaitEv := by simp [hpc, hne]
  have hp2 : st.pcOf w ≠ PcEndWEv := by simp [hpc, hne]
  have key : ∀ q : pcT, q ≠ PcWaitEv → q ≠ PcEndWEv → ∃ c : ℤ → ℤ, c 0 = 0 ∧ (∀ WR, c (th.writerIdx WR + 1) = c (th.writerIdx WR) + if (if w = WR then q else st.pcOf WR) = PcWaitEv ∨ (if w = WR then q else st.pcOf WR) = PcEndWEv then 1 else 0) ∧ st.waitCnt = c th.cardWriter := by
    intro q hq1 hq2
    obtain ⟨c, h0, hs, hx⟩ := h_wait_count
    refine ⟨c, h0, ?_, hx⟩
    intro WR
    rw [hs WR]
    by_cases h : w = WR
    · subst h; simp [hq1, hq2, hp1, hp2]
    · simp [h]
  repeat' (first | apply And.intro | intro _ | split_ifs)
  all_goals exact key _ (by simp [hne]) (by simp [hne])

@[veil]
theorem Cas_wait_count (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@wait_count ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [wait_count] (assumptions := [])
  have hne := wait_pc_ne (pcT := pcT)
  intro hpc
  have hp1 : st.pcOf w ≠ PcWaitEv := by simp [hpc, hne]
  have hp2 : st.pcOf w ≠ PcEndWEv := by simp [hpc, hne]
  have key : ∀ q : pcT, q ≠ PcWaitEv → q ≠ PcEndWEv → ∃ c : ℤ → ℤ, c 0 = 0 ∧ (∀ WR, c (th.writerIdx WR + 1) = c (th.writerIdx WR) + if (if w = WR then q else st.pcOf WR) = PcWaitEv ∨ (if w = WR then q else st.pcOf WR) = PcEndWEv then 1 else 0) ∧ st.waitCnt = c th.cardWriter := by
    intro q hq1 hq2
    obtain ⟨c, h0, hs, hx⟩ := h_wait_count
    refine ⟨c, h0, ?_, hx⟩
    intro WR
    rw [hs WR]
    by_cases h : w = WR
    · subst h; simp [hq1, hq2, hp1, hp2]
    · simp [h]
  repeat' (first | apply And.intro | intro _ | split_ifs)
  all_goals exact key _ (by simp [hne]) (by simp [hne])

@[veil]
theorem Insrt_wait_count (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@wait_count ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [wait_count] (assumptions := [])
  have hne := wait_pc_ne (pcT := pcT)
  intro hpc
  have hp1 : st.pcOf w ≠ PcWaitEv := by simp [hpc, hne]
  have hp2 : st.pcOf w ≠ PcEndWEv := by simp [hpc, hne]
  have key : ∀ q : pcT, q ≠ PcWaitEv → q ≠ PcEndWEv → ∃ c : ℤ → ℤ, c 0 = 0 ∧ (∀ WR, c (th.writerIdx WR + 1) = c (th.writerIdx WR) + if (if w = WR then q else st.pcOf WR) = PcWaitEv ∨ (if w = WR then q else st.pcOf WR) = PcEndWEv then 1 else 0) ∧ st.waitCnt = c th.cardWriter := by
    intro q hq1 hq2
    obtain ⟨c, h0, hs, hx⟩ := h_wait_count
    refine ⟨c, h0, ?_, hx⟩
    intro WR
    rw [hs WR]
    by_cases h : w = WR
    · subst h; simp [hq1, hq2, hp1, hp2]
    · simp [h]
  repeat' (first | apply And.intro | intro _ | split_ifs)
  all_goals exact key _ (by simp [hne]) (by simp [hne])

@[veil]
theorem WaitIns_wait_count (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@wait_count ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [wait_count] (assumptions := [])
  have hne := wait_pc_ne (pcT := pcT)
  intro hpc
  have hp1 : st.pcOf w ≠ PcWaitEv := by simp [hpc, hne]
  have hp2 : st.pcOf w ≠ PcEndWEv := by simp [hpc, hne]
  have key : ∀ q : pcT, q ≠ PcWaitEv → q ≠ PcEndWEv → ∃ c : ℤ → ℤ, c 0 = 0 ∧ (∀ WR, c (th.writerIdx WR + 1) = c (th.writerIdx WR) + if (if w = WR then q else st.pcOf WR) = PcWaitEv ∨ (if w = WR then q else st.pcOf WR) = PcEndWEv then 1 else 0) ∧ st.waitCnt = c th.cardWriter := by
    intro q hq1 hq2
    obtain ⟨c, h0, hs, hx⟩ := h_wait_count
    refine ⟨c, h0, ?_, hx⟩
    intro WR
    rw [hs WR]
    by_cases h : w = WR
    · subst h; simp [hq1, hq2, hp1, hp2]
    · simp [h]
  repeat' (first | apply And.intro | intro _ | split_ifs)
  all_goals exact key _ (by simp [hne]) (by simp [hne])

@[veil]
theorem EndEv_wait_count (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@wait_count ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [wait_count] (assumptions := [])
  have hne := wait_pc_ne (pcT := pcT)
  intro hpc
  have hp1 : st.pcOf w ≠ PcWaitEv := by simp [hpc, hne]
  have hp2 : st.pcOf w ≠ PcEndWEv := by simp [hpc, hne]
  have key : ∀ q : pcT, q ≠ PcWaitEv → q ≠ PcEndWEv → ∃ c : ℤ → ℤ, c 0 = 0 ∧ (∀ WR, c (th.writerIdx WR + 1) = c (th.writerIdx WR) + if (if w = WR then q else st.pcOf WR) = PcWaitEv ∨ (if w = WR then q else st.pcOf WR) = PcEndWEv then 1 else 0) ∧ st.waitCnt = c th.cardWriter := by
    intro q hq1 hq2
    obtain ⟨c, h0, hs, hx⟩ := h_wait_count
    refine ⟨c, h0, ?_, hx⟩
    intro WR
    rw [hs WR]
    by_cases h : w = WR
    · subst h; simp [hq1, hq2, hp1, hp2]
    · simp [h]
  repeat' (first | apply And.intro | intro _ | split_ifs)
  all_goals exact key _ (by simp [hne]) (by simp [hne])

@[veil]
theorem StrIns_wait_count (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@wait_count ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [wait_count] (assumptions := [])
  have hne := wait_pc_ne (pcT := pcT)
  intro hpc
  have hp1 : st.pcOf w ≠ PcWaitEv := by simp [hpc, hne]
  have hp2 : st.pcOf w ≠ PcEndWEv := by simp [hpc, hne]
  have key : ∀ q : pcT, q ≠ PcWaitEv → q ≠ PcEndWEv → ∃ c : ℤ → ℤ, c 0 = 0 ∧ (∀ WR, c (th.writerIdx WR + 1) = c (th.writerIdx WR) + if (if w = WR then q else st.pcOf WR) = PcWaitEv ∨ (if w = WR then q else st.pcOf WR) = PcEndWEv then 1 else 0) ∧ st.waitCnt = c th.cardWriter := by
    intro q hq1 hq2
    obtain ⟨c, h0, hs, hx⟩ := h_wait_count
    refine ⟨c, h0, ?_, hx⟩
    intro WR
    rw [hs WR]
    by_cases h : w = WR
    · subst h; simp [hq1, hq2, hp1, hp2]
    · simp [h]
  repeat' (first | apply And.intro | intro _ | split_ifs)
  all_goals exact key _ (by simp [hne]) (by simp [hne])

@[veil]
theorem SetCell_wait_count (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@wait_count ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [wait_count] (assumptions := [])
  have hne := wait_pc_ne (pcT := pcT)
  intro hpc
  have hp1 : st.pcOf w ≠ PcWaitEv := by simp [hpc, hne]
  have hp2 : st.pcOf w ≠ PcEndWEv := by simp [hpc, hne]
  have key : ∀ q : pcT, q ≠ PcWaitEv → q ≠ PcEndWEv → ∃ c : ℤ → ℤ, c 0 = 0 ∧ (∀ WR, c (th.writerIdx WR + 1) = c (th.writerIdx WR) + if (if w = WR then q else st.pcOf WR) = PcWaitEv ∨ (if w = WR then q else st.pcOf WR) = PcEndWEv then 1 else 0) ∧ st.waitCnt = c th.cardWriter := by
    intro q hq1 hq2
    obtain ⟨c, h0, hs, hx⟩ := h_wait_count
    refine ⟨c, h0, ?_, hx⟩
    intro WR
    rw [hs WR]
    by_cases h : w = WR
    · subst h; simp [hq1, hq2, hp1, hp2]
    · simp [h]
  repeat' (first | apply And.intro | intro _ | split_ifs)
  all_goals exact key _ (by simp [hne]) (by simp [hne])

@[veil]
theorem Flush_wait_count (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@wait_count ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [wait_count] (assumptions := [])
  have hne := wait_pc_ne (pcT := pcT)
  intro hpc
  have hp1 : st.pcOf w ≠ PcWaitEv := by simp [hpc, hne]
  have hp2 : st.pcOf w ≠ PcEndWEv := by simp [hpc, hne]
  have key : ∀ q : pcT, q ≠ PcWaitEv → q ≠ PcEndWEv → ∃ c : ℤ → ℤ, c 0 = 0 ∧ (∀ WR, c (th.writerIdx WR + 1) = c (th.writerIdx WR) + if (if w = WR then q else st.pcOf WR) = PcWaitEv ∨ (if w = WR then q else st.pcOf WR) = PcEndWEv then 1 else 0) ∧ st.waitCnt = c th.cardWriter := by
    intro q hq1 hq2
    obtain ⟨c, h0, hs, hx⟩ := h_wait_count
    refine ⟨c, h0, ?_, hx⟩
    intro WR
    rw [hs WR]
    by_cases h : w = WR
    · subst h; simp [hq1, hq2, hp1, hp2]
    · simp [h]
  repeat' (first | apply And.intro | intro _ | split_ifs)
  all_goals exact key _ (by simp [hne]) (by simp [hne])

@[veil]
theorem NestedIns_wait_count (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@wait_count ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [wait_count] (assumptions := [])
  have hne := wait_pc_ne (pcT := pcT)
  intro hpc
  have hp1 : st.pcOf w ≠ PcWaitEv := by simp [hpc, hne]
  have hp2 : st.pcOf w ≠ PcEndWEv := by simp [hpc, hne]
  have key : ∀ q : pcT, q ≠ PcWaitEv → q ≠ PcEndWEv → ∃ c : ℤ → ℤ, c 0 = 0 ∧ (∀ WR, c (th.writerIdx WR + 1) = c (th.writerIdx WR) + if (if w = WR then q else st.pcOf WR) = PcWaitEv ∨ (if w = WR then q else st.pcOf WR) = PcEndWEv then 1 else 0) ∧ st.waitCnt = c th.cardWriter := by
    intro q hq1 hq2
    obtain ⟨c, h0, hs, hx⟩ := h_wait_count
    refine ⟨c, h0, ?_, hx⟩
    intro WR
    rw [hs WR]
    by_cases h : w = WR
    · subst h; simp [hq1, hq2, hp1, hp2]
    · simp [h]
  repeat' (first | apply And.intro | intro _ | split_ifs)
  all_goals exact key _ (by simp [hne]) (by simp [hne])

@[veil]
theorem EndWEv_wait_count (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@wait_count ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [wait_count] (assumptions := [writer_idx_range, writer_idx_injective])
  have hne := wait_pc_ne (pcT := pcT)
  intro hpc
  refine wait_count_step_fn _ _ _ _ _ _ (-1) w (by omega) h_writer_idx_range h_writer_idx_injective ?_ ?_ h_wait_count
  · intro v hv
    have : ¬ w = v := fun h => hv h.symm
    simp [this]
  · simp [hpc, hne]

@[veil]
theorem Rtrn_wait_count (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@wait_count ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress.proof_inst.intSeq_inhabited) (@_root_.OpenAddress.proof_inst.fingerprints) pcT pcT_dec_eq
          pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub) := by
  unveil_named [wait_count, stack_iff_proc] (assumptions := [])
  have hne := wait_pc_ne (pcT := pcT)
  intro hpc
  have hp1 : st.pcOf w ≠ PcWaitEv := by simp [hpc, hne]
  have hp2 : st.pcOf w ≠ PcEndWEv := by simp [hpc, hne]
  have key : ∀ q : pcT, q ≠ PcWaitEv → q ≠ PcEndWEv → ∃ c : ℤ → ℤ, c 0 = 0 ∧ (∀ WR, c (th.writerIdx WR + 1) = c (th.writerIdx WR) + if (if w = WR then q else st.pcOf WR) = PcWaitEv ∨ (if w = WR then q else st.pcOf WR) = PcEndWEv then 1 else 0) ∧ st.waitCnt = c th.cardWriter := by
    intro q hq1 hq2
    obtain ⟨c, h0, hs, hx⟩ := h_wait_count
    refine ⟨c, h0, ?_, hx⟩
    intro WR
    rw [hs WR]
    by_cases h : w = WR
    · subst h; simp [hq1, hq2, hp1, hp2]
    · simp [h]
  split_ifs with hs
  · exact key _ (by simp [hne]) (by simp [hne])
  · exact absurd ((h_stack_iff_proc w).2 (by simp [hpc])) hs

prove_veil_invariant_goals Flush [ext_hist, next_hist, pos_not_ext, pos_not_next] using wp by
  unveil_named [sel_contains, next_hist, ext_hist, pos_hist, history_in_fps, pos_not_ext, pos_not_next, nodup, one_evictor] (assumptions := [fps_positive])
  all_goals
    have hX : ∀ E, E ∈ st.external → st.history E = true :=
      (flush_forall_mem (fun E => st.history E = true) _).1 h_ext_hist
    have hN : ∀ E, E ∈ st.newexternal → st.history E = true :=
      (flush_forall_mem (fun E => st.history E = true) _).1 h_next_hist
    have hPE : ∀ S1, st.tableEmpty S1 = false → 0 < st.tableVal S1 → st.tableVal S1 ∉ st.external :=
      fun S1 a b => (flush_not_mem _ _).1 (h_pos_not_ext S1 a b)
    have hPN : ∀ S1, st.tableEmpty S1 = false → 0 < st.tableVal S1 → st.tableVal S1 ∉ st.newexternal :=
      fun S1 a b => (flush_not_mem _ _).1 (h_pos_not_next S1 a b)
    have hsel : ∀ LO HI X, (X ∈ th.seqSelect st.external LO HI false ↔ X ∈ st.external ∧ LO < X) ∧
        (X ∈ th.seqSelect st.external LO HI true ↔ X ∈ st.external ∧ LO < X ∧ X < HI) := by
      intro LO HI X
      have := h_sel_contains LO HI X
      simp only [flush_mem_iff] at this
      exact this
    have hlo : 0 ≤ (if st.newexternal = [] then 0 else listNth st.newexternal (st.newexternal.length : Int)) := by
      by_cases hne : st.newexternal = []
      · simp only [if_pos hne]; exact le_refl _
      · simp only [if_neg hne]
        have := hN _ (flush_last_mem _ hne)
        have := h_fps_positive _ (h_history_in_fps _ this)
        omega
    have hLmem : ∀ E, E ∈ (if st.newexternal = [] then st.external else
        th.seqSelect st.external (if st.newexternal = [] then 0 else listNth st.newexternal (st.newexternal.length : Int)) 0 false) → E ∈ st.external := by
      intro E hE
      by_cases hne : st.newexternal = []
      · simp only [if_pos hne] at hE; exact hE
      · simp only [if_neg hne] at hE; exact ((hsel _ _ E).1.1 hE).1
    generalize (if st.newexternal = [] then 0 else listNth st.newexternal (st.newexternal.length : Int)) = lo at hlo hLmem ⊢
    generalize (if st.newexternal = [] then st.external else th.seqSelect st.external lo 0 false) = L at hLmem ⊢
  case ext_hist =>
    intro hpc
    split
    · exact h_ext_hist
    · refine (flush_forall_mem (fun E => st.history E = true) _).2 ?_
      intro E hE
      rcases (flush_mem_app _ _ E).1 hE with hE | hE
      · exact hN E hE
      · exact hX E (hLmem E hE)
  case next_hist =>
    intro hpc
    split
    · rename_i hc
      split
      · intro _
        refine (flush_forall_mem (fun E => st.history E = true) _).2 ?_
        intro E hE
        rcases (flush_mem_app _ _ E).1 hE with hE | hE
        · exact hN E hE
        · rcases (flush_mem_app _ _ E).1 hE with hE | hE
          · exact hX E ((hsel _ _ E).2.1 hE).1
          · have : E = st.tableVal (modK (st.ei w) th.tblK) := List.mem_singleton.1 hE
            subst this
            exact h_pos_hist _ hc.1 (by have := hc.2.1; omega)
      · intro _ E x h1 h2
        omega
    · split
      · intro _; exact h_next_hist
      · intro _ E x h1 h2
        omega
  case pos_not_ext =>
    intro hpc
    split
    · rename_i hc
      split
      · intro _ _ S1 hne hp
        by_cases hS : modK (st.ei w) th.tblK = S1
        · rw [if_pos hS] at hp
          have := hc.2.1
          omega
        · rw [if_neg hS] at hp
          simp only [if_neg hS]
          exact h_pos_not_ext S1 hne hp
      · intro _ _ S1 hne hp
        refine (flush_not_mem _ _).2 ?_
        intro hm
        rcases (flush_mem_app _ _ _).1 hm with hm | hm
        · exact hPN S1 hne hp hm
        · exact hPE S1 hne hp (hLmem _ hm)
    · split
      · intro _ _; exact h_pos_not_ext
      · intro _ _ S1 hne hp
        refine (flush_not_mem _ _).2 ?_
        intro hm
        rcases (flush_mem_app _ _ _).1 hm with hm | hm
        · exact hPN S1 hne hp hm
        · exact hPE S1 hne hp (hLmem _ hm)
  case pos_not_next =>
    intro hpc
    have hd := pcT_Enum.distinct
    simp [distinctN, distinctPairs, andN] at hd
    split
    · rename_i hc
      split
      · intro _ _ _ S1 hne hp
        by_cases hS : modK (st.ei w) th.tblK = S1
        · rw [if_pos hS] at hp
          have := hc.2.1
          omega
        · rw [if_neg hS] at hp
          simp only [if_neg hS]
          refine (flush_not_mem _ _).2 ?_
          intro hm
          rcases (flush_mem_app _ _ _).1 hm with hm | hm
          · exact hPN S1 hne hp hm
          · rcases (flush_mem_app _ _ _).1 hm with hm | hm
            · exact hPE S1 hne hp ((hsel _ _ _).2.1 hm).1
            · have h := List.mem_singleton.1 hm
              obtain ⟨WR, hWR, _⟩ := h_nodup S1 (modK (st.ei w) th.tblK) (fun e => hS e.symm) hne hc.1 (Or.inl h)
              have := h_one_evictor w WR (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc)))))
                (by rcases hWR with h | h
                    · exact Or.inr (Or.inr (Or.inl h))
                    · exact Or.inr (Or.inr (Or.inr (Or.inl h))))
              subst this
              rcases hWR with h | h <;> rw [hpc] at h <;> grind
      · intro _ _ _ S1 hne hp x h1 h2
        omega
    · split
      · intro _ _ _; exact h_pos_not_next
      · intro _ _ _ S1 hne hp x h1 h2
        omega

prove_veil_invariant_goals Flush [fl_merged, hist_located, neg_in_ext] using wp by
  unveil_named [fl_merged, sel_contains, pos_not_ext, next_hist, history_in_fps, hist_located, neg_in_ext, one_evictor] (assumptions := [fps_positive, seq_append_last])
  all_goals
    intro hpc
    obtain ⟨n1, n2, n3, n4, n5⟩ := flush_pc_ne (pcT := pcT)
    have sel_f : ∀ LO HI X : Int, (X ∈ th.seqSelect st.external LO HI false ↔ X ∈ st.external ∧ LO < X) ∧ (X ∈ th.seqSelect st.external LO HI true ↔ X ∈ st.external ∧ LO < X ∧ X < HI) := by
      intro LO HI X
      have := h_sel_contains LO HI X
      simpa only [flush_mem_iff] using this
    have nh : ∀ E, E ∈ st.newexternal → st.history E = true := by
      intro E hE
      obtain ⟨x, h1, h2, h3⟩ := (flush_mem_iff _ _).2 hE
      exact h_next_hist E x h1 h2 h3
    have fm : ∀ E, E ∈ st.external → E ≤ (if st.newexternal = [] then 0 else listNth st.newexternal (st.newexternal.length : Int)) → E ∈ st.newexternal := by
      intro E hE hle
      obtain ⟨x, h1, h2, h3⟩ := (flush_mem_iff _ _).2 hE
      exact (flush_mem_iff _ _).1 (h_fl_merged w E hpc x h1 h2 h3 hle)
    have hL : 0 ≤ (if st.newexternal = [] then 0 else listNth st.newexternal (st.newexternal.length : Int)) := by
      by_cases hne : st.newexternal = []
      · simp [hne]
      · rw [if_neg hne]
        have hm := flush_last_mem _ hne
        have := h_fps_positive _ (h_history_in_fps _ (nh _ hm))
        omega
    have pne : ∀ S1, st.tableEmpty S1 = false → 0 < st.tableVal S1 → st.tableVal S1 ∉ st.external := by
      intro S1 h1 h2 hmem
      obtain ⟨x, a1, a2, a3⟩ := (flush_mem_iff _ _).2 hmem
      exact h_pos_not_ext S1 h1 h2 x a1 a2 a3
    have nie : ∀ S1, st.tableEmpty S1 = false → st.tableVal S1 < 0 → (-st.tableVal S1) ∈ st.external ∨ (-st.tableVal S1) ∈ st.newexternal := by
      intro S1 h1 h2
      simpa only [flush_mem_iff] using h_neg_in_ext S1 h1 h2
    have hl : ∀ E, st.history E = true → (∃ S1, st.tableEmpty S1 = false ∧ (st.tableVal S1 = E ∨ st.tableVal S1 = -E)) ∨ E ∈ st.external ∨ ∃ WR, (st.pcOf WR = PcNestedIns ∨ st.pcOf WR = PcSet) ∧ st.loEmpty WR = false ∧ st.lo WR = E := by
      intro E hE
      simpa only [flush_mem_iff] using h_hist_located E hE
    have key : ∀ E, E ∈ st.external → E ∈ Append.append st.newexternal (if st.newexternal = [] then st.external else th.seqSelect st.external (if st.newexternal = [] then 0 else listNth st.newexternal (st.newexternal.length : Int)) 0 false) := by
      intro E hE
      rw [flush_mem_app]
      by_cases hne : st.newexternal = []
      · right; rw [if_pos hne]; exact hE
      · by_cases hle : E ≤ listNth st.newexternal (st.newexternal.length : Int)
        · left; exact fm E hE (by rw [if_neg hne]; exact hle)
        · right; rw [if_neg hne]
          exact ((sel_f _ _ E).1).mpr ⟨hE, by rw [if_neg hne]; omega⟩
  case fl_merged =>
    by_cases hB : st.ei w ≤ th.tblK + th.capL
    · by_cases hA : st.tableEmpty (modK (st.ei w) th.tblK) = false ∧ (if st.newexternal = [] then 0 else listNth st.newexternal (st.newexternal.length : Int)) < st.tableVal (modK (st.ei w) th.tblK) ∧ ((st.ei w ≤ th.tblK ∧ wrappedAt th.tblK th.minFp th.maxFp (st.tableVal (modK (st.ei w) th.tblK)) (st.ei w) = false) ∨ (th.tblK < st.ei w ∧ wrappedAt th.tblK th.minFp th.maxFp (st.tableVal (modK (st.ei w) th.tblK)) (st.ei w) = true))
      · rw [if_pos hA, if_pos hB]
        intro WR E hWR x h1 h2 h3 hle
        have hEm : E ∈ st.external := (flush_mem_iff _ _).1 ⟨x, h1, h2, h3⟩
        rw [flush_last h_seq_append_last] at hle
        apply (flush_mem_iff _ _).2
        rw [flush_mem_app, flush_mem_app]
        by_cases hE : E ≤ (if st.newexternal = [] then 0 else listNth st.newexternal (st.newexternal.length : Int))
        · left; exact fm E hEm hE
        · by_cases hEv : E = st.tableVal (modK (st.ei w) th.tblK)
          · exfalso
            exact pne _ hA.1 (by omega) (by rw [← hEv]; exact hEm)
          · right; left
            exact ((sel_f _ _ E).2).mpr ⟨hEm, by omega, by omega⟩
      · rw [if_neg hA, if_pos hB]
        intro WR E hWR x h1 h2 h3 hle
        have hpcWR : st.pcOf WR = PcFlush := by
          by_cases h : w = WR
          · subst h
            exact hpc
          · exact hWR h
        exact h_fl_merged WR E hpcWR x h1 h2 h3 hle
    · simp only [if_neg hB, ite_self]
      intro WR E hWR
      exfalso
      by_cases hw : w = WR
      · rw [if_pos hw] at hWR
        exact n3 hWR
      · rw [if_neg hw] at hWR
        exact hw (h_one_evictor WR w (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hWR))))) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc)))))).symm
  case hist_located =>
    by_cases hB : st.ei w ≤ th.tblK + th.capL
    · by_cases hA : st.tableEmpty (modK (st.ei w) th.tblK) = false ∧ (if st.newexternal = [] then 0 else listNth st.newexternal (st.newexternal.length : Int)) < st.tableVal (modK (st.ei w) th.tblK) ∧ ((st.ei w ≤ th.tblK ∧ wrappedAt th.tblK th.minFp th.maxFp (st.tableVal (modK (st.ei w) th.tblK)) (st.ei w) = false) ∨ (th.tblK < st.ei w ∧ wrappedAt th.tblK th.minFp th.maxFp (st.tableVal (modK (st.ei w) th.tblK)) (st.ei w) = true))
      · rw [if_pos hA, if_pos hB]
        intro _ E hE
        rcases hl E hE with ⟨S1, hS1e, hS1v⟩ | hext | ⟨WR, hWR, hle, hlo⟩
        · left
          refine ⟨S1, hS1e, ?_⟩
          by_cases hp : modK (st.ei w) th.tblK = S1
          · rw [if_pos hp]
            rw [← hp] at hS1v
            omega
          · rw [if_neg hp]; exact hS1v
        · right; left; exact (flush_mem_iff _ _).2 hext
        · right; right
          refine ⟨WR, ?_⟩
          by_cases hw : w = WR
          · subst hw
            exfalso
            rcases hWR with h | h
            · exact n1 (hpc.symm.trans h)
            · exact n2 (hpc.symm.trans h)
          · simp only [if_neg hw]; exact ⟨hWR, hle, hlo⟩
      · rw [if_neg hA, if_pos hB]
        intro _ E hE
        rcases hl E hE with ⟨S1, hS1e, hS1v⟩ | hext | ⟨WR, hWR, hle, hlo⟩
        · left; exact ⟨S1, hS1e, hS1v⟩
        · right; left; exact (flush_mem_iff _ _).2 hext
        · right; right
          refine ⟨WR, ?_⟩
          by_cases hw : w = WR
          · subst hw
            exfalso
            rcases hWR with h | h
            · exact n1 (hpc.symm.trans h)
            · exact n2 (hpc.symm.trans h)
          · simp only [if_neg hw]; exact ⟨hWR, hle, hlo⟩
    · simp only [if_neg hB, ite_self]
      intro _ E hE
      rcases hl E hE with ⟨S1, hS1e, hS1v⟩ | hext | ⟨WR, hWR, hle, hlo⟩
      · left; exact ⟨S1, hS1e, hS1v⟩
      · right; left; exact (flush_mem_iff _ _).2 (key E hext)
      · right; right
        refine ⟨WR, ?_⟩
        by_cases hw : w = WR
        · subst hw
          exfalso
          rcases hWR with h | h
          · exact n1 (hpc.symm.trans h)
          · exact n2 (hpc.symm.trans h)
        · simp only [if_neg hw]; exact ⟨hWR, hle, hlo⟩
  case neg_in_ext =>
    by_cases hB : st.ei w ≤ th.tblK + th.capL
    · by_cases hA : st.tableEmpty (modK (st.ei w) th.tblK) = false ∧ (if st.newexternal = [] then 0 else listNth st.newexternal (st.newexternal.length : Int)) < st.tableVal (modK (st.ei w) th.tblK) ∧ ((st.ei w ≤ th.tblK ∧ wrappedAt th.tblK th.minFp th.maxFp (st.tableVal (modK (st.ei w) th.tblK)) (st.ei w) = false) ∨ (th.tblK < st.ei w ∧ wrappedAt th.tblK th.minFp th.maxFp (st.tableVal (modK (st.ei w) th.tblK)) (st.ei w) = true))
      · rw [if_pos hA, if_pos hB]
        intro _ _ S1 hS1e hneg
        by_cases hp : modK (st.ei w) th.tblK = S1
        · rw [if_pos hp] at hneg ⊢
          right
          rw [neg_neg]
          apply (flush_mem_iff _ _).2
          rw [flush_mem_app, flush_mem_app]
          right; right
          exact List.mem_singleton_self _
        · rw [if_neg hp] at hneg ⊢
          rcases nie S1 hS1e hneg with h | h
          · left; exact (flush_mem_iff _ _).2 h
          · right
            apply (flush_mem_iff _ _).2
            rw [flush_mem_app, flush_mem_app]
            left; exact h
      · rw [if_neg hA, if_pos hB]
        intro _ _ S1 h1 h2
        exact h_neg_in_ext S1 h1 h2
    · simp only [if_neg hB, ite_self]
      intro _ _ S1 h1 h2
      rcases nie S1 h1 h2 with h | h
      · left; exact (flush_mem_iff _ _).2 (key _ h)
      · left
        apply (flush_mem_iff _ _).2
        rw [flush_mem_app]
        left; exact h
end InVeilProofs

#shrink_vc_premises "results/ablation/abstraction/proofs/openaddressing-direct/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end OpenAddress
