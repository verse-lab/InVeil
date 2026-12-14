import results.ablation.«premise-selection».proofs.«openaddressing-premises-off».Original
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

veil module OpenAddress_v4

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

-- Arithmetic helpers of the prelude as theory symbols with linear laws (`abstract_type`):
-- `probe x i = idxOf tblK minFp maxFp x i`, `hm x = probe x 0`, `md a = modK a tblK`,
-- `wrp x p = wrappedAt tblK minFp maxFp x p`, `ab = absI`, `mn = minI`, and
-- `monoHomes` says the hash spread `(tblK - 1) / (maxFp - minFp)` is at most 1.
immutable function hm : Int → Int
immutable function probe : Int → Int → Int
immutable function md : Int → Int
immutable relation wrp : Int → Int → Bool
immutable function ab : Int → Int
immutable function mn : Int → Int → Int
immutable individual monoHomes : Bool

-- Only positions 1..tblK belong to the TLA+ table domain.
function tableVal : Int → Int
relation tableEmpty : Int → Bool

individual external : intSeq
individual newexternal : intSeq
individual evict : Bool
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

-- Laws of the arithmetic helpers, proved from their prelude definitions.
assumption [md_range] ∀ a, 1 ≤ md a ∧ md a ≤ tblK
assumption [md_id] ∀ a, 1 ≤ a → a ≤ tblK → md a = a
assumption [md_hi] ∀ a, tblK < a → a ≤ tblK + tblK → md a = a - tblK
assumption [md_lo] ∀ a, 0 - tblK < a → a ≤ 0 → md a = a + tblK
assumption [hm_range] ∀ x, 1 ≤ hm x ∧ hm x ≤ tblK
assumption [probe_hm] ∀ x i, probe x i = md (hm x + i)
assumption [wrp_def] ∀ x p, wrp x p ↔ md p < hm x
assumption [ab_neg] ∀ a, a < 0 → ab a = 0 - a
assumption [ab_nonneg] ∀ a, 0 ≤ a → ab a = a
assumption [mn_lt] ∀ a b, a < b → mn a b = a
assumption [mn_ge] ∀ a b, ¬ a < b → mn a b = b
-- Spread at most 1: homes are monotone in the fingerprint; otherwise they are injective.
assumption [homes_mono] monoHomes = true → ∀ x y, inFps x → inFps y → x ≤ y → hm x ≤ hm y
assumption [homes_inj] monoHomes = false → ∀ x y, inFps x → inFps y → hm x = hm y → x = y

-- Consequences of the rank and select laws (by induction on the position).
assumption [rank_bounds] ∀ s lo hi bounded (i : Int), 0 ≤ i → i ≤ TSeq.len s →
  0 ≤ seqRank s lo hi bounded i ∧ seqRank s lo hi bounded i ≤ i
assumption [rank_mono] ∀ s lo hi bounded (i j : Int), 0 ≤ i → i ≤ j → j ≤ TSeq.len s →
  seqRank s lo hi bounded i ≤ seqRank s lo hi bounded j
assumption [select_source] ∀ s lo hi bounded (j : Int), 1 ≤ j →
  j ≤ TSeq.len (seqSelect s lo hi bounded) →
  ∃ i : Int, 1 ≤ i ∧ i ≤ TSeq.len s ∧ seqRank s lo hi bounded i = j ∧
    TSeq.nth (seqSelect s lo hi bounded) j = TSeq.nth s i ∧
    lo < TSeq.nth s i ∧ (bounded = false ∨ TSeq.nth s i < hi)

-- Displacement of fingerprint `x` at table position `p` (both in `1..tblK`).
theory ghost function dsp (x p : Int) : Int :=
  if hm x ≤ p then p - hm x else p - hm x + tblK
attribute [local nextSimp, local smtSimp] dsp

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
    ¬ tableEmpty (probe (ab f) l) ∧
    tableVal (probe (ab f) l) = f

-- `contains(f, table, external, L)` of `OpenAddressingDefs.tla`.
ghost relation containsFp (f : Int) :=
  (∃ i : Int, 0 ≤ i ∧ i ≤ capL ∧ isMatchAt f (probe f i)) ∨
  seqContains external f ∨
  ((∃ w, ¬ loEmpty w ∧ lo w = f) ∧ f ≠ 0 ∧ evict)

after_init {
  tableVal S := (0 : Int)
  tableEmpty S := true
  external := TSeq.empty
  newexternal := TSeq.empty
  evict := false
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
  let pos := probe ((fpOf w)) (idxOfW w)
  -- `index < L`
  let below := if idxEmpty w then anyBelow else (if idxOfW w < capL then true else false)
  -- `table[idx(fp, index)]`
  let cellVal := if idxEmpty w then anyCellVal else tableVal pos
  let cellEmpty := if idxEmpty w then anyCellEmpty else tableEmpty pos
  -- `minimum(expected, index)`
  let minVal := if expectedEmpty w ∨ idxEmpty w then anyMinVal else mn (expectedOf w) (idxOfW w)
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
  let pos := probe ((fpOf w)) (idxOfW w)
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
  let pos := probe ((fpOf w)) (idxOfW w)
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
  let pos := if idxEmpty w then anyPos else probe ((fpOf w)) (idxOfW w)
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
  require ∀ v, v ≠ w → (pcOf v = PcWaitEv ∨ pcOf v = PcEndWEv)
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
  let src := md (ei w + 1)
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
  let src := md (ej w)
  let dst := md (ej w + 1)
  let cur := md (ei w + 1)
  let wr1 := wrp (lo w) cur
  let srcVal := tableVal src
  let wr2 := wrp srcVal src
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
  let dst := md (ej w + 1)
  tableVal dst := lo w
  tableEmpty dst := loEmpty w
  ej w := (ei w + 1 : Int)
  ei w := (ei w + 1 : Int)
  pcOf w := PcStrIns
}

action Flush (w : writer) {
  require pcOf w = PcFlush
  let pos := md (ei w)
  let v := tableVal pos
  let wr := wrp v (ei w)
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
        ab (tableVal s) ≠ ab (tableVal t)

-- `Sorted == isSorted(external) /\ isSorted(newexternal)`; the `e # empty`
-- filter of `isSorted` is vacuous here because neither sequence can hold
-- `empty`.
safety [Sorted]
  (∀ i : Int, 1 ≤ i → i < TSeq.len external → TSeq.nth external i < TSeq.nth external (i + 1)) ∧
  (∀ i : Int, 1 ≤ i → i < TSeq.len newexternal → TSeq.nth newexternal i < TSeq.nth newexternal (i + 1))

-- The call stack holds exactly one frame inside `Evict` (proved in coupling `WaitCount`).
invariant [stack_full_inside_evict] ∀ W, stackFull W ↔
  (pcOf W = PcStrIns ∨ pcOf W = PcNestedIns ∨ pcOf W = PcSet ∨ pcOf W = PcFlush ∨ pcOf W = PcRtrn)

-- lemma module FlushEnd
section
theorem flushEnd_nth_getElem (l : List Int) (n : Nat) (hn : n < l.length) :
    TLA.listNth l ((n : Int) + 1) = l[n] := by
  rw [TLA.listNth_of_pos l (by omega)]
  have : ((n : Int) + 1 - 1).toNat = n := by omega
  rw [this]
  simp [List.getD_eq_getElem?_getD, hn]

theorem flushEnd_mem_iff_nth (l : List Int) (x : Int) :
    x ∈ l ↔ ∃ i : Int, 1 ≤ i ∧ i ≤ (l.length : Int) ∧ TLA.listNth l i = x := by
  constructor
  · intro h
    obtain ⟨n, hn, hx⟩ := List.getElem_of_mem h
    exact ⟨(n : Int) + 1, by omega, by omega, by rw [flushEnd_nth_getElem l n hn, hx]⟩
  · rintro ⟨i, h1, h2, h3⟩
    have hlt : (i - 1).toNat < l.length := by omega
    have hi : i = (((i - 1).toNat : Nat) : Int) + 1 := by omega
    rw [hi, flushEnd_nth_getElem l _ hlt] at h3
    rw [← h3]
    exact List.getElem_mem hlt

theorem flushEnd_sorted_iff (l : List Int) :
    (∀ I J : Int, 1 ≤ I → I < J → J ≤ (l.length : Int) → TLA.listNth l I < TLA.listNth l J) ↔
      l.Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hij
    have := h ((i : Int) + 1) ((j : Int) + 1) (by omega) (by omega) (by omega)
    rwa [flushEnd_nth_getElem l i hi, flushEnd_nth_getElem l j hj] at this
  · intro h I J h1 h2 h3
    have hI : I = (((I - 1).toNat : Nat) : Int) + 1 := by omega
    have hJ : J = (((J - 1).toNat : Nat) : Int) + 1 := by omega
    have hi : (I - 1).toNat < l.length := by omega
    have hj : (J - 1).toNat < l.length := by omega
    rw [hI, hJ, flushEnd_nth_getElem l _ hi, flushEnd_nth_getElem l _ hj]
    exact h _ _ hi hj (by omega)

theorem flushEnd_le_largest (l : List Int) (hs : l.Pairwise (· < ·)) (a : Int) (ha : a ∈ l) :
    a ≤ (if l = [] then 0 else TLA.listNth l (l.length : Int)) := by
  have hne : l ≠ [] := by
    intro h; rw [h] at ha; simp at ha
  rw [if_neg hne]
  have hlen : 0 < l.length := List.length_pos_of_ne_nil hne
  have hl : (l.length : Int) = (((l.length - 1 : Nat) : Int)) + 1 := by omega
  rw [hl, flushEnd_nth_getElem l _ (by omega)]
  obtain ⟨k, hk, hak⟩ := List.getElem_of_mem ha
  rw [← hak]
  by_cases hkk : k = l.length - 1
  · subst hkk; exact le_refl _
  · have := (List.pairwise_iff_getElem.1 hs) k (l.length - 1) hk (by omega) (by omega)
    exact le_of_lt this
end

-- lemma module FlushSeq
section
theorem fs_nth_append_left (l1 l2 : List Int) (i : Int) (h1 : 1 ≤ i) (h2 : i ≤ (l1.length : Int)) :
    TLA.listNth (l1 ++ l2) i = TLA.listNth l1 i := by
  have h : (i - 1).toNat < l1.length := by omega
  rw [TLA.listNth_of_pos _ h1, TLA.listNth_of_pos _ h1, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem fs_nth_append_right (l1 l2 : List Int) (i : Int) (h1 : (l1.length : Int) < i) :
    TLA.listNth (l1 ++ l2) i = TLA.listNth l2 (i - (l1.length : Int)) := by
  have hge : l1.length ≤ (i - 1).toNat := by omega
  have e : (i - 1).toNat - l1.length = (i - (l1.length : Int) - 1).toNat := by omega
  rw [TLA.listNth_of_pos _ (by omega), TLA.listNth_of_pos _ (by omega), List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_append_right hge, e]

theorem fs_nth_singleton (y : Int) : TLA.listNth [y] 1 = y := by
  rw [TLA.listNth_of_pos _ (by omega)]
  simp

theorem fs_nth_append_last (l : List Int) (y : Int) : TLA.listNth (l ++ [y]) ((l.length : Int) + 1) = y := by
  rw [fs_nth_append_right l [y] _ (by omega)]
  rw [show (l.length : Int) + 1 - (l.length : Int) = 1 by omega]
  exact fs_nth_singleton y

theorem fs_mem_append (l1 l2 : List Int) (x : Int) :
    (∃ j : Int, 1 ≤ j ∧ j ≤ (l1.length : Int) + (l2.length : Int) ∧ TLA.listNth (l1 ++ l2) j = x) ↔
      ((∃ j : Int, 1 ≤ j ∧ j ≤ (l1.length : Int) ∧ TLA.listNth l1 j = x) ∨
       (∃ j : Int, 1 ≤ j ∧ j ≤ (l2.length : Int) ∧ TLA.listNth l2 j = x)) := by
  constructor
  · rintro ⟨j, h1, h2, h3⟩
    by_cases hj : j ≤ (l1.length : Int)
    · left
      exact ⟨j, h1, hj, by rw [← fs_nth_append_left l1 l2 j h1 hj]; exact h3⟩
    · right
      refine ⟨j - (l1.length : Int), by omega, by omega, ?_⟩
      rw [← fs_nth_append_right l1 l2 j (by omega)]
      exact h3
  · rintro (⟨j, h1, h2, h3⟩ | ⟨j, h1, h2, h3⟩)
    · exact ⟨j, h1, by omega, by rw [fs_nth_append_left l1 l2 j h1 h2]; exact h3⟩
    · refine ⟨j + (l1.length : Int), by omega, by omega, ?_⟩
      rw [fs_nth_append_right l1 l2 _ (by omega)]
      rw [show j + (l1.length : Int) - (l1.length : Int) = j by omega]
      exact h3

theorem fs_mem_append_single (l : List Int) (y x : Int) :
    (∃ j : Int, 1 ≤ j ∧ j ≤ (l.length : Int) + 1 ∧ TLA.listNth (l ++ [y]) j = x) ↔
      ((∃ j : Int, 1 ≤ j ∧ j ≤ (l.length : Int) ∧ TLA.listNth l j = x) ∨ x = y) := by
  have h := fs_mem_append l [y] x
  simp only [List.length_singleton, Nat.cast_one] at h
  rw [h]
  constructor
  · rintro (h1 | ⟨j, h1, h2, h3⟩)
    · exact Or.inl h1
    · right
      rw [show j = 1 by omega, fs_nth_singleton] at h3
      exact h3.symm
  · rintro (h1 | h1)
    · exact Or.inl h1
    · exact Or.inr ⟨1, le_refl _, le_refl _, by rw [fs_nth_singleton]; exact h1.symm⟩

theorem fs_sorted_append (l1 l2 : List Int)
    (s1 : ∀ I J : Int, 1 ≤ I → I < J → J ≤ (l1.length : Int) → TLA.listNth l1 I < TLA.listNth l1 J)
    (s2 : ∀ I J : Int, 1 ≤ I → I < J → J ≤ (l2.length : Int) → TLA.listNth l2 I < TLA.listNth l2 J)
    (cross : ∀ I J : Int, 1 ≤ I → I ≤ (l1.length : Int) → 1 ≤ J → J ≤ (l2.length : Int) →
      TLA.listNth l1 I < TLA.listNth l2 J) :
    ∀ I J : Int, 1 ≤ I → I < J → J ≤ (l1.length : Int) + (l2.length : Int) →
      TLA.listNth (l1 ++ l2) I < TLA.listNth (l1 ++ l2) J := by
  intro I J h1 h2 h3
  by_cases hJ : J ≤ (l1.length : Int)
  · rw [fs_nth_append_left l1 l2 I h1 (by omega), fs_nth_append_left l1 l2 J (by omega) hJ]
    exact s1 I J h1 h2 hJ
  · by_cases hI : I ≤ (l1.length : Int)
    · rw [fs_nth_append_left l1 l2 I h1 hI, fs_nth_append_right l1 l2 J (by omega)]
      exact cross I _ h1 hI (by omega) (by omega)
    · rw [fs_nth_append_right l1 l2 I (by omega), fs_nth_append_right l1 l2 J (by omega)]
      exact s2 _ _ (by omega) (by omega) (by omega)

theorem fs_sorted_append_single (l : List Int) (y : Int)
    (s : ∀ I J : Int, 1 ≤ I → I < J → J ≤ (l.length : Int) → TLA.listNth l I < TLA.listNth l J)
    (hlt : ∀ I : Int, 1 ≤ I → I ≤ (l.length : Int) → TLA.listNth l I < y) :
    ∀ I J : Int, 1 ≤ I → I < J → J ≤ (l.length : Int) + 1 →
      TLA.listNth (l ++ [y]) I < TLA.listNth (l ++ [y]) J := by
  have h := fs_sorted_append l [y] s
    (by intro I J h1 h2 h3; simp only [List.length_singleton, Nat.cast_one] at h3; omega)
    (by
      intro I J h1 h2 h3 h4
      simp only [List.length_singleton, Nat.cast_one] at h4
      rw [show J = 1 by omega, fs_nth_singleton]
      exact hlt I h1 h2)
  simp only [List.length_singleton, Nat.cast_one] at h
  exact h

theorem fs_le_last (l : List Int)
    (s : ∀ I J : Int, 1 ≤ I → I < J → J ≤ (l.length : Int) → TLA.listNth l I < TLA.listNth l J) :
    ∀ I : Int, 1 ≤ I → I ≤ (l.length : Int) →
      TLA.listNth l I ≤ (if l = [] then 0 else TLA.listNth l (l.length : Int)) := by
  intro I h1 h2
  have hne : l ≠ [] := by
    intro h
    subst h
    simp at h2
    omega
  rw [if_neg hne]
  by_cases hI : I = (l.length : Int)
  · rw [hI]
  · exact le_of_lt (s I _ h1 (by omega) (le_refl _))

theorem fs_sel_core_mem (s t : List Int) (r : Int → Int) (P : Int → Prop) [DecidablePred P]
    (hstep : ∀ i : Int, 1 ≤ i → i ≤ (s.length : Int) → r i = r (i - 1) + if P (TLA.listNth s i) then 1 else 0)
    (hlen : (t.length : Int) = r (s.length : Int))
    (hent : ∀ i : Int, 1 ≤ i → i ≤ (s.length : Int) → P (TLA.listNth s i) → TLA.listNth t (r i) = TLA.listNth s i)
    (hbnd : ∀ i : Int, 0 ≤ i → i ≤ (s.length : Int) → 0 ≤ r i ∧ r i ≤ i)
    (hmono : ∀ i j : Int, 0 ≤ i → i ≤ j → j ≤ (s.length : Int) → r i ≤ r j)
    (hsrc : ∀ j : Int, 1 ≤ j → j ≤ (t.length : Int) → ∃ i : Int, 1 ≤ i ∧ i ≤ (s.length : Int) ∧ r i = j ∧
      TLA.listNth t j = TLA.listNth s i ∧ P (TLA.listNth s i))
    (x : Int) :
    (∃ j : Int, 1 ≤ j ∧ j ≤ (t.length : Int) ∧ TLA.listNth t j = x) ↔
      ((∃ i : Int, 1 ≤ i ∧ i ≤ (s.length : Int) ∧ TLA.listNth s i = x) ∧ P x) := by
  constructor
  · rintro ⟨j, h1, h2, h3⟩
    obtain ⟨i, i1, i2, -, e, p⟩ := hsrc j h1 h2
    subst h3
    refine ⟨⟨i, i1, i2, e.symm⟩, ?_⟩
    rw [e]
    exact p
  · rintro ⟨⟨i, i1, i2, e⟩, p⟩
    subst e
    have hs := hstep i i1 i2
    rw [if_pos p] at hs
    have hb := hbnd (i - 1) (by omega) (by omega)
    have hm := hmono i (s.length : Int) (by omega) i2 (le_refl _)
    exact ⟨r i, by omega, by omega, hent i i1 i2 p⟩

theorem fs_sel_core_sorted (s t : List Int) (r : Int → Int) (P : Int → Prop)
    (hmono : ∀ i j : Int, 0 ≤ i → i ≤ j → j ≤ (s.length : Int) → r i ≤ r j)
    (hsrc : ∀ j : Int, 1 ≤ j → j ≤ (t.length : Int) → ∃ i : Int, 1 ≤ i ∧ i ≤ (s.length : Int) ∧ r i = j ∧
      TLA.listNth t j = TLA.listNth s i ∧ P (TLA.listNth s i))
    (hs : ∀ I J : Int, 1 ≤ I → I < J → J ≤ (s.length : Int) → TLA.listNth s I < TLA.listNth s J) :
    ∀ I J : Int, 1 ≤ I → I < J → J ≤ (t.length : Int) → TLA.listNth t I < TLA.listNth t J := by
  intro I J h1 h2 h3
  obtain ⟨i1, a1, b1, r1, e1, -⟩ := hsrc I h1 (by omega)
  obtain ⟨i2, a2, b2, r2, e2, -⟩ := hsrc J (by omega) h3
  rw [e1, e2]
  by_cases hc : i1 < i2
  · exact hs i1 i2 a1 hc b2
  · exfalso
    have := hmono i2 i1 (by omega) (by omega) b1
    omega

theorem fs_sel_mem (sel : List Int → Int → Int → Bool → List Int)
    (rank : List Int → Int → Int → Bool → Int → Int)
    (hstep : ∀ (s : List Int) (lo hi : Int),
      (∀ (i : Int), 1 ≤ i → i ≤ (s.length : Int) →
        rank s lo hi false i = rank s lo hi false (i - 1) + if lo < TLA.listNth s i then 1 else 0) ∧
      ∀ (i : Int), 1 ≤ i → i ≤ (s.length : Int) →
        rank s lo hi true i = rank s lo hi true (i - 1) +
          if lo < TLA.listNth s i ∧ TLA.listNth s i < hi then 1 else 0)
    (hlen : ∀ (s : List Int) (lo hi : Int),
      ((sel s lo hi false).length : Int) = rank s lo hi false (s.length : Int) ∧
      ((sel s lo hi true).length : Int) = rank s lo hi true (s.length : Int))
    (hent : ∀ (s : List Int) (lo hi : Int),
      (∀ (i : Int), 1 ≤ i → i ≤ (s.length : Int) → lo < TLA.listNth s i →
        TLA.listNth (sel s lo hi false) (rank s lo hi false i) = TLA.listNth s i) ∧
      ∀ (i : Int), 1 ≤ i → i ≤ (s.length : Int) → lo < TLA.listNth s i → TLA.listNth s i < hi →
        TLA.listNth (sel s lo hi true) (rank s lo hi true i) = TLA.listNth s i)
    (hbnd : ∀ (s : List Int) (lo hi : Int),
      (∀ (i : Int), 0 ≤ i → i ≤ (s.length : Int) → 0 ≤ rank s lo hi false i ∧ rank s lo hi false i ≤ i) ∧
      ∀ (i : Int), 0 ≤ i → i ≤ (s.length : Int) → 0 ≤ rank s lo hi true i ∧ rank s lo hi true i ≤ i)
    (hmono : ∀ (s : List Int) (lo hi : Int),
      (∀ (i j : Int), 0 ≤ i → i ≤ j → j ≤ (s.length : Int) → rank s lo hi false i ≤ rank s lo hi false j) ∧
      ∀ (i j : Int), 0 ≤ i → i ≤ j → j ≤ (s.length : Int) → rank s lo hi true i ≤ rank s lo hi true j)
    (hsrc : ∀ (s : List Int) (lo hi : Int),
      (∀ (j : Int), 1 ≤ j → j ≤ ((sel s lo hi false).length : Int) →
        ∃ i, 1 ≤ i ∧ i ≤ (s.length : Int) ∧ rank s lo hi false i = j ∧
          TLA.listNth (sel s lo hi false) j = TLA.listNth s i ∧ lo < TLA.listNth s i) ∧
      ∀ (j : Int), 1 ≤ j → j ≤ ((sel s lo hi true).length : Int) →
        ∃ i, 1 ≤ i ∧ i ≤ (s.length : Int) ∧ rank s lo hi true i = j ∧
          TLA.listNth (sel s lo hi true) j = TLA.listNth s i ∧ lo < TLA.listNth s i ∧ TLA.listNth s i < hi)
    (s : List Int) (lo hi : Int) (b : Bool) (x : Int) :
    (∃ j : Int, 1 ≤ j ∧ j ≤ ((sel s lo hi b).length : Int) ∧ TLA.listNth (sel s lo hi b) j = x) ↔
      ((∃ i : Int, 1 ≤ i ∧ i ≤ (s.length : Int) ∧ TLA.listNth s i = x) ∧ lo < x ∧ (b = false ∨ x < hi)) := by
  cases b
  · have h := fs_sel_core_mem s (sel s lo hi false) (rank s lo hi false) (fun y => lo < y)
      (hstep s lo hi).1 (hlen s lo hi).1 (hent s lo hi).1 (hbnd s lo hi).1 (hmono s lo hi).1
      (hsrc s lo hi).1 x
    rw [h]
    simp
  · have h := fs_sel_core_mem s (sel s lo hi true) (rank s lo hi true) (fun y => lo < y ∧ y < hi)
      (hstep s lo hi).2 (hlen s lo hi).2 (fun i a b c => (hent s lo hi).2 i a b c.1 c.2)
      (hbnd s lo hi).2 (hmono s lo hi).2 (hsrc s lo hi).2 x
    rw [h]
    simp

theorem fs_sel_sorted (sel : List Int → Int → Int → Bool → List Int)
    (rank : List Int → Int → Int → Bool → Int → Int)
    (hmono : ∀ (s : List Int) (lo hi : Int),
      (∀ (i j : Int), 0 ≤ i → i ≤ j → j ≤ (s.length : Int) → rank s lo hi false i ≤ rank s lo hi false j) ∧
      ∀ (i j : Int), 0 ≤ i → i ≤ j → j ≤ (s.length : Int) → rank s lo hi true i ≤ rank s lo hi true j)
    (hsrc : ∀ (s : List Int) (lo hi : Int),
      (∀ (j : Int), 1 ≤ j → j ≤ ((sel s lo hi false).length : Int) →
        ∃ i, 1 ≤ i ∧ i ≤ (s.length : Int) ∧ rank s lo hi false i = j ∧
          TLA.listNth (sel s lo hi false) j = TLA.listNth s i ∧ lo < TLA.listNth s i) ∧
      ∀ (j : Int), 1 ≤ j → j ≤ ((sel s lo hi true).length : Int) →
        ∃ i, 1 ≤ i ∧ i ≤ (s.length : Int) ∧ rank s lo hi true i = j ∧
          TLA.listNth (sel s lo hi true) j = TLA.listNth s i ∧ lo < TLA.listNth s i ∧ TLA.listNth s i < hi)
    (s : List Int) (lo hi : Int) (b : Bool)
    (hs : ∀ I J : Int, 1 ≤ I → I < J → J ≤ (s.length : Int) → TLA.listNth s I < TLA.listNth s J) :
    ∀ I J : Int, 1 ≤ I → I < J → J ≤ ((sel s lo hi b).length : Int) →
      TLA.listNth (sel s lo hi b) I < TLA.listNth (sel s lo hi b) J := by
  cases b
  · exact fs_sel_core_sorted s (sel s lo hi false) (rank s lo hi false) (fun y => lo < y)
      (hmono s lo hi).1 (hsrc s lo hi).1 hs
  · exact fs_sel_core_sorted s (sel s lo hi true) (rank s lo hi true) (fun y => lo < y ∧ y < hi)
      (hmono s lo hi).2 (hsrc s lo hi).2 hs
end

-- lemma module cas_pc_ne
section
theorem cas_pc_ne {pcT : Type} [pcT_Enum : @pcT_EnumClass pcT] :
    (PcCas : pcT) ≠ PcFlush ∧ (PcCas : pcT) ≠ PcNestedIns ∧ (PcCas : pcT) ≠ PcSet ∧
    (PcCas : pcT) ≠ PcPick ∧ (PcCas : pcT) ≠ PcDone ∧
    (PcCas : pcT) ≠ PcWaitEv ∧ (PcCas : pcT) ≠ PcEndWEv ∧ (PcCas : pcT) ≠ PcPut := by
  have hd := pcT_Enum.distinct
  simp [distinctN, distinctPairs, andN] at hd
  grind
end

-- lemma module FlushEnd2
section
theorem fe_sel_mem (sel : List Int → Int → Int → Bool → List Int)
    (rank : List Int → Int → Int → Bool → Int → Int)
    (hstep : ∀ (s : List Int) (lo hi : Int),
      (∀ (i : Int), 1 ≤ i → i ≤ (s.length : Int) →
        rank s lo hi false i = rank s lo hi false (i - 1) + if lo < TLA.listNth s i then 1 else 0) ∧
      ∀ (i : Int), 1 ≤ i → i ≤ (s.length : Int) →
        rank s lo hi true i = rank s lo hi true (i - 1) +
          if lo < TLA.listNth s i ∧ TLA.listNth s i < hi then 1 else 0)
    (hlen : ∀ (s : List Int) (lo hi : Int),
      ((sel s lo hi false).length : Int) = rank s lo hi false (s.length : Int) ∧
      ((sel s lo hi true).length : Int) = rank s lo hi true (s.length : Int))
    (hent : ∀ (s : List Int) (lo hi : Int),
      (∀ (i : Int), 1 ≤ i → i ≤ (s.length : Int) → lo < TLA.listNth s i →
        TLA.listNth (sel s lo hi false) (rank s lo hi false i) = TLA.listNth s i) ∧
      ∀ (i : Int), 1 ≤ i → i ≤ (s.length : Int) → lo < TLA.listNth s i → TLA.listNth s i < hi →
        TLA.listNth (sel s lo hi true) (rank s lo hi true i) = TLA.listNth s i)
    (hbnd : ∀ (s : List Int) (lo hi : Int),
      (∀ (i : Int), 0 ≤ i → i ≤ (s.length : Int) → 0 ≤ rank s lo hi false i ∧ rank s lo hi false i ≤ i) ∧
      ∀ (i : Int), 0 ≤ i → i ≤ (s.length : Int) → 0 ≤ rank s lo hi true i ∧ rank s lo hi true i ≤ i)
    (hmono : ∀ (s : List Int) (lo hi : Int),
      (∀ (i j : Int), 0 ≤ i → i ≤ j → j ≤ (s.length : Int) → rank s lo hi false i ≤ rank s lo hi false j) ∧
      ∀ (i j : Int), 0 ≤ i → i ≤ j → j ≤ (s.length : Int) → rank s lo hi true i ≤ rank s lo hi true j)
    (hsrc : ∀ (s : List Int) (lo hi : Int),
      (∀ (j : Int), 1 ≤ j → j ≤ ((sel s lo hi false).length : Int) →
        ∃ i, 1 ≤ i ∧ i ≤ (s.length : Int) ∧ rank s lo hi false i = j ∧
          TLA.listNth (sel s lo hi false) j = TLA.listNth s i ∧ lo < TLA.listNth s i) ∧
      ∀ (j : Int), 1 ≤ j → j ≤ ((sel s lo hi true).length : Int) →
        ∃ i, 1 ≤ i ∧ i ≤ (s.length : Int) ∧ rank s lo hi true i = j ∧
          TLA.listNth (sel s lo hi true) j = TLA.listNth s i ∧ lo < TLA.listNth s i ∧ TLA.listNth s i < hi)
    (s : List Int) (lo hi : Int) (b : Bool) (x : Int) :
    x ∈ sel s lo hi b ↔ (x ∈ s ∧ lo < x ∧ (b = false ∨ x < hi)) := by
  rw [flushEnd_mem_iff_nth, fs_sel_mem sel rank hstep hlen hent hbnd hmono hsrc s lo hi b x,
    ← flushEnd_mem_iff_nth s x]

theorem fe_sel_sorted (sel : List Int → Int → Int → Bool → List Int)
    (rank : List Int → Int → Int → Bool → Int → Int)
    (hmono : ∀ (s : List Int) (lo hi : Int),
      (∀ (i j : Int), 0 ≤ i → i ≤ j → j ≤ (s.length : Int) → rank s lo hi false i ≤ rank s lo hi false j) ∧
      ∀ (i j : Int), 0 ≤ i → i ≤ j → j ≤ (s.length : Int) → rank s lo hi true i ≤ rank s lo hi true j)
    (hsrc : ∀ (s : List Int) (lo hi : Int),
      (∀ (j : Int), 1 ≤ j → j ≤ ((sel s lo hi false).length : Int) →
        ∃ i, 1 ≤ i ∧ i ≤ (s.length : Int) ∧ rank s lo hi false i = j ∧
          TLA.listNth (sel s lo hi false) j = TLA.listNth s i ∧ lo < TLA.listNth s i) ∧
      ∀ (j : Int), 1 ≤ j → j ≤ ((sel s lo hi true).length : Int) →
        ∃ i, 1 ≤ i ∧ i ≤ (s.length : Int) ∧ rank s lo hi true i = j ∧
          TLA.listNth (sel s lo hi true) j = TLA.listNth s i ∧ lo < TLA.listNth s i ∧ TLA.listNth s i < hi)
    (s : List Int) (lo hi : Int) (b : Bool) (hs : s.Pairwise (· < ·)) :
    (sel s lo hi b).Pairwise (· < ·) :=
  (flushEnd_sorted_iff _).1 (fs_sel_sorted sel rank hmono hsrc s lo hi b ((flushEnd_sorted_iff s).2 hs))

theorem fe_T_mem (sel : List Int → Int → Int → Bool → List Int)
    (hm : ∀ (s : List Int) (lo hi : Int) (b : Bool) (x : Int),
      x ∈ sel s lo hi b ↔ (x ∈ s ∧ lo < x ∧ (b = false ∨ x < hi)))
    (nex ext : List Int) (x : Int) :
    x ∈ (if nex = [] then ext else
        sel ext (if nex = [] then 0 else TLA.listNth nex (nex.length : Int)) 0 false) ↔
      (x ∈ ext ∧ (nex = [] ∨ (if nex = [] then 0 else TLA.listNth nex (nex.length : Int)) < x)) := by
  by_cases hn : nex = []
  · simp [hn]
  · rw [if_neg hn, hm]
    simp [hn]

theorem fe_ext_sub (nex ext T : List Int) (L : Int)
    (hT : ∀ x, x ∈ T ↔ (x ∈ ext ∧ (nex = [] ∨ L < x)))
    (hcov : ∀ x, x ∈ ext → x ≤ L → x ∈ nex) :
    ∀ x, x ∈ ext → x ∈ nex ++ T := by
  intro x hx
  rw [List.mem_append]
  by_cases h : x ≤ L
  · exact Or.inl (hcov x hx h)
  · exact Or.inr ((hT x).2 ⟨hx, Or.inr (by omega)⟩)

theorem fe_ab_neg (ab : Int → Int) (h1 : ∀ a : Int, a < 0 → ab a = -a)
    (h2 : ∀ a : Int, 0 ≤ a → ab a = a) (v : Int) : ab (-v) = ab v := by
  by_cases hv : v < 0
  · rw [h1 v hv, h2 (-v) (by omega)]
  · by_cases hz : v = 0
    · subst hz; simp
    · rw [h2 v (by omega), h1 (-v) (by omega)]
      simp
end

-- lemma module FlushIte
section
theorem fs_ite_intro {c : Prop} [Decidable c] {p q : Prop} (h1 : c → p) (h2 : ¬c → q) :
    (if c then p else q) := by
  by_cases h : c
  · rw [if_pos h]
    exact h1 h
  · rw [if_neg h]
    exact h2 h
end

-- lemma module FlushStep
section
theorem fs_le_last' (l : List Int) {dn : Decidable (l = [])}
    (s : ∀ I J : Int, 1 ≤ I → I < J → J ≤ (l.length : Int) → TLA.listNth l I < TLA.listNth l J) :
    ∀ I : Int, 1 ≤ I → I ≤ (l.length : Int) →
      TLA.listNth l I ≤ (if l = [] then 0 else TLA.listNth l (l.length : Int)) := by
  intro I h1 h2
  have hne : ¬ l = [] := by
    intro h
    subst h
    simp at h2
    omega
  rw [if_neg hne]
  by_cases hI : I = (l.length : Int)
  · rw [hI]
  · exact le_of_lt (s I _ h1 (by omega) (le_refl _))

theorem fs_last_nonneg (l : List Int) {dn : Decidable (l = [])}
    (hpos : ∀ I : Int, 1 ≤ I → I ≤ (l.length : Int) → 0 ≤ TLA.listNth l I) :
    0 ≤ (if l = [] then 0 else TLA.listNth l (l.length : Int)) := by
  by_cases hn : l = []
  · rw [if_pos hn]
  · rw [if_neg hn]
    have h1 : 1 ≤ (l.length : Int) := by
      cases l with
      | nil => exact absurd rfl hn
      | cons a t =>
        simp only [List.length_cons]
        omega
    exact hpos _ h1 (le_refl _)

theorem fs_nth_last3 (a b : List Int) (v : Int) :
    TLA.listNth (a ++ (b ++ [v])) ((a.length : Int) + ((b.length : Int) + 1)) = v := by
  rw [fs_nth_append_right a _ _ (by omega)]
  rw [show (a.length : Int) + ((b.length : Int) + 1) - (a.length : Int) = (b.length : Int) + 1 by omega]
  exact fs_nth_append_last b v

theorem fs_flushA_mem (sel : List Int → Int → Int → Bool → List Int)
    (rank : List Int → Int → Int → Bool → Int → Int)
    (hstep : ∀ (s : List Int) (lo hi : Int),
      (∀ (i : Int), 1 ≤ i → i ≤ (s.length : Int) →
        rank s lo hi false i = rank s lo hi false (i - 1) + if lo < TLA.listNth s i then 1 else 0) ∧
      ∀ (i : Int), 1 ≤ i → i ≤ (s.length : Int) →
        rank s lo hi true i = rank s lo hi true (i - 1) +
          if lo < TLA.listNth s i ∧ TLA.listNth s i < hi then 1 else 0)
    (hlen : ∀ (s : List Int) (lo hi : Int),
      ((sel s lo hi false).length : Int) = rank s lo hi false (s.length : Int) ∧
      ((sel s lo hi true).length : Int) = rank s lo hi true (s.length : Int))
    (hent : ∀ (s : List Int) (lo hi : Int),
      (∀ (i : Int), 1 ≤ i → i ≤ (s.length : Int) → lo < TLA.listNth s i →
        TLA.listNth (sel s lo hi false) (rank s lo hi false i) = TLA.listNth s i) ∧
      ∀ (i : Int), 1 ≤ i → i ≤ (s.length : Int) → lo < TLA.listNth s i → TLA.listNth s i < hi →
        TLA.listNth (sel s lo hi true) (rank s lo hi true i) = TLA.listNth s i)
    (hbnd : ∀ (s : List Int) (lo hi : Int),
      (∀ (i : Int), 0 ≤ i → i ≤ (s.length : Int) → 0 ≤ rank s lo hi false i ∧ rank s lo hi false i ≤ i) ∧
      ∀ (i : Int), 0 ≤ i → i ≤ (s.length : Int) → 0 ≤ rank s lo hi true i ∧ rank s lo hi true i ≤ i)
    (hmono : ∀ (s : List Int) (lo hi : Int),
      (∀ (i j : Int), 0 ≤ i → i ≤ j → j ≤ (s.length : Int) → rank s lo hi false i ≤ rank s lo hi false j) ∧
      ∀ (i j : Int), 0 ≤ i → i ≤ j → j ≤ (s.length : Int) → rank s lo hi true i ≤ rank s lo hi true j)
    (hsrc : ∀ (s : List Int) (lo hi : Int),
      (∀ (j : Int), 1 ≤ j → j ≤ ((sel s lo hi false).length : Int) →
        ∃ i, 1 ≤ i ∧ i ≤ (s.length : Int) ∧ rank s lo hi false i = j ∧
          TLA.listNth (sel s lo hi false) j = TLA.listNth s i ∧ lo < TLA.listNth s i) ∧
      ∀ (j : Int), 1 ≤ j → j ≤ ((sel s lo hi true).length : Int) →
        ∃ i, 1 ≤ i ∧ i ≤ (s.length : Int) ∧ rank s lo hi true i = j ∧
          TLA.listNth (sel s lo hi true) j = TLA.listNth s i ∧ lo < TLA.listNth s i ∧ TLA.listNth s i < hi)
    (nex ext : List Int) (L v x : Int) :
    (∃ j : Int, 1 ≤ j ∧ j ≤ (nex.length : Int) + (((sel ext L v true).length : Int) + 1) ∧
        TLA.listNth (nex ++ (sel ext L v true ++ [v])) j = x) ↔
      ((∃ j : Int, 1 ≤ j ∧ j ≤ (nex.length : Int) ∧ TLA.listNth nex j = x) ∨
       ((∃ i : Int, 1 ≤ i ∧ i ≤ (ext.length : Int) ∧ TLA.listNth ext i = x) ∧ L < x ∧ x < v) ∨
       x = v) := by
  have h1 := fs_mem_append nex (sel ext L v true ++ [v]) x
  simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at h1
  rw [h1, fs_mem_append_single, fs_sel_mem sel rank hstep hlen hent hbnd hmono hsrc]
  simp only [Bool.true_eq_false, false_or]

theorem fs_flushC_mem (sel : List Int → Int → Int → Bool → List Int)
    (rank : List Int → Int → Int → Bool → Int → Int)
    (hstep : ∀ (s : List Int) (lo hi : Int),
      (∀ (i : Int), 1 ≤ i → i ≤ (s.length : Int) →
        rank s lo hi false i = rank s lo hi false (i - 1) + if lo < TLA.listNth s i then 1 else 0) ∧
      ∀ (i : Int), 1 ≤ i → i ≤ (s.length : Int) →
        rank s lo hi true i = rank s lo hi true (i - 1) +
          if lo < TLA.listNth s i ∧ TLA.listNth s i < hi then 1 else 0)
    (hlen : ∀ (s : List Int) (lo hi : Int),
      ((sel s lo hi false).length : Int) = rank s lo hi false (s.length : Int) ∧
      ((sel s lo hi true).length : Int) = rank s lo hi true (s.length : Int))
    (hent : ∀ (s : List Int) (lo hi : Int),
      (∀ (i : Int), 1 ≤ i → i ≤ (s.length : Int) → lo < TLA.listNth s i →
        TLA.listNth (sel s lo hi false) (rank s lo hi false i) = TLA.listNth s i) ∧
      ∀ (i : Int), 1 ≤ i → i ≤ (s.length : Int) → lo < TLA.listNth s i → TLA.listNth s i < hi →
        TLA.listNth (sel s lo hi true) (rank s lo hi true i) = TLA.listNth s i)
    (hbnd : ∀ (s : List Int) (lo hi : Int),
      (∀ (i : Int), 0 ≤ i → i ≤ (s.length : Int) → 0 ≤ rank s lo hi false i ∧ rank s lo hi false i ≤ i) ∧
      ∀ (i : Int), 0 ≤ i → i ≤ (s.length : Int) → 0 ≤ rank s lo hi true i ∧ rank s lo hi true i ≤ i)
    (hmono : ∀ (s : List Int) (lo hi : Int),
      (∀ (i j : Int), 0 ≤ i → i ≤ j → j ≤ (s.length : Int) → rank s lo hi false i ≤ rank s lo hi false j) ∧
      ∀ (i j : Int), 0 ≤ i → i ≤ j → j ≤ (s.length : Int) → rank s lo hi true i ≤ rank s lo hi true j)
    (hsrc : ∀ (s : List Int) (lo hi : Int),
      (∀ (j : Int), 1 ≤ j → j ≤ ((sel s lo hi false).length : Int) →
        ∃ i, 1 ≤ i ∧ i ≤ (s.length : Int) ∧ rank s lo hi false i = j ∧
          TLA.listNth (sel s lo hi false) j = TLA.listNth s i ∧ lo < TLA.listNth s i) ∧
      ∀ (j : Int), 1 ≤ j → j ≤ ((sel s lo hi true).length : Int) →
        ∃ i, 1 ≤ i ∧ i ≤ (s.length : Int) ∧ rank s lo hi true i = j ∧
          TLA.listNth (sel s lo hi true) j = TLA.listNth s i ∧ lo < TLA.listNth s i ∧ TLA.listNth s i < hi)
    (nex ext : List Int) {dn : Decidable (nex = [])} (L x : Int)
    (h : ∃ j : Int, 1 ≤ j ∧ j ≤ (nex.length : Int) + (((if nex = [] then ext else sel ext L 0 false).length : Int)) ∧
        TLA.listNth (nex ++ if nex = [] then ext else sel ext L 0 false) j = x) :
    (∃ j : Int, 1 ≤ j ∧ j ≤ (nex.length : Int) ∧ TLA.listNth nex j = x) ∨
      (∃ j : Int, 1 ≤ j ∧ j ≤ (ext.length : Int) ∧ TLA.listNth ext j = x) := by
  rw [fs_mem_append] at h
  rcases h with h | h
  · exact Or.inl h
  · right
    by_cases hn : nex = []
    · rw [if_pos hn] at h
      exact h
    · rw [if_neg hn] at h
      exact ((fs_sel_mem sel rank hstep hlen hent hbnd hmono hsrc ext L 0 false x).1 h).1

theorem fs_flushA_sorted (sel : List Int → Int → Int → Bool → List Int)
    (rank : List Int → Int → Int → Bool → Int → Int)
    (hmono : ∀ (s : List Int) (lo hi : Int),
      (∀ (i j : Int), 0 ≤ i → i ≤ j → j ≤ (s.length : Int) → rank s lo hi false i ≤ rank s lo hi false j) ∧
      ∀ (i j : Int), 0 ≤ i → i ≤ j → j ≤ (s.length : Int) → rank s lo hi true i ≤ rank s lo hi true j)
    (hsrc : ∀ (s : List Int) (lo hi : Int),
      (∀ (j : Int), 1 ≤ j → j ≤ ((sel s lo hi false).length : Int) →
        ∃ i, 1 ≤ i ∧ i ≤ (s.length : Int) ∧ rank s lo hi false i = j ∧
          TLA.listNth (sel s lo hi false) j = TLA.listNth s i ∧ lo < TLA.listNth s i) ∧
      ∀ (j : Int), 1 ≤ j → j ≤ ((sel s lo hi true).length : Int) →
        ∃ i, 1 ≤ i ∧ i ≤ (s.length : Int) ∧ rank s lo hi true i = j ∧
          TLA.listNth (sel s lo hi true) j = TLA.listNth s i ∧ lo < TLA.listNth s i ∧ TLA.listNth s i < hi)
    (nex ext : List Int) (L v : Int)
    (hn : ∀ I J : Int, 1 ≤ I → I < J → J ≤ (nex.length : Int) → TLA.listNth nex I < TLA.listNth nex J)
    (he : ∀ I J : Int, 1 ≤ I → I < J → J ≤ (ext.length : Int) → TLA.listNth ext I < TLA.listNth ext J)
    (hle : ∀ I : Int, 1 ≤ I → I ≤ (nex.length : Int) → TLA.listNth nex I ≤ L)
    (hlt : L < v) :
    ∀ I J : Int, 1 ≤ I → I < J → J ≤ (nex.length : Int) + (((sel ext L v true).length : Int) + 1) →
      TLA.listNth (nex ++ (sel ext L v true ++ [v])) I < TLA.listNth (nex ++ (sel ext L v true ++ [v])) J := by
  have hss := fs_sel_sorted sel rank hmono hsrc ext L v true he
  have hselgt : ∀ J : Int, 1 ≤ J → J ≤ ((sel ext L v true).length : Int) →
      L < TLA.listNth (sel ext L v true) J ∧ TLA.listNth (sel ext L v true) J < v := by
    intro J a b
    obtain ⟨i, -, -, -, e, h1, h2⟩ := (hsrc ext L v).2 J a b
    rw [e]
    exact ⟨h1, h2⟩
  have hs2 := fs_sorted_append_single _ v hss (fun I a b => (hselgt I a b).2)
  have hall := fs_sorted_append nex (sel ext L v true ++ [v]) hn
    (by
      intro I J a b c
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at c
      exact hs2 I J a b c)
    (by
      intro I J a b c d
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at d
      have h1 := hle I a b
      have hm := (fs_mem_append_single (sel ext L v true) v _).1 ⟨J, c, d, rfl⟩
      rcases hm with ⟨K, k1, k2, k3⟩ | hm
      · rw [← k3]
        have := (hselgt K k1 k2).1
        omega
      · rw [hm]
        omega)
  intro I J h1 h2 h3
  exact hall I J h1 h2 (by simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]; omega)
end

-- The build's draft invariant
-- Head invariant draft (vocabulary of v4: probe/md/hm/dsp/ab/wrp, no waitCnt).
-- Every clause below was checked on all reachable states of the Python simulator
-- (chain/sim/inv.py): W=1 K<=8, W=2 K<=6, W=3 K<=4.
-- Groups: [C] control, [H] history/external, [T] table, [S] sort, [F] flush,
-- [W] writer search, [N] non-monotone homes regime, [L] laws for SMT.

-- [L] Probe/displacement laws (consequences of the theory laws).
invariant [dsp_range] ∀ X P, 1 ≤ P → P ≤ tblK → 0 ≤ dsp X P ∧ dsp X P < tblK
derive [dsp_range] from []
invariant [probe_dsp] ∀ X P, 1 ≤ P → P ≤ tblK → probe X (dsp X P) = P
derive [probe_dsp] from []
invariant [dsp_probe] ∀ X I, 0 ≤ I → I < tblK → dsp X (probe X I) = I
derive [dsp_probe] from []

-- [C] idx is never `empty`; expected is set while scanning.
invariant [idx_never_empty] ∀ WR, ¬ idxEmpty WR
invariant [expected_set_while_scanning]
  ∀ WR, (pcOf WR = PcChkSnc ∨ pcOf WR = PcCntns ∨ pcOf WR = PcOnSnc) → ¬ expectedEmpty WR

-- [C] The evict flag is owned by the single writer between tryEv and endEv.
invariant [evictor_sets_flag]
  ∀ WR, (pcOf WR = PcWaitIns ∨ pcOf WR = PcStrIns ∨ pcOf WR = PcNestedIns ∨ pcOf WR = PcSet ∨
        pcOf WR = PcFlush ∨ pcOf WR = PcRtrn ∨ pcOf WR = PcEndEv) → evict
invariant [one_evictor]
  ∀ W1 W2, (pcOf W1 = PcWaitIns ∨ pcOf W1 = PcStrIns ∨ pcOf W1 = PcNestedIns ∨ pcOf W1 = PcSet ∨
        pcOf W1 = PcFlush ∨ pcOf W1 = PcRtrn ∨ pcOf W1 = PcEndEv) →
    (pcOf W2 = PcWaitIns ∨ pcOf W2 = PcStrIns ∨ pcOf W2 = PcNestedIns ∨ pcOf W2 = PcSet ∨
        pcOf W2 = PcFlush ∨ pcOf W2 = PcRtrn ∨ pcOf W2 = PcEndEv) → W1 = W2
-- [C] Past waitIns the evictor runs alone: every other writer waits or is at put.
invariant [exclusive]
  ∀ WR VR, (pcOf WR = PcStrIns ∨ pcOf WR = PcNestedIns ∨ pcOf WR = PcSet ∨ pcOf WR = PcFlush ∨
        pcOf WR = PcRtrn ∨ pcOf WR = PcEndEv) → VR ≠ WR →
    (pcOf VR = PcWaitEv ∨ pcOf VR = PcEndWEv ∨ pcOf VR = PcPut)
invariant [fp_in_fps] ∀ WR, pcOf WR ≠ PcPick → pcOf WR ≠ PcDone → inFps (fpOf WR)

-- [H] History, external and newexternal.
invariant [history_in_fps] ∀ E, history E → inFps E
invariant [ext_in_history]
  ∀ I, 1 ≤ I → I ≤ TSeq.len external → history (TSeq.nth external I)
invariant [nex_in_history]
  ∀ I, 1 ≤ I → I ≤ TSeq.len newexternal → history (TSeq.nth newexternal I)
invariant [ext_sorted_all]
  ∀ I J, 1 ≤ I → I < J → J ≤ TSeq.len external → TSeq.nth external I < TSeq.nth external J
invariant [nex_sorted_all]
  ∀ I J, 1 ≤ I → I < J → J ≤ TSeq.len newexternal →
    TSeq.nth newexternal I < TSeq.nth newexternal J
invariant [nex_only_in_flush] TSeq.len newexternal = 0 ∨ ∃ WR, pcOf WR = PcFlush
invariant [nex_covers_small_ext]
  ∀ I, 1 ≤ I → I ≤ TSeq.len external → TSeq.nth external I ≤ largestElem newexternal →
    seqContains newexternal (TSeq.nth external I)

-- [T] Table cells: range, contents, window, no holes before a cell, duplicates.
invariant [cells_in_range] ∀ P, (P < 1 ∨ tblK < P) → tableEmpty P
invariant [cell_abs_fp] ∀ P, ¬ tableEmpty P → inFps (ab (tableVal P))
invariant [cell_in_history] ∀ P, ¬ tableEmpty P → history (ab (tableVal P))
invariant [tomb_in_ext]
  ∀ P, ¬ tableEmpty P → tableVal P < 0 →
    seqContains external (0 - tableVal P) ∨ seqContains newexternal (0 - tableVal P)
invariant [positive_not_in_ext]
  ∀ P, ¬ tableEmpty P → 0 < tableVal P → ¬ seqContains external (tableVal P)
invariant [positive_not_in_nex]
  ∀ P, ¬ tableEmpty P → 0 < tableVal P → ¬ seqContains newexternal (tableVal P)
invariant [window] ∀ P, ¬ tableEmpty P → dsp (ab (tableVal P)) P ≤ capL - 1
invariant [no_hole]
  ∀ P I, ¬ tableEmpty P → 0 ≤ I → I < dsp (ab (tableVal P)) P →
    ¬ tableEmpty (probe (ab (tableVal P)) I)
invariant [dup_only_in_sort]
  ∀ P Q, P ≠ Q → ¬ tableEmpty P → ¬ tableEmpty Q → ab (tableVal P) = ab (tableVal Q) →
    ∃ WR, pcOf WR = PcNestedIns ∨ pcOf WR = PcSet
invariant [hist_somewhere]
  ∀ E, history E →
    seqContains external E ∨ (∃ P, ¬ tableEmpty P ∧ ab (tableVal P) = E) ∨
    (∃ WR, (pcOf WR = PcNestedIns ∨ pcOf WR = PcSet) ∧ ¬ loEmpty WR ∧ lo WR = E)

-- [S] Insertion sort of Evict (strIns / nestedIns / set).
invariant [lo_hist] ∀ WR, ¬ loEmpty WR → inFps (lo WR) → history (lo WR)
invariant [savedlo_hist] ∀ WR, ¬ savedLoEmpty WR → inFps (savedLo WR) → history (savedLo WR)
invariant [strins_range]
  ∀ WR, pcOf WR = PcStrIns → 1 ≤ ei WR ∧ ei WR ≤ tblK + capL + 1 ∧ ej WR = ei WR
invariant [nested_range]
  ∀ WR, pcOf WR = PcNestedIns → 1 ≤ ei WR ∧ ei WR ≤ tblK + capL ∧ 0 ≤ ej WR ∧ ej WR ≤ ei WR
invariant [set_range]
  ∀ WR, pcOf WR = PcSet → 1 ≤ ei WR ∧ ei WR ≤ tblK + capL ∧ 0 - 1 ≤ ej WR ∧ ej WR ≤ ei WR
invariant [sort_dup_pair]
  ∀ WR P Q, (pcOf WR = PcNestedIns ∨ pcOf WR = PcSet) → P ≠ Q → ¬ tableEmpty P →
    ¬ tableEmpty Q → ab (tableVal P) = ab (tableVal Q) →
    ej WR < ei WR ∧ ((P = md (ej WR + 1) ∧ Q = md (ej WR + 2)) ∨ (P = md (ej WR + 2) ∧ Q = md (ej WR + 1)))
invariant [lo_not_in_table]
  ∀ WR P, (pcOf WR = PcNestedIns ∨ pcOf WR = PcSet) → ej WR < ei WR → ¬ tableEmpty P →
    ab (tableVal P) ≠ lo WR
invariant [lo_cell_before_shift]
  ∀ WR, (pcOf WR = PcNestedIns ∨ pcOf WR = PcSet) → ej WR = ei WR →
    tableVal (md (ei WR + 1)) = lo WR ∧ (tableEmpty (md (ei WR + 1)) ↔ loEmpty WR)
invariant [lo_shift_needs_fp]
  ∀ WR, (pcOf WR = PcNestedIns ∨ pcOf WR = PcSet) → ej WR < ei WR → ¬ loEmpty WR ∧ inFps (lo WR)
invariant [lo_window]
  ∀ WR, (pcOf WR = PcNestedIns ∨ pcOf WR = PcSet) → ¬ loEmpty WR → inFps (lo WR) →
    dsp (lo WR) (md (ei WR + 1)) ≤ capL - 1 ∧ ei WR - ej WR ≤ dsp (lo WR) (md (ei WR + 1))
invariant [lo_no_hole]
  ∀ WR I, (pcOf WR = PcNestedIns ∨ pcOf WR = PcSet) → ¬ loEmpty WR → inFps (lo WR) →
    0 ≤ I → I < dsp (lo WR) (md (ei WR + 1)) → ¬ tableEmpty (probe (lo WR) I)
-- After a shift, the hole md(ej+1) still holds a stale copy of the cell md(ej+2)
-- (CTI: NestedIns/SetCell x hist_somewhere overwrote the only witness otherwise).
invariant [stale_copy]
  ∀ WR, (pcOf WR = PcNestedIns ∨ pcOf WR = PcSet) → ej WR < ei WR →
    ¬ tableEmpty (md (ej WR + 1)) ∧ tableVal (md (ej WR + 1)) = tableVal (md (ej WR + 2))
-- A positive lo was a positive cell, so it is not in external (CTI: SetCell x positive_not_in_ext).
invariant [lo_not_in_ext]
  ∀ WR, (pcOf WR = PcNestedIns ∨ pcOf WR = PcSet) → ¬ loEmpty WR → 0 < lo WR →
    ¬ seqContains external (lo WR)
-- Shifted cells (unrolled positions ej+2 .. ei+1) stay inside lo's window.
invariant [shift_chain]
  ∀ WR Q, (pcOf WR = PcNestedIns ∨ pcOf WR = PcSet) → ej WR + 2 ≤ Q → Q ≤ ei WR + 1 →
    ¬ tableEmpty (md Q) ∧ inFps (tableVal (md Q)) ∧
    dsp (tableVal (md Q)) (md Q) + (ei WR + 1 - Q) ≤ dsp (lo WR) (md (ei WR + 1))

-- [F] Flush.
invariant [flush_range] ∀ WR, pcOf WR = PcFlush → 1 ≤ ei WR ∧ ei WR ≤ tblK + capL + 1

-- [W] Writer search (lock-free insert).
invariant [chk_init] ∀ WR, pcOf WR = PcChkSnc → idxOfW WR = 0 ∧ expectedOf WR = capL
invariant [ix_range_scan]
  ∀ WR, (pcOf WR = PcCntns ∨ pcOf WR = PcInsrt ∨ pcOf WR = PcOnSnc) →
    0 ≤ idxOfW WR ∧ idxOfW WR ≤ capL
invariant [ix_range_probe]
  ∀ WR, (pcOf WR = PcIsMth ∨ pcOf WR = PcCas) → 0 ≤ idxOfW WR ∧ idxOfW WR < capL
invariant [ex_range_cntns]
  ∀ WR, pcOf WR = PcCntns → 0 ≤ expectedOf WR ∧ expectedOf WR ≤ capL
invariant [ex_range_onsnc]
  ∀ WR, pcOf WR = PcOnSnc → 0 ≤ expectedOf WR ∧ expectedOf WR ≤ idxOfW WR
invariant [passed_positive]
  ∀ WR I, (pcOf WR = PcInsrt ∨ pcOf WR = PcIsMth ∨ pcOf WR = PcCas) → 0 ≤ I → I < idxOfW WR →
    ¬ tableEmpty (probe (fpOf WR) I) ∧ 0 < tableVal (probe (fpOf WR) I) ∧
    tableVal (probe (fpOf WR) I) ≠ fpOf WR
invariant [scan_passed]
  ∀ WR I, (pcOf WR = PcCntns ∨ pcOf WR = PcOnSnc) → 0 ≤ I → I < idxOfW WR →
    ¬ tableEmpty (probe (fpOf WR) I) ∧ tableVal (probe (fpOf WR) I) ≠ 0 - fpOf WR ∧
    (0 < tableVal (probe (fpOf WR) I) ∨ expectedOf WR ≤ I) ∧
    (expectedOf WR ≤ I ∨ tableVal (probe (fpOf WR) I) ≠ fpOf WR)
invariant [ins_not_in_ext]
  ∀ WR, (pcOf WR = PcInsrt ∨ pcOf WR = PcIsMth ∨ pcOf WR = PcCas) →
    ¬ seqContains external (fpOf WR)
invariant [ins_reach]
  ∀ WR P I, (pcOf WR = PcInsrt ∨ pcOf WR = PcIsMth ∨ pcOf WR = PcCas) → ¬ tableEmpty P →
    tableVal P = fpOf WR →
    idxOfW WR ≤ dsp (fpOf WR) P ∧
    (idxOfW WR ≤ I → I < dsp (fpOf WR) P →
      ¬ tableEmpty (probe (fpOf WR) I) ∧ 0 < tableVal (probe (fpOf WR) I))
invariant [scan_reach]
  ∀ WR P I, (pcOf WR = PcCntns ∨ pcOf WR = PcOnSnc) → ¬ tableEmpty P → tableVal P = fpOf WR →
    (pcOf WR = PcCntns ∧ idxOfW WR ≤ dsp (fpOf WR) P) ∨
    (expectedOf WR ≤ dsp (fpOf WR) P ∧
      (0 ≤ I → I < dsp (fpOf WR) P →
        ¬ tableEmpty (probe (fpOf WR) I) ∧ 0 < tableVal (probe (fpOf WR) I)))
invariant [ismth_cell_positive]
  ∀ WR, pcOf WR = PcIsMth →
    ¬ tableEmpty (probe (fpOf WR) (idxOfW WR)) ∧ 0 < tableVal (probe (fpOf WR) (idxOfW WR))
invariant [cas_expected]
  ∀ WR, pcOf WR = PcCas → expectedEmpty WR ∨ (expectedOf WR < 0 ∧ expectedOf WR ≠ 0 - fpOf WR)

-- [N] Spread >= 2 (homes injective): nothing is ever displaced and no eviction starts.
invariant [inj_disp0]
  monoHomes = false → ∀ P, ¬ tableEmpty P → dsp (ab (tableVal P)) P = 0
invariant [inj_ix0]
  monoHomes = false → ∀ WR, (pcOf WR = PcCntns ∨ pcOf WR = PcOnSnc ∨ pcOf WR = PcInsrt ∨
    pcOf WR = PcIsMth ∨ pcOf WR = PcCas) → idxOfW WR = 0
invariant [inj_onsnc_ex0] monoHomes = false → ∀ WR, pcOf WR = PcOnSnc → expectedOf WR = 0
invariant [inj_no_evict] monoHomes = false → 1 ≤ capL → ¬ evict
invariant [inj_no_tryev] monoHomes = false → 1 ≤ capL → ∀ WR, pcOf WR ≠ PcTryEv

-- Safety properties as consequences of the clauses above.
derive [Sorted] from [ext_sorted_all, nex_sorted_all]
derive [Duplicates] from [dup_only_in_sort, evictor_sets_flag]
derive [Contains] from [hist_somewhere, window, cells_in_range, probe_dsp, cell_in_history,
  ext_in_history, lo_hist, evictor_sets_flag, history_in_fps]
derive [Consistent] from [hist_somewhere, window, cells_in_range, probe_dsp, tomb_in_ext,
  positive_not_in_ext, nex_only_in_flush, evictor_sets_flag, history_in_fps]
set_option synthInstance.maxHeartbeats 0
#gen_spec

section InVeilProofs
set_option linter.deprecated false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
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
      (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited) (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT
          pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub th) →
        (@hist_somewhere ρ σ writer writer_dec_eq writer_inhabited (List Int)
            (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
            (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
            σ_sub ρ_sub th st) →
          (@window ρ σ writer writer_dec_eq writer_inhabited (List Int)
              (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
              (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) →
            (@cells_in_range ρ σ writer writer_dec_eq writer_inhabited (List Int)
                (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
                (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) →
              (@probe_dsp ρ σ writer writer_dec_eq writer_inhabited (List Int)
                  (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
                  (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) →
                (@cell_in_history ρ σ writer writer_dec_eq writer_inhabited (List Int)
                    (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq)
                    (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
                    (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                    χ_rep_lawful σ_sub ρ_sub th st) →
                  (@ext_in_history ρ σ writer writer_dec_eq writer_inhabited (List Int)
                      (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq)
                      (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
                      (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                      χ_rep_lawful σ_sub ρ_sub th st) →
                    (@lo_hist ρ σ writer writer_dec_eq writer_inhabited (List Int)
                        (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq)
                        (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
                        (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                        χ_rep_lawful σ_sub ρ_sub th st) →
                      (@evictor_sets_flag ρ σ writer writer_dec_eq writer_inhabited (List Int)
                          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq)
                          (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
                          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                          χ_rep_lawful σ_sub ρ_sub th st) →
                        (@history_in_fps ρ σ writer writer_dec_eq writer_inhabited (List Int)
                            (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq)
                            (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
                            (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ
                            χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                          (@Contains ρ σ writer writer_dec_eq writer_inhabited (List Int)
                            (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq)
                            (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
                            (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ
                            χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hhm,_,_,hab_neg,hab_nn,_,_,_,_,_,_,_,_,_,_,hpos,_⟩ := has
  have key : ∀ P, st.tableEmpty P = false → ∃ i, 0 ≤ i ∧ i ≤ th.capL ∧ th.probe (th.ab (st.tableVal P)) i = P := by
    intro P hP
    have hr : 1 ≤ P ∧ P ≤ th.tblK := by
      by_contra hc
      have := h_cells_in_range P (by omega)
      rw [this] at hP
      exact absurd hP (by simp)
    have w := h_window P hP
    have hh := hhm (th.ab (st.tableVal P))
    have hp := h_probe_dsp (th.ab (st.tableVal P)) P hr.1 hr.2
    split_ifs at w hp
    · exact ⟨_, by omega, by omega, hp⟩
    · exact ⟨_, by omega, by omega, hp⟩
  have signs : ∀ P e, 1 ≤ e → th.ab (st.tableVal P) = e → st.tableVal P = e ∨ st.tableVal P = -e := by
    intro P e he h
    by_cases hv : st.tableVal P < 0
    · rw [hab_neg _ hv] at h; right; omega
    · rw [hab_nn _ (by omega)] at h; left; exact h
  constructor
  · intro e he
    have he1 := hpos e (h_history_in_fps e he)
    rcases h_hist_somewhere e he with ⟨i,h1,h2,h3⟩ | ⟨P,hP,hab⟩ | ⟨WR,hpc,hlo,hl⟩
    · right; left; exact ⟨i,h1,h2,h3⟩
    · left
      obtain ⟨i,hi0,hi1,hpi⟩ := key P hP
      rw [hab] at hpi
      refine ⟨i,hi0,hi1,?_,?_⟩
      · rw [hpi]; exact hP
      · rw [hpi]; exact signs P e he1 hab
    · right; right
      refine ⟨⟨WR,hlo,hl⟩, ?_, h_evictor_sets_flag WR (by rcases hpc with h|h <;> simp [h])⟩
      omega
  · intro e hin hnh
    have he1 := hpos e hin
    refine ⟨?_,?_,?_⟩
    · intro x hx0 hx1 hne
      have hc := h_cell_in_history _ hne
      constructor
      · intro h; rw [h, hab_nn _ (by omega)] at hc; rw [hc] at hnh; exact absurd hnh (by simp)
      · intro h; rw [h, hab_neg _ (by omega)] at hc; simp at hc; rw [hc] at hnh; exact absurd hnh (by simp)
    · intro x hx1 hx2 h
      have := h_ext_in_history x hx1 hx2
      rw [h, hnh] at this; exact absurd this (by simp)
    · intro x hl hx hne
      exfalso
      have := h_lo_hist x hl (by rw [hx]; exact hin)
      rw [hx, hnh] at this; exact absurd this (by simp)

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
      (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited) (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT
          pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub th) →
        (@hist_somewhere ρ σ writer writer_dec_eq writer_inhabited (List Int)
            (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
            (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
            σ_sub ρ_sub th st) →
          (@window ρ σ writer writer_dec_eq writer_inhabited (List Int)
              (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
              (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
              χ_rep_lawful σ_sub ρ_sub th st) →
            (@cells_in_range ρ σ writer writer_dec_eq writer_inhabited (List Int)
                (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
                (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                χ_rep_lawful σ_sub ρ_sub th st) →
              (@probe_dsp ρ σ writer writer_dec_eq writer_inhabited (List Int)
                  (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
                  (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                  χ_rep_lawful σ_sub ρ_sub th st) →
                (@tomb_in_ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
                    (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq)
                    (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
                    (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                    χ_rep_lawful σ_sub ρ_sub th st) →
                  (@positive_not_in_ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
                      (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq)
                      (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
                      (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                      χ_rep_lawful σ_sub ρ_sub th st) →
                    (@nex_only_in_flush ρ σ writer writer_dec_eq writer_inhabited (List Int)
                        (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq)
                        (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
                        (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                        χ_rep_lawful σ_sub ρ_sub th st) →
                      (@evictor_sets_flag ρ σ writer writer_dec_eq writer_inhabited (List Int)
                          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq)
                          (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
                          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep
                          χ_rep_lawful σ_sub ρ_sub th st) →
                        (@history_in_fps ρ σ writer writer_dec_eq writer_inhabited (List Int)
                            (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq)
                            (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
                            (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ
                            χ_rep χ_rep_lawful σ_sub ρ_sub th st) →
                          (@Consistent ρ σ writer writer_dec_eq writer_inhabited (List Int)
                            (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq)
                            (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
                            (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ
                            χ_rep χ_rep_lawful σ_sub ρ_sub th st) := by
  unveil_named
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hhm,_,_,hab_neg,hab_nn,_,_,_,_,_,_,_,_,_,_,hpos,_⟩ := has
  have key : ∀ P, st.tableEmpty P = false → ∃ i, 0 ≤ i ∧ i ≤ th.capL ∧ th.probe (th.ab (st.tableVal P)) i = P := by
    intro P hP
    have hr : 1 ≤ P ∧ P ≤ th.tblK := by
      by_contra hc
      have := h_cells_in_range P (by omega)
      rw [this] at hP
      exact absurd hP (by simp)
    have w := h_window P hP
    have hh := hhm (th.ab (st.tableVal P))
    have hp := h_probe_dsp (th.ab (st.tableVal P)) P hr.1 hr.2
    split_ifs at w hp
    · exact ⟨_, by omega, by omega, hp⟩
    · exact ⟨_, by omega, by omega, hp⟩
  intro hev e he
  have he1 := hpos e (h_history_in_fps e he)
  have hnex : st.newexternal = [] := by
    rcases h_nex_only_in_flush with h | ⟨WR, h⟩
    · exact h
    · exfalso
      have := h_evictor_sets_flag WR (by simp [h])
      rw [hev] at this
      exact absurd this (by simp)
  have tomb : ∀ P, st.tableEmpty P = false → st.tableVal P < 0 →
      ∃ i, 1 ≤ i ∧ i ≤ (st.external.length : ℤ) ∧ listNth st.external i = -st.tableVal P := by
    intro P hP hn
    rcases h_tomb_in_ext P hP hn with h | ⟨i, h1, h2, h3⟩
    · exact h
    · exfalso
      rw [hnex] at h2
      simp at h2
      omega
  have hae : th.ab e = e := hab_nn e (by omega)
  have hae' : th.ab (-e) = e := by rw [hab_neg _ (by omega)]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro x hx0 hx1 hne hv y h1 h2
    exact h_positive_not_in_ext (th.probe (th.ab e) x) hne (by rw [hv]; omega) y h1 h2 |> fun h h3 => h (by rw [hv]; exact h3)
  · intro x hx0 hx1 hne hv
    rw [hae'] at hne hv
    obtain ⟨i, h1, h2, h3⟩ := tomb (th.probe e x) hne (by rw [hv]; omega)
    exact ⟨i, h1, h2, by rw [h3, hv]; simp⟩
  · intro hno
    rcases h_hist_somewhere e he with ⟨i,h1,h2,h3⟩ | ⟨P,hP,hab⟩ | ⟨WR,hpc,hlo,hl⟩
    · exact ⟨i,h1,h2,h3⟩
    · obtain ⟨i,hi0,hi1,hpi⟩ := key P hP
      rw [hab] at hpi
      by_cases hv : st.tableVal P < 0
      · have hv' : st.tableVal P = -e := by rw [hab_neg _ hv] at hab; omega
        obtain ⟨j, h1, h2, h3⟩ := tomb P hP hv
        exact ⟨j, h1, h2, by rw [h3, hv']; simp⟩
      · have hv' : st.tableVal P = e := by rw [hab_nn _ (by omega)] at hab; exact hab
        exfalso
        refine hno i hi0 hi1 ?_ ?_
        · rw [hae, hpi]; exact hP
        · rw [hae, hpi]; exact hv'
    · exfalso
      have := h_evictor_sets_flag WR (by rcases hpc with h|h <;> simp [h])
      rw [hev] at this
      exact absurd this (by simp)

@[veil]
theorem Flush_ext_sorted_all (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub)
        (@ext_sorted_all ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub) := by
  unveil_named [ext_sorted_all, nex_sorted_all]
  obtain ⟨_, _, _, _, _, _, hstep, hlen, hent, _, _, _, _, _, _, _, hab1, hab2, _, _, _, _, hbnd, hmono, hsrc, _, _, _, hfps, _⟩ := has
  have memSel := fe_sel_mem th.seqSelect th.seqRank hstep hlen hent hbnd hmono hsrc
  have sortSel := fe_sel_sorted th.seqSelect th.seqRank hmono hsrc
  have hext : st.external.Pairwise (· < ·) := (flushEnd_sorted_iff _).1 (fun I J a b c => h_ext_sorted_all I J a b (by simpa using c))
  have hnex : st.newexternal.Pairwise (· < ·) := (flushEnd_sorted_iff _).1 (fun I J a b c => h_nex_sorted_all I J a b (by simpa using c))
  intro hpc
  split
  · exact h_ext_sorted_all
  · have hT : (if st.newexternal = [] then st.external else th.seqSelect st.external (if st.newexternal = [] then 0 else listNth st.newexternal ↑(List.length st.newexternal)) 0 false).Pairwise (· < ·) ∧ ∀ a ∈ st.newexternal, ∀ b ∈ (if st.newexternal = [] then st.external else th.seqSelect st.external (if st.newexternal = [] then 0 else listNth st.newexternal ↑(List.length st.newexternal)) 0 false), a < b := by
      by_cases hn : st.newexternal = []
      · rw [if_pos hn]
        refine ⟨hext, ?_⟩
        intro a ha; rw [hn] at ha; simp at ha
      · rw [if_neg hn]
        refine ⟨sortSel _ _ _ _ hext, ?_⟩
        intro a ha b hb
        have h1 := flushEnd_le_largest _ hnex a ha
        have h2 := ((memSel _ _ _ _ _).1 hb).2.1
        exact lt_of_le_of_lt h1 h2
    generalize (if st.newexternal = [] then st.external else th.seqSelect st.external (if st.newexternal = [] then 0 else listNth st.newexternal ↑(List.length st.newexternal)) 0 false) = T at hT ⊢
    have hall : (st.newexternal ++ T).Pairwise (· < ·) := List.pairwise_append.2 ⟨hnex, hT.1, hT.2⟩
    intro I J a b c
    exact (flushEnd_sorted_iff _).2 hall I J a b (by simpa using c)

@[veil]
theorem Flush_ext_in_history (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub)
        (@ext_in_history ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub) := by
  unveil_named [ext_in_history, nex_in_history]
  obtain ⟨_, _, _, _, _, _, hstep, hlen, hent, _, _, _, _, _, _, _, hab1, hab2, _, _, _, _, hbnd, hmono, hsrc, _, _, _, hfps, _⟩ := has
  have memSel := fe_sel_mem th.seqSelect th.seqRank hstep hlen hent hbnd hmono hsrc
  intro hpc
  split
  · exact h_ext_in_history
  · have hT : ∀ y ∈ (if st.newexternal = [] then st.external else th.seqSelect st.external (if st.newexternal = [] then 0 else listNth st.newexternal ↑(List.length st.newexternal)) 0 false), y ∈ st.external := by
      intro y hy
      split at hy
      · exact hy
      · exact ((memSel _ _ _ _ _).1 hy).1
    generalize (if st.newexternal = [] then st.external else th.seqSelect st.external (if st.newexternal = [] then 0 else listNth st.newexternal ↑(List.length st.newexternal)) 0 false) = T at hT ⊢
    intro I h1 h2
    have hx : listNth (st.newexternal ++ T) I ∈ (st.newexternal ++ T) :=
      (flushEnd_mem_iff_nth _ _).2 ⟨I, h1, by simpa [List.length_append] using h2, rfl⟩
    rcases List.mem_append.1 hx with h | h
    · obtain ⟨i, hi1, hi2, hi3⟩ := (flushEnd_mem_iff_nth _ _).1 h
      rw [← hi3]
      exact h_nex_in_history i hi1 hi2
    · obtain ⟨i, hi1, hi2, hi3⟩ := (flushEnd_mem_iff_nth _ _).1 (hT _ h)
      rw [← hi3]
      exact h_ext_in_history i hi1 hi2

@[veil]
theorem Flush_positive_not_in_ext (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub)
        (@positive_not_in_ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub) := by
  unveil_named [positive_not_in_ext, positive_not_in_nex, nex_in_history, history_in_fps]
  obtain ⟨_, _, _, _, _, _, hstep, hlen, hent, _, _, _, _, _, _, _, hab1, hab2, _, _, _, _, hbnd, hmono, hsrc, _, _, _, hfps, _⟩ := has
  have memSel := fe_sel_mem th.seqSelect th.seqRank hstep hlen hent hbnd hmono hsrc
  have hL0 : 0 ≤ (if st.newexternal = [] then 0 else listNth st.newexternal ↑(List.length st.newexternal)) := by
    by_cases hn : st.newexternal = []
    · simp [hn]
    · rw [if_neg hn]
      have hlen : 0 < st.newexternal.length := List.length_pos_of_ne_nil hn
      have := hfps _ (h_history_in_fps _ (h_nex_in_history _ (by omega) (le_refl _)))
      omega
  generalize (if st.newexternal = [] then 0 else listNth st.newexternal ↑(List.length st.newexternal)) = L at hL0 ⊢
  intro hpc
  by_cases hc : st.ei w ≤ th.tblK + th.capL
  · rw [if_pos hc]
    split
    · rename_i hguard
      intro P hP hpos x hx1 hx2
      by_cases hmd : th.md (st.ei w) = P
      · exfalso
        rw [if_pos hmd] at hpos
        have := hguard.2.1
        omega
      · rw [if_neg hmd] at hpos ⊢
        exact h_positive_not_in_ext P hP hpos x hx1 hx2
    · exact h_positive_not_in_ext
  · rw [if_neg hc]
    have hT : ∀ y ∈ (if st.newexternal = [] then st.external else th.seqSelect st.external L 0 false), y ∈ st.external := by
      intro y hy
      split at hy
      · exact hy
      · exact ((memSel _ _ _ _ _).1 hy).1
    generalize (if st.newexternal = [] then st.external else th.seqSelect st.external L 0 false) = T at hT ⊢
    intro P hP hpos I h1 h2 heq
    have hx : listNth (st.newexternal ++ T) I ∈ (st.newexternal ++ T) :=
      (flushEnd_mem_iff_nth _ _).2 ⟨I, h1, by simpa [List.length_append] using h2, rfl⟩
    rcases List.mem_append.1 hx with h | h
    · obtain ⟨i, hi1, hi2, hi3⟩ := (flushEnd_mem_iff_nth _ _).1 h
      exact h_positive_not_in_nex P hP hpos i hi1 hi2 (hi3.trans heq)
    · obtain ⟨i, hi1, hi2, hi3⟩ := (flushEnd_mem_iff_nth _ _).1 (hT _ h)
      exact h_positive_not_in_ext P hP hpos i hi1 hi2 (hi3.trans heq)

@[veil]
theorem Flush_tomb_in_ext (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub)
        (@tomb_in_ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub) := by
  unveil_named [tomb_in_ext, nex_covers_small_ext]
  obtain ⟨_, _, _, _, _, _, hstep, hlen, hent, _, _, _, _, _, _, _, hab1, hab2, _, _, _, _, hbnd, hmono, hsrc, _, _, _, hfps, _⟩ := has
  have memSel := fe_sel_mem th.seqSelect th.seqRank hstep hlen hent hbnd hmono hsrc
  have hcov : ∀ x, x ∈ st.external → x ≤ (if st.newexternal = [] then 0 else listNth st.newexternal ↑(List.length st.newexternal)) → x ∈ st.newexternal := by
    intro x hx hxL
    obtain ⟨I, hI1, hI2, hI3⟩ := (flushEnd_mem_iff_nth _ _).1 hx
    subst hI3
    obtain ⟨i, a, b, c⟩ := h_nex_covers_small_ext I hI1 hI2 hxL
    exact (flushEnd_mem_iff_nth _ _).2 ⟨i, a, b, c⟩
  intro hpc
  by_cases hc : st.ei w ≤ th.tblK + th.capL
  · rw [if_pos hc]
    generalize (if st.newexternal = [] then 0 else listNth st.newexternal ↑(List.length st.newexternal)) = L at hcov ⊢
    split
    · intro P hP hlt
      by_cases hmd : th.md (st.ei w) = P
      · right
        rw [if_pos hmd, neg_neg]
        have hm : st.tableVal (th.md (st.ei w)) ∈ st.newexternal ++ (th.seqSelect st.external L (st.tableVal (th.md (st.ei w))) true ++ [st.tableVal (th.md (st.ei w))]) := by
          simp
        obtain ⟨i, h1, h2, h3⟩ := (flushEnd_mem_iff_nth _ _).1 hm
        refine ⟨i, h1, ?_, h3⟩
        simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at h2
        omega
      · rw [if_neg hmd] at hlt ⊢
        rcases h_tomb_in_ext P hP hlt with h | h
        · exact Or.inl h
        · right
          have hm : -st.tableVal P ∈ st.newexternal ++ (th.seqSelect st.external L (st.tableVal (th.md (st.ei w))) true ++ [st.tableVal (th.md (st.ei w))]) :=
            List.mem_append_left _ ((flushEnd_mem_iff_nth _ _).2 h)
          obtain ⟨i, h1, h2, h3⟩ := (flushEnd_mem_iff_nth _ _).1 hm
          refine ⟨i, h1, ?_, h3⟩
          simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at h2
          omega
    · exact h_tomb_in_ext
  · rw [if_neg hc]
    have hsub := fe_ext_sub st.newexternal st.external (if st.newexternal = [] then st.external else th.seqSelect st.external (if st.newexternal = [] then 0 else listNth st.newexternal ↑(List.length st.newexternal)) 0 false) (if st.newexternal = [] then 0 else listNth st.newexternal ↑(List.length st.newexternal)) (fun x => fe_T_mem th.seqSelect memSel st.newexternal st.external x) hcov
    generalize (if st.newexternal = [] then st.external else th.seqSelect st.external (if st.newexternal = [] then 0 else listNth st.newexternal ↑(List.length st.newexternal)) 0 false) = T at hsub ⊢
    intro P hP hlt
    left
    have hx : -st.tableVal P ∈ st.newexternal ++ T := by
      rcases h_tomb_in_ext P hP hlt with h | h
      · exact hsub _ ((flushEnd_mem_iff_nth _ _).2 h)
      · exact List.mem_append_left _ ((flushEnd_mem_iff_nth _ _).2 h)
    obtain ⟨i, h1, h2, h3⟩ := (flushEnd_mem_iff_nth _ _).1 hx
    refine ⟨i, h1, ?_, h3⟩
    simp only [List.length_append, Nat.cast_add] at h2
    omega

@[veil]
theorem Cas_dup_only_in_sort (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
        (@Cas.ext ρ σ writer writer_dec_eq writer_inhabited (List Int) (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited) (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT
          pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub)
        (@dup_only_in_sort ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub) := by
  unveil_named [idx_never_empty, dup_only_in_sort, exclusive, ins_reach, cas_expected, probe_dsp, cells_in_range, tomb_in_ext, ins_not_in_ext, nex_only_in_flush, fp_in_fps]
  intro hpc anyPos anyCellVal
  obtain ⟨hFl, hNe, hSe, hPi, hDo, hWE, hEW, hPu⟩ := cas_pc_ne (pcT := pcT)
  have hie : st.idxEmpty w = false := by simpa using h_idx_never_empty w
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,hab1,hab2,-,-,-,-,-,-,-,-,-,-,hfp,-⟩ := has
  have hcas : ∀ WR, st.pcOf WR = PcFlush ∨ st.pcOf WR = PcNestedIns ∨ st.pcOf WR = PcSet → False := by
    intro WR h
    have hne : ¬ w = WR := by
      rintro rfl
      rcases h with h | h | h
      · exact hFl (hpc.symm.trans h)
      · exact hNe (hpc.symm.trans h)
      · exact hSe (hpc.symm.trans h)
    have hex : st.pcOf WR = PcStrIns ∨ st.pcOf WR = PcNestedIns ∨ st.pcOf WR = PcSet ∨ st.pcOf WR = PcFlush ∨ st.pcOf WR = PcRtrn ∨ st.pcOf WR = PcEndEv := by
      rcases h with h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    rcases h_exclusive WR w hex hne with h | h | h
    · exact hWE (hpc.symm.trans h)
    · exact hEW (hpc.symm.trans h)
    · exact hPu (hpc.symm.trans h)
  have hnodup : ∀ P Q : ℤ, ¬P = Q → st.tableEmpty P = false → st.tableEmpty Q = false →
      th.ab (st.tableVal P) = th.ab (st.tableVal Q) → False := by
    intro P Q h1 h2 h3 h4
    obtain ⟨WR, h | h⟩ := h_dup_only_in_sort P Q h1 h2 h3 h4
    · exact hcas WR (Or.inr (Or.inl h))
    · exact hcas WR (Or.inr (Or.inr h))
  have hinFps : th.inFps (st.fpOf w) = true := h_fp_in_fps w (fun h => hPi (hpc.symm.trans h)) (fun h => hDo (hpc.symm.trans h))
  have hepos : 1 ≤ st.fpOf w := hfp _ hinFps
  have hab_e : th.ab (st.fpOf w) = st.fpOf w := hab2 _ (le_trans (by decide) hepos)
  have hcoll : (st.tableEmpty (th.probe (st.fpOf w) (st.idxOfW w)) = true ∨
        (st.tableEmpty (th.probe (st.fpOf w) (st.idxOfW w)) = false ∧ st.tableVal (th.probe (st.fpOf w) (st.idxOfW w)) < 0)) →
      ∀ P : ℤ, ¬th.probe (st.fpOf w) (st.idxOfW w) = P → st.tableEmpty P = false →
        th.ab (st.tableVal P) = th.ab (st.fpOf w) → False := by
    intro hcell P hcP hP h
    rw [hab_e] at h
    rcases lt_or_ge (st.tableVal P) 0 with hneg | hnn
    · rw [hab1 _ hneg] at h
      rcases h_tomb_in_ext P hP hneg with ⟨i, hi1, hi2, hi3⟩ | ⟨i, hi1, hi2, hi3⟩
      · exact h_ins_not_in_ext w (Or.inr (Or.inr hpc)) i hi1 hi2 (hi3.trans h)
      · rcases h_nex_only_in_flush with hn | ⟨WR, hWR⟩
        · rw [hn] at hi2
          simp at hi2
          omega
        · exact hcas WR (Or.inl hWR)
    · rw [hab2 _ hnn] at h
      obtain ⟨hle, hrng⟩ := h_ins_reach w P (st.idxOfW w) (Or.inr (Or.inr hpc)) hP h
      rcases lt_or_eq_of_le hle with hlt | hq
      · obtain ⟨hne, hpos⟩ := hrng (le_refl _) hlt
        rcases hcell with h1 | ⟨_, h1⟩
        · rw [hne] at h1; cases h1
        · exact absurd hpos (not_lt.mpr h1.le)
      · have hr1 : 1 ≤ P := by
          by_contra hh
          have := h_cells_in_range P (Or.inl (by omega))
          rw [hP] at this; cases this
        have hr2 : P ≤ th.tblK := by
          by_contra hh
          have := h_cells_in_range P (Or.inr (by omega))
          rw [hP] at this; cases this
        have := h_probe_dsp (st.fpOf w) P hr1 hr2
        exact hcP (by rw [hq]; convert this)
  have main : (st.tableEmpty (th.probe (st.fpOf w) (st.idxOfW w)) = true ∨
        (st.tableEmpty (th.probe (st.fpOf w) (st.idxOfW w)) = false ∧ st.tableVal (th.probe (st.fpOf w) (st.idxOfW w)) < 0)) →
      ∀ P Q : ℤ, ¬P = Q →
        (¬th.probe (st.fpOf w) (st.idxOfW w) = P → st.tableEmpty P = false) →
        (¬th.probe (st.fpOf w) (st.idxOfW w) = Q → st.tableEmpty Q = false) →
        th.ab (if th.probe (st.fpOf w) (st.idxOfW w) = P then st.fpOf w else st.tableVal P) =
          th.ab (if th.probe (st.fpOf w) (st.idxOfW w) = Q then st.fpOf w else st.tableVal Q) → False := by
    intro hcell P Q hPQ hP hQ hab
    by_cases hcP : th.probe (st.fpOf w) (st.idxOfW w) = P
    · by_cases hcQ : th.probe (st.fpOf w) (st.idxOfW w) = Q
      · exact hPQ (hcP.symm.trans hcQ)
      · rw [if_pos hcP, if_neg hcQ] at hab
        exact hcoll hcell Q hcQ (hQ hcQ) hab.symm
    · by_cases hcQ : th.probe (st.fpOf w) (st.idxOfW w) = Q
      · rw [if_neg hcP, if_pos hcQ] at hab
        exact hcoll hcell P hcP (hP hcP) hab
      · rw [if_neg hcP, if_neg hcQ] at hab
        exact hnodup P Q hPQ (hP hcP) (hQ hcQ) hab
  simp only [hie, Bool.false_eq_true, ↓reduceIte, if_true, false_imp_iff, true_imp_iff, true_and, if_false]
  refine ⟨?_, ?_⟩ <;>
  · split
    · next hA =>
      have hcell : (st.tableEmpty (th.probe (st.fpOf w) (st.idxOfW w)) = true ∨
          (st.tableEmpty (th.probe (st.fpOf w) (st.idxOfW w)) = false ∧ st.tableVal (th.probe (st.fpOf w) (st.idxOfW w)) < 0)) := by
        rcases hA with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
        · exact Or.inl h1
        · rcases h_cas_expected w hpc with h | ⟨h, _⟩
          · rw [h2] at h; cases h
          · exact Or.inr ⟨h1, by rw [h3]; exact h⟩
      intro P Q hPQ hP hQ hab
      exact (main hcell P Q hPQ hP hQ hab).elim
    · intro P Q hPQ hP hQ hab
      exact (hnodup P Q hPQ hP hQ hab).elim

@[veil]
theorem Flush_nex_sorted_all (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub)
        (@nex_sorted_all ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub) := by
  unveil_named [nex_sorted_all, ext_sorted_all]
  obtain ⟨-, -, -, -, -, -, hstep, hlen, hent, -, -, -, -, -, -, -, -, -, -, -, -, -, hbnd, hmono, hsrc, -⟩ := has
  intro hpc
  refine fs_ite_intro (fun hE => fs_ite_intro (fun hA => ?_) (fun _ => h_nex_sorted_all)) (fun _ => ?_)
  · exact fs_flushA_sorted th.seqSelect th.seqRank hmono hsrc _ _ _ _ h_nex_sorted_all h_ext_sorted_all
      (fs_le_last' _ h_nex_sorted_all) hA.2.1
  · intro I J h1 h2 h3
    omega

@[veil]
theorem Flush_nex_covers_small_ext (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub)
        (@nex_covers_small_ext ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub) := by
  unveil_named [nex_covers_small_ext, nex_in_history, ext_in_history, history_in_fps]
  obtain ⟨-, -, -, -, -, -, hstep, hlen, hent, -, -, -, -, -, -, -, -, -, -, -, -, -, hbnd, hmono, hsrc, -, -, -, hfpos, -⟩ := has
  intro hpc
  refine fs_ite_intro (fun hE => fs_ite_intro (fun hA => ?_) (fun _ => h_nex_covers_small_ext)) (fun _ => ?_)
  · intro I h1 h2 h3
    have hz : ∀ (a b : ℕ), ((a : Int) + ((b : Int) + 1) = 0) = False := by
      intro a b
      apply propext
      constructor
      · intro h
        omega
      · intro h
        exact h.elim
    simp only [hz, ↓reduceIte, fs_nth_last3] at h3
    apply (fs_flushA_mem th.seqSelect th.seqRank hstep hlen hent hbnd hmono hsrc _ _ _ _ _).2
    by_cases hx : listNth st.external I ≤ (if st.newexternal = [] then 0 else listNth st.newexternal ↑(List.length st.newexternal))
    · left
      exact h_nex_covers_small_ext I h1 h2 hx
    · right
      by_cases hv : listNth st.external I < st.tableVal (th.md (st.ei w))
      · left
        exact ⟨⟨I, h1, h2, rfl⟩, by omega, hv⟩
      · right
        omega
  · intro I h1 h2 h3
    exfalso
    rcases fs_flushC_mem th.seqSelect th.seqRank hstep hlen hent hbnd hmono hsrc _ _ _ _ ⟨I, h1, h2, rfl⟩ with ⟨j, j1, j2, e⟩ | ⟨j, j1, j2, e⟩
    · have := hfpos _ (h_history_in_fps _ (h_nex_in_history j j1 j2))
      omega
    · have := hfpos _ (h_history_in_fps _ (h_ext_in_history j j1 j2))
      omega

@[veil]
theorem Flush_hist_somewhere (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub)
        (@hist_somewhere ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub) := by
  unveil_named [hist_somewhere, one_evictor, nex_covers_small_ext]
  obtain ⟨_, _, _, _, _, _, hstep, hlen, hent, _, _, _, _, _, _, _, hab1, hab2, _, _, _, _, hbnd, hmono, hsrc, _, _, _, hfps, _⟩ := has
  have memSel := fe_sel_mem th.seqSelect th.seqRank hstep hlen hent hbnd hmono hsrc
  have hcov : ∀ x, x ∈ st.external → x ≤ (if st.newexternal = [] then 0 else listNth st.newexternal ↑(List.length st.newexternal)) → x ∈ st.newexternal := by
    intro x hx hxL
    obtain ⟨I, hI1, hI2, hI3⟩ := (flushEnd_mem_iff_nth _ _).1 hx
    subst hI3
    obtain ⟨i, a, b, c⟩ := h_nex_covers_small_ext I hI1 hI2 hxL
    exact (flushEnd_mem_iff_nth _ _).2 ⟨i, a, b, c⟩
  intro hpc
  have hno : ∀ WR, ¬ (st.pcOf WR = PcNestedIns ∨ st.pcOf WR = PcSet) := by
    intro WR h
    have heq := h_one_evictor WR w (by rcases h with h | h <;> simp [h]) (by simp [hpc])
    subst heq
    have hd := pcT_Enum.distinct
    simp [distinctN, distinctPairs, andN] at hd
    rcases h with h | h <;> (rw [hpc] at h; grind)
  have hpre : ∀ E, st.history E = true →
      (∃ i, 1 ≤ i ∧ i ≤ ↑(List.length st.external) ∧ listNth st.external i = E) ∨
      (∃ P, st.tableEmpty P = false ∧ th.ab (st.tableVal P) = E) := by
    intro E hE
    rcases h_hist_somewhere E hE with h | h | ⟨WR, hWR, _⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd hWR (hno WR)
  by_cases hc : st.ei w ≤ th.tblK + th.capL
  · rw [if_pos hc]
    generalize (if st.newexternal = [] then 0 else listNth st.newexternal ↑(List.length st.newexternal)) = L at hcov ⊢
    split
    · intro E hE
      rcases hpre E hE with h | ⟨P, hP, hab⟩
      · exact Or.inl h
      · right; left
        by_cases hmd : th.md (st.ei w) = P
        · refine ⟨P, hP, ?_⟩
          rw [if_pos hmd]
          rw [← hmd] at hab
          rw [fe_ab_neg th.ab hab1 hab2]
          exact hab
        · exact ⟨P, hP, by rw [if_neg hmd]; exact hab⟩
    · intro E hE
      rcases hpre E hE with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  · rw [if_neg hc]
    have hsub := fe_ext_sub st.newexternal st.external (if st.newexternal = [] then st.external else th.seqSelect st.external (if st.newexternal = [] then 0 else listNth st.newexternal ↑(List.length st.newexternal)) 0 false) (if st.newexternal = [] then 0 else listNth st.newexternal ↑(List.length st.newexternal)) (fun x => fe_T_mem th.seqSelect memSel st.newexternal st.external x) hcov
    generalize (if st.newexternal = [] then st.external else th.seqSelect st.external (if st.newexternal = [] then 0 else listNth st.newexternal ↑(List.length st.newexternal)) 0 false) = T at hsub ⊢
    intro E hE
    rcases hpre E hE with h | h
    · left
      have hx : E ∈ st.newexternal ++ T := hsub _ ((flushEnd_mem_iff_nth _ _).2 h)
      obtain ⟨i, h1, h2, h3⟩ := (flushEnd_mem_iff_nth _ _).1 hx
      refine ⟨i, h1, ?_, h3⟩
      simp only [List.length_append, Nat.cast_add] at h2
      omega
    · exact Or.inr (Or.inl h)

@[veil]
theorem Flush_nex_in_history (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub)
        (@nex_in_history ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub) := by
  unveil_named [nex_in_history, ext_in_history, history_in_fps, cell_in_history]
  obtain ⟨-, -, -, -, -, -, hstep, hlen, hent, -, -, -, -, -, -, -, -, habnn, -, -, -, -, hbnd, hmono, hsrc, -, -, -, hfpos, -⟩ := has
  intro hpc
  refine fs_ite_intro (fun hE => fs_ite_intro (fun hA => ?_) (fun _ => h_nex_in_history)) (fun _ => ?_)
  · intro I h1 h2
    have hvpos : 0 < st.tableVal (th.md (st.ei w)) := lt_of_le_of_lt (fs_last_nonneg _ (fun J a b => le_of_lt (lt_of_lt_of_le zero_lt_one (hfpos _ (h_history_in_fps _ (h_nex_in_history J a b)))))) hA.2.1
    have hv := h_cell_in_history _ hA.1
    rw [habnn _ (le_of_lt hvpos)] at hv
    rcases (fs_flushA_mem th.seqSelect th.seqRank hstep hlen hent hbnd hmono hsrc _ _ _ _ _).1 ⟨I, h1, h2, rfl⟩ with ⟨j, j1, j2, e⟩ | ⟨⟨j, j1, j2, e⟩, -, -⟩ | e
    · rw [← e]
      exact h_nex_in_history j j1 j2
    · rw [← e]
      exact h_ext_in_history j j1 j2
    · rw [e]
      exact hv
  · intro I h1 h2
    omega

@[veil]
theorem Flush_positive_not_in_nex (ρ : Type) (σ : Type) (writer : Type) [writer_dec_eq : DecidableEq.{1} writer]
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
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub w)
        (@Assumptions ρ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum ρ_sub)
        (@Invariants ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub)
        (@positive_not_in_nex ρ σ writer writer_dec_eq writer_inhabited (List Int)
          (@_root_.OpenAddress_v4.proof_inst.intSeq_dec_eq) (@_root_.OpenAddress_v4.proof_inst.intSeq_inhabited)
          (@_root_.OpenAddress_v4.proof_inst.fingerprints) pcT pcT_dec_eq pcT_inhabited pcT_Enum χ χ_rep χ_rep_lawful
          σ_sub ρ_sub) := by
  unveil_named [positive_not_in_nex, positive_not_in_ext, nex_in_history, history_in_fps, dup_only_in_sort, one_evictor]
  obtain ⟨-, -, -, -, -, -, hstep, hlen, hent, -, -, -, -, -, -, -, -, -, -, -, -, -, hbnd, hmono, hsrc, -, -, -, hfpos, -⟩ := has
  intro hpc
  refine fs_ite_intro (fun hE => fs_ite_intro (fun hA => ?_) (fun _ => h_positive_not_in_nex)) (fun _ => ?_)
  rotate_left
  · intro P hP hpos x h1 h2
    omega
  intro P hP hpos x h1 h2 heq
  have hvpos : 0 < st.tableVal (th.md (st.ei w)) := lt_of_le_of_lt (fs_last_nonneg _ (fun J a b => le_of_lt (lt_of_lt_of_le zero_lt_one (hfpos _ (h_history_in_fps _ (h_nex_in_history J a b)))))) hA.2.1
  by_cases hp : ¬ th.md (st.ei w) = P
  · rw [if_neg hp] at hpos heq
    rcases (fs_flushA_mem th.seqSelect th.seqRank hstep hlen hent hbnd hmono hsrc _ _ _ _ _).1 ⟨x, h1, h2, heq⟩ with ⟨j, j1, j2, e⟩ | ⟨⟨j, j1, j2, e⟩, -, -⟩ | e
    · exact h_positive_not_in_nex P hP hpos j j1 j2 e
    · exact h_positive_not_in_ext P hP hpos j j1 j2 e
    · obtain ⟨WR, hW⟩ := h_dup_only_in_sort P (th.md (st.ei w)) (fun h => hp h.symm) hP hA.1 (by rw [e])
      have hWw := h_one_evictor WR w
        (by
          rcases hW with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h))))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc)))))
      rw [hWw, hpc] at hW
      have hd := pcT_Enum.distinct
      simp only [distinctN, andN, distinctPairs] at hd
      rcases hW with h | h <;> simp_all
  rw [if_pos (not_not.mp hp)] at hpos
  exact absurd hvpos (not_lt.mpr (le_of_lt (neg_pos.mp hpos)))
end InVeilProofs

#shrink_vc_premises "results/ablation/premise-selection/proofs/openaddressing-premises-off/Premises.json"

-- Generate Lean theorems for VCs with proof terms. Register trusted lean-smt
-- answers as VC axioms, then prove the full invariant on reachable states.
#inveil_gen_theorems (certificate := HeadCorrect)

end OpenAddress_v4
