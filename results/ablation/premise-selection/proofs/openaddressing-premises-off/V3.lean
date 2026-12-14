import results.ablation.«premise-selection».proofs.«openaddressing-premises-off».Original

veil module OpenAddress_v3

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
individual waitCnt : Int
-- Ghost prefix count: `cntW n` = number of waiting writers (WaitEv/EndWEv) with `writerIdx < n`.
function cntW : Int → Int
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
  waitCnt := (0 : Int)
  cntW N := (0 : Int)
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
    cntW N := if writerIdx w < N then cntW N + 1 else cntW N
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
  cntW N := if writerIdx w < N then cntW N - 1 else cntW N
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

-- Coupling of the ghost count with `waitCnt` (used to rewrite the WaitIns guard).
invariant [cnt_below_zero] ∀ N, N ≤ 0 → cntW N = 0
invariant [cnt_step] ∀ V, cntW (writerIdx V + 1) =
  cntW (writerIdx V) + (if pcOf V = PcWaitEv ∨ pcOf V = PcEndWEv then (1 : Int) else 0)
invariant [cnt_above_top] ∀ N, cardWriter ≤ N → cntW N = cntW cardWriter
invariant [cnt_is_waitcnt] waitCnt = cntW cardWriter
invariant [stack_full_inside_evict] ∀ W, stackFull W ↔
  (pcOf W = PcStrIns ∨ pcOf W = PcNestedIns ∨ pcOf W = PcSet ∨ pcOf W = PcFlush ∨ pcOf W = PcRtrn)

#gen_spec

#register_module

end OpenAddress_v3
