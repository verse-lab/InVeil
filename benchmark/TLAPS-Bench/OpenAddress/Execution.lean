import VeilRefinement.Frontend
import VeilRefinement.TLA

/-! Executable counterpart of OpenAddress.lean for the upstream
and eviction TLC instances. Positions and fingerprints have finite keys;
the values, arithmetic and sequence contents remain Int. -/

/-! ### Pure helpers transcribed from `OpenAddressingModel.tla` -/

/-- `mod(i, len) == IF i % len = 0 THEN len ELSE (i % len)` -/
private def modK (i len : Int) : Int := if i % len = 0 then len else i % len

/-- `rescale(k, maxF, minF, fp, p)` composed with `idx(fp, p)`. -/
private def idxOf (kk minF maxF fp p : Int) : Int :=
  modK ((((kk - 1) / (maxF - minF)) * (fp - minF + 1)) + p) kk

/-- `wrapped(fp, pos) == idx(fp, 0) > mod(pos, K)` -/
private def wrappedAt (kk minF maxF fp pos : Int) : Bool :=
  decide (idxOf kk minF maxF fp 0 > modK pos kk)

/-- `minimum(a, b)` -/
private def minI (a b : Int) : Int := if a < b then a else b

/-- `abs(number)` -/
private def absI (a : Int) : Int := if a < 0 then -a else a

namespace OpenAddressData

abbrev writer := Fin 2
abbrev slot := Fin 4
abbrev fingerprint := Fin 2
abbrev hop := Fin 2
abbrev intSeq := List Int

def slotNumber (s : slot) : Int := (s.val : Int) + 1

def slotFor (position : Int) : slot :=
  if h : (position - 1).toNat < 4 then ⟨(position - 1).toNat, h⟩ else 0

def fpFor (f : Int) : fingerprint := if f = 1 then 0 else 1

def fpNumber (maximum : Int) (f : fingerprint) : Int := if f = 0 then 1 else maximum

def inFps (maximum f : Int) : Bool := f == 1 || f == maximum

def seqEmpty : intSeq := []

def seqLen (xs : intSeq) : Int := xs.length

def seqConcat (xs ys : intSeq) : intSeq := xs ++ ys

def seqAppend (xs : intSeq) (x : Int) : intSeq := xs ++ [x]

def largestElem (xs : intSeq) : Int := xs.getLastD 0

def subSeqSmaller (xs ys : intSeq) (elem : Int) : intSeq :=
  xs.filter fun x => decide (largestElem ys < x ∧ x < elem)

def subSeqLarger (xs ys : intSeq) : intSeq :=
  if ys.isEmpty then xs else xs.filter fun x => decide (largestElem ys < x)

def seqContains (xs : intSeq) (x : Int) : Bool := xs.contains x

def sortedSequence : intSeq → Bool
  | [] | [_] => true
  | x :: y :: rest => decide (x < y) && sortedSequence (y :: rest)

-- The two TLC instances have the same L, minimum fingerprint and process counts.
def capL : Int := 1
def minFp : Int := 1
def cardWriter : Int := 2
def cardReader : Int := 0

end OpenAddressData

open OpenAddressData

veil module OpenAddress

-- Veil lowers `maxRecDepth` to 1024 and `maxHeartbeats` to 500000 inside a
-- module; this model has 18 program labels plus Done (19 pcT values),
-- and 19 actions because pick is split into complementary branches.
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option veil.deferVCGeneration true

-- The PlusCal labels of process `p` together with those of procedure
-- `Evict`. `PcDone` is PlusCal's terminal label.
enum pcT = {PcPick, PcPut, PcWaitEv, PcEndWEv, PcChkSnc, PcCntns, PcOnSnc,
            PcInsrt, PcIsMth, PcCas, PcTryEv, PcWaitIns, PcEndEv, PcDone,
            PcStrIns, PcNestedIns, PcSet, PcFlush, PcRtrn}

immutable individual tblK : Int
immutable individual maxFp : Int

-- Positions are 1-based. For K = 2 the two extra slots stay at their initial value.
function tableVal : slot → Int
relation tableEmpty : slot → Bool

individual external : intSeq
individual newexternal : intSeq
individual evict : Bool
individual waitCnt : Int
relation history : fingerprint → Bool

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

-- The constants describe exactly the two compared TLC configurations.
assumption [instanceConstants] (tblK = 4 ∧ maxFp = 2) ∨ (tblK = 2 ∧ maxFp = 3)

ghost relation isMatchAt (f : Int) (pos : Int) :=
  ¬ tableEmpty (slotFor pos) ∧ (tableVal (slotFor pos) = f ∨ tableVal (slotFor pos) = - f)

ghost relation containedInTable (f : Int) :=
  ∃ l : hop,
    ¬ tableEmpty (slotFor (idxOf tblK minFp maxFp (absI f) (l.val : Int))) ∧
    tableVal (slotFor (idxOf tblK minFp maxFp (absI f) (l.val : Int))) = f

ghost relation containsFp (f : Int) :=
  (∃ l : hop, isMatchAt f (idxOf tblK minFp maxFp f (l.val : Int))) ∨
  seqContains external f ∨
  ((∃ w, ¬ loEmpty w ∧ lo w = f) ∧ f ≠ 0 ∧ evict)

after_init {
  tableVal S := (0 : Int)
  tableEmpty S := true
  external := seqEmpty
  newexternal := seqEmpty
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
  require ∀ e : fingerprint, history e
  pcOf w := PcDone
}

-- One key for each member of the source fingerprint set.
action PickChoose (w : writer) {
  require pcOf w = PcPick
  let e : fingerprint :| ¬ history e
  fpOf w := fpNumber maxFp e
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
  if seqLen external ≠ 0 then
    pcOf w := PcCntns
  else
    pcOf w := PcInsrt
}

-- The executable profiles check that source reads of unspecified values
-- are unreachable at these labels.
action Cntns (w : writer) {
  require pcOf w = PcCntns
  assert ¬ idxEmpty w ∧ ¬ expectedEmpty w
  let pos := idxOf tblK minFp maxFp (fpOf w) (idxOfW w)
  let below := decide (idxOfW w < capL)
  let cellVal := tableVal (slotFor pos)
  let cellEmpty := tableEmpty (slotFor pos)
  let minVal := minI (expectedOf w) (idxOfW w)
  let nextVal := idxOfW w + 1
  if below then
    if ¬ cellEmpty ∧ (cellVal = (fpOf w) ∨ cellVal = - (fpOf w)) then
      pcOf w := PcPick
    else
      if cellEmpty then
        expectedOf w := minVal
        expectedEmpty w := false
        pcOf w := PcOnSnc
      else
        if cellVal < 0 then
          expectedOf w := minVal
          expectedEmpty w := false
          idxOfW w := nextVal
          idxEmpty w := false
          pcOf w := PcCntns
        else
          idxOfW w := nextVal
          idxEmpty w := false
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
  assert ¬ idxEmpty w
  let pos := idxOf tblK minFp maxFp (fpOf w) (idxOfW w)
  let below := decide (idxOfW w < capL)
  let cellVal := tableVal (slotFor pos)
  let cellEmpty := tableEmpty (slotFor pos)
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
  assert ¬ idxEmpty w
  let pos := idxOf tblK minFp maxFp (fpOf w) (idxOfW w)
  let cellVal := tableVal (slotFor pos)
  let cellEmpty := tableEmpty (slotFor pos)
  let nextVal := idxOfW w + 1
  if ¬ cellEmpty ∧ (cellVal = (fpOf w) ∨ cellVal = - (fpOf w)) then
    pcOf w := PcPick
  else
    idxOfW w := nextVal
    idxEmpty w := false
    pcOf w := PcInsrt
}

action Cas (w : writer) {
  require pcOf w = PcCas
  assert ¬ idxEmpty w
  let pos := idxOf tblK minFp maxFp (fpOf w) (idxOfW w)
  let cellVal := tableVal (slotFor pos)
  let cellEmpty := tableEmpty (slotFor pos)
  if (cellEmpty ∧ expectedEmpty w) ∨
     (¬ cellEmpty ∧ ¬ expectedEmpty w ∧ cellVal = expectedOf w) then
    tableVal (slotFor pos) := fpOf w
    tableEmpty (slotFor pos) := false
    resultOf w := true
    history (fpFor (fpOf w)) := true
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
    lo w := tableVal (slotFor src)
    loEmpty w := tableEmpty (slotFor src)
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
  let srcVal := tableVal (slotFor src)
  let wr2 := wrappedAt tblK minFp maxFp srcVal src
  if ¬ loEmpty w ∧ ¬ tableEmpty (slotFor src) ∧
     inFps maxFp (lo w) ∧ inFps maxFp srcVal ∧
     ((wr1 = wr2 ∧ cur > src ∧ lo w < srcVal) ∨
      (wr1 ≠ wr2 ∧ ((cur < src ∧ lo w < srcVal) ∨
                    (cur > src ∧ lo w > srcVal)))) then
    tableVal (slotFor dst) := srcVal
    tableEmpty (slotFor dst) := tableEmpty (slotFor src)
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
  tableVal (slotFor dst) := lo w
  tableEmpty (slotFor dst) := loEmpty w
  ej w := (ei w + 1 : Int)
  ei w := (ei w + 1 : Int)
  pcOf w := PcStrIns
}

action Flush (w : writer) {
  require pcOf w = PcFlush
  let pos := modK (ei w) tblK
  let v := tableVal (slotFor pos)
  let wr := wrappedAt tblK minFp maxFp v (ei w)
  if ei w ≤ tblK + capL then
    lo w := v
    loEmpty w := tableEmpty (slotFor pos)
    if ¬ tableEmpty (slotFor pos) ∧ v > largestElem newexternal ∧
       ((ei w ≤ tblK ∧ ¬ wr) ∨ (ei w > tblK ∧ wr)) then
      newexternal := seqAppend (seqConcat newexternal (subSeqSmaller external newexternal v)) v
      tableVal (slotFor pos) := v * (-1 : Int)
      ei w := (ei w + 1 : Int)
      pcOf w := PcFlush
    else
      ei w := (ei w + 1 : Int)
      pcOf w := PcFlush
  else
    external := seqConcat newexternal (subSeqLarger external newexternal)
    newexternal := seqEmpty
    pcOf w := PcRtrn
}

action Rtrn (w : writer) {
  require pcOf w = PcRtrn
  assert stackFull w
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
}

/-! ### Safety properties of `OpenAddressingDefs.tla` -/

-- `CompleteAsSafety == \A self \in ProcSet : pc[self] = "Done" => history = fps`
safety [CompleteAsSafety]
  pcOf WR = PcDone → ∀ e : fingerprint, history e

-- Every member of history has its fingerprint key.
safety [Consistent]
  ¬ evict →
    ∀ e : fingerprint, history e →
      let f := fpNumber maxFp e
      (containedInTable f → ¬ seqContains external f) ∧
      (containedInTable (- f) → seqContains external f) ∧
      (¬ containedInTable f → seqContains external f)

safety [Contains]
  ∀ e : fingerprint, history e ↔ containsFp (fpNumber maxFp e)

safety [Duplicates]
  ¬ evict →
    ∀ s t : slot,
      (slotNumber s < slotNumber t ∧ slotNumber t ≤ tblK ∧ ¬ tableEmpty s ∧ ¬ tableEmpty t) →
        absI (tableVal s) ≠ absI (tableVal t)

safety [Sorted]
  sortedSequence external ∧ sortedSequence newexternal

-- INVEIL_INVARIANTS
#gen_spec
#register_module
-- INVEIL_CHECK

end OpenAddress
